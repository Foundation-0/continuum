-- SPDX-License-Identifier: Apache-2.0
import TrigCReal.RatQ
import TrigCReal.ConstructiveReal
import TrigCReal.ChebyshevNiven
import TrigCReal.SqrtCReal
import LeechUnconditionalPiDefect.SidelnikovTensor

/-!
# Constructive Polar-Polytope Rationality & Global `CReal` Optimality

Proves (with zero `Classical.choice` and zero `sorry`) that for any finite,
antipodal, spanning integer point set `X ⊂ Z^d`:

1. Every rational point `q ∈ P°(X) ∩ RatQ^d` can be climbed along orthogonal
   directions without decreasing `‖q‖^2` to an extreme vertex `q'` determined
   by `d` linearly independent active constraints `⟨q', v_k⟩ = 1` (`v_k ∈ X`).
2. A computable Gaussian elimination solver `solveLinSys` uniquely recovers
   every such vertex from its active `d`-tuple, so `max_{q ∈ P°(X) ∩ RatQ^d} ‖q‖^2`
   is achieved at an explicit rational extreme vertex `w* ∈ P°(X) ∩ RatQ^d`.
3. By constructive rational approximation (`fin_creal_approx` via `Quot.ind`
   into `Prop`, using only `Quot.sound` and zero `Classical.choice`), the exact
   rational maximum `‖w*‖^2` upper-bounds `‖q‖^2` for ALL `q : Fin d → CReal`
   in `P°(X)`.
4. Exact scaled-inverse Cramer uniqueness (`scaled_inv_cramer_cert`) over both
   `RatQ` and `CReal`.
-/

namespace LeechUnconditionalPiDefect

open TrigCReal

/-! ### Part 1: Basic `RatQ` vector-space helpers -/

def ofIntVec {d : Nat} (v : Fin d → Int) : Fin d → RatQ :=
  fun i => RatQ.ofInt (v i)

theorem dotQI_eq_dotQ {d : Nat} (q : Fin d → RatQ) (v : Fin d → Int) :
    dotQI q v = dotQ q (ofIntVec v) := rfl

theorem sumFinQ_zero {n : Nat} : sumFinQ (n := n) (fun _ => (0 : RatQ)) = 0 :=
  ratQRingView.sumFinR_zero

theorem sumFinQ_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    sumFinQ f = sumFinQ g :=
  ratQRingView.sumFinR_congr h

theorem sumFinQ_add {n : Nat} (f g : Fin n → RatQ) :
    sumFinQ (fun i => f i + g i) = sumFinQ f + sumFinQ g :=
  ratQRingView.sumFinR_add f g

theorem sumFinQ_neg {n : Nat} (f : Fin n → RatQ) :
    sumFinQ (fun i => -(f i)) = -(sumFinQ f) :=
  ratQRingView.sumFinR_neg f

theorem sumFinQ_sub {n : Nat} (f g : Fin n → RatQ) :
    sumFinQ (fun i => f i - g i) = sumFinQ f - sumFinQ g := by
  have h : (fun i => f i - g i) = (fun i => f i + -(g i)) := by
    funext i; exact RatQ.sub_eq_add_neg (f i) (g i)
  rw [h, sumFinQ_add, sumFinQ_neg]
  exact (RatQ.sub_eq_add_neg _ _).symm

theorem RingView.sumFinR_ofInt {α : Type} (rv : RingView α) {n : Nat} (f : Fin n → Int) :
    rv.sumFinR (fun i => rv.ofInt (f i)) = rv.ofInt (sumFin f) := by
  induction n with
  | zero => exact rv.ofInt_zero.symm
  | succ n ih =>
    change rv.add (rv.sumFinR (fun i : Fin n => rv.ofInt (f i.castSucc))) (rv.ofInt (f (Fin.last n))) =
      rv.ofInt (sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n))
    rw [ih, rv.ofInt_add]

theorem sumFinQ_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    sumFinQ (fun i => c * f i) = c * sumFinQ f :=
  ratQRingView.sumFinR_mul_left c f

theorem sumFinQ_mul_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    sumFinQ (fun i => f i * c) = sumFinQ f * c :=
  ratQRingView.sumFinR_mul_right f c

theorem sumFinQ_comm {m n : Nat} (f : Fin m → Fin n → RatQ) :
    sumFinQ (fun i => sumFinQ (fun j => f i j)) =
    sumFinQ (fun j => sumFinQ (fun i => f i j)) :=
  ratQRingView.sumFinR_comm f

theorem sumFinQ_ite_eq {n : Nat} (a : Fin n) (f : Fin n → RatQ) :
    sumFinQ (fun y => if a = y then f y else 0) = f a :=
  ratQRingView.sumFinR_ite_eq a f

theorem sumFinQ_nonneg {n : Nat} {f : Fin n → RatQ} (h : ∀ i, (0 : RatQ) ≤ f i) :
    (0 : RatQ) ≤ sumFinQ f := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ n ih =>
    change sumFinQ (fun i : Fin n => f i.castSucc) + f (Fin.last n) ≥ 0
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    have hadd := RatQ.add_le_add h1 h2
    rwa [RatQ.add_zero] at hadd

theorem sumFinQ_le_sumFinQ {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i ≤ g i) :
    sumFinQ f ≤ sumFinQ g := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ n ih =>
    change sumFinQ (fun i : Fin n => f i.castSucc) + f (Fin.last n) ≤
      sumFinQ (fun i : Fin n => g i.castSucc) + g (Fin.last n)
    exact RatQ.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFinQ_const {n : Nat} (c : RatQ) :
    sumFinQ (n := n) (fun _ => c) = RatQ.ofNat n * c := by
  induction n with
  | zero =>
    change (0 : RatQ) = RatQ.ofNat 0 * c
    rw [show RatQ.ofNat 0 = 0 from rfl, RatQ.zero_mul]
  | succ n ih =>
    change sumFinQ (fun _ : Fin n => c) + c = RatQ.ofNat (n + 1) * c
    rw [ih]
    have hnat : RatQ.ofNat (n + 1) = RatQ.ofNat n + 1 := by
      change RatQ.ofInt ((n + 1 : Nat) : Int) = RatQ.ofInt (n : Int) + RatQ.ofInt 1
      rw [← RatQ.ofInt_add]
      exact congrArg RatQ.ofInt (by omega)
    rw [hnat, RatQ.add_mul, RatQ.one_mul]

theorem ratQ_sq_pos_of_ne_zero {x : RatQ} (hx : x ≠ 0) : (0 : RatQ) < x * x := by
  rcases RatQ.le_total 0 x with h | h
  · have hpos : (0 : RatQ) < x :=
      (RatQ.lt_iff_le_not_le 0 x).mpr ⟨h, fun hle => hx (RatQ.le_antisymm hle h)⟩
    exact RatQ.mul_pos hpos hpos
  · have hneg : x < 0 :=
      (RatQ.lt_iff_le_not_le x 0).mpr ⟨h, fun hle => hx (RatQ.le_antisymm h hle)⟩
    have hpos : (0 : RatQ) < -x := by
      have h1 : (0 : RatQ) ≤ -x := by
        have := RatQ.neg_le_neg h; rwa [RatQ.neg_zero] at this
      have hne : -x ≠ 0 := fun hz => hx (by rw [← RatQ.neg_neg x, hz, RatQ.neg_zero])
      exact (RatQ.lt_iff_le_not_le 0 (-x)).mpr ⟨h1, fun hle => hne (RatQ.le_antisymm hle h1)⟩
    have hsq : (-x) * (-x) = x * x := by rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
    rw [← hsq]
    exact RatQ.mul_pos hpos hpos

theorem sumFinQ_pos_of_nonneg_exists_pos {n : Nat} {f : Fin n → RatQ}
    (hnn : ∀ i, (0 : RatQ) ≤ f i) (j : Fin n) (hj : (0 : RatQ) < f j) :
    (0 : RatQ) < sumFinQ f := by
  induction n with
  | zero => exact nomatch j
  | succ n ih =>
    change (0 : RatQ) < sumFinQ (fun i : Fin n => f i.castSucc) + f (Fin.last n)
    refine Fin.lastCases ?_ ?_ j hj
    · intro hlast
      have h1 : (0 : RatQ) ≤ sumFinQ (fun i : Fin n => f i.castSucc) :=
        sumFinQ_nonneg (fun i => hnn i.castSucc)
      have hadd := RatQ.add_le_add_right h1 (f (Fin.last n))
      rw [RatQ.zero_add] at hadd
      exact RatQ.lt_of_lt_of_le hlast hadd
    · intro j' hj'
      have h1 : (0 : RatQ) < sumFinQ (fun i : Fin n => f i.castSucc) :=
        ih (fun i => hnn i.castSucc) j' hj'
      have h2 : (0 : RatQ) ≤ f (Fin.last n) := hnn (Fin.last n)
      have hadd := RatQ.add_le_add_left h2 (sumFinQ (fun i : Fin n => f i.castSucc))
      rw [RatQ.add_zero] at hadd
      exact RatQ.lt_of_lt_of_le h1 hadd

theorem normSqQ_nonneg {d : Nat} (v : Fin d → RatQ) : (0 : RatQ) ≤ normSqQ v :=
  sumFinQ_nonneg (fun i => ratQ_sq_nonneg (v i))

theorem normSqQ_pos_of_ne_zero {d : Nat} {v : Fin d → RatQ} {j : Fin d} (hj : v j ≠ 0) :
    (0 : RatQ) < normSqQ v :=
  sumFinQ_pos_of_nonneg_exists_pos (fun i => ratQ_sq_nonneg (v i)) j (ratQ_sq_pos_of_ne_zero hj)

theorem dotQ_comm {d : Nat} (u v : Fin d → RatQ) : dotQ u v = dotQ v u :=
  sumFinQ_congr (fun i => RatQ.mul_comm (u i) (v i))

theorem dotQ_add_left {d : Nat} (u v w : Fin d → RatQ) :
    dotQ (fun i => u i + v i) w = dotQ u w + dotQ v w := by
  unfold dotQ RingView.dotR
  change sumFinQ (fun i => (u i + v i) * w i) = sumFinQ (fun i => u i * w i) + sumFinQ (fun i => v i * w i)
  rw [← sumFinQ_add]
  exact sumFinQ_congr (fun i => RatQ.add_mul (u i) (v i) (w i))

theorem dotQ_smul_left {d : Nat} (c : RatQ) (u v : Fin d → RatQ) :
    dotQ (fun i => c * u i) v = c * dotQ u v := by
  unfold dotQ RingView.dotR
  change sumFinQ (fun i => (c * u i) * v i) = c * sumFinQ (fun i => u i * v i)
  rw [← sumFinQ_mul_left]
  exact sumFinQ_congr (fun i => RatQ.mul_assoc c (u i) (v i))

theorem dotQ_add_right {d : Nat} (u v w : Fin d → RatQ) :
    dotQ u (fun i => v i + w i) = dotQ u v + dotQ u w := by
  rw [dotQ_comm, dotQ_add_left, dotQ_comm v u, dotQ_comm w u]

theorem dotQ_smul_right {d : Nat} (c : RatQ) (u v : Fin d → RatQ) :
    dotQ u (fun i => c * v i) = c * dotQ u v := by
  rw [dotQ_comm, dotQ_smul_left, dotQ_comm v u]

theorem dotQ_neg_left {d : Nat} (u v : Fin d → RatQ) :
    dotQ (fun i => -(u i)) v = -(dotQ u v) := by
  unfold dotQ RingView.dotR
  change sumFinQ (fun i => -(u i) * v i) = -(sumFinQ (fun i => u i * v i))
  rw [← sumFinQ_neg]
  exact sumFinQ_congr (fun i => RatQ.neg_mul (u i) (v i))

theorem dotQ_neg_right {d : Nat} (u v : Fin d → RatQ) :
    dotQ u (fun i => -(v i)) = -(dotQ u v) := by
  rw [dotQ_comm, dotQ_neg_left, dotQ_comm]

theorem dotQI_neg_right {d : Nat} (q : Fin d → RatQ) (v : Fin d → Int) :
    dotQI q (fun i => -(v i)) = -(dotQI q v) := by
  have h : ofIntVec (fun i => -(v i)) = fun i => -(ofIntVec v i) := by
    funext i; exact RatQ.ofInt_neg (v i)
  rw [dotQI_eq_dotQ, h, dotQ_neg_right, ← dotQI_eq_dotQ]

theorem normSqQ_add_smul {d : Nat} (q h : Fin d → RatQ) (α : RatQ) :
    normSqQ (fun i => q i + α * h i) =
    normSqQ q + (RatQ.ofInt 2 * α) * dotQ q h + (α * α) * normSqQ h := by
  unfold normSqQ RingView.normSqR
  change dotQ (fun i => q i + α * h i) (fun i => q i + α * h i) = _
  rw [dotQ_add_left, dotQ_add_right, dotQ_add_right,
      dotQ_smul_right, dotQ_smul_left, dotQ_smul_left, dotQ_smul_right, dotQ_comm h q]
  have h2 : RatQ.ofInt 2 = (1 : RatQ) + 1 := by decide
  rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.mul_assoc α α]
  calc dotQ q q + α * dotQ q h + (α * dotQ q h + α * (α * dotQ h h))
      = (dotQ q q + α * dotQ q h + α * dotQ q h) + α * (α * dotQ h h) := (RatQ.add_assoc _ _ _).symm
    _ = dotQ q q + (α * dotQ q h + α * dotQ q h) + α * (α * dotQ h h) := by
          rw [RatQ.add_assoc (dotQ q q)]

theorem dotQ_succ {d : Nat} (u v : Fin (d + 1) → RatQ) :
    dotQ u v = dotQ (fun i : Fin d => u i.castSucc) (fun i : Fin d => v i.castSucc) +
      u (Fin.last d) * v (Fin.last d) := rfl

/-! ### Part 2: Constructive Linear Algebra (`exists_nonzero_ortho`, `LinIndep`, `solveLinSys`) -/

/-- Find the first element in `l` satisfying `p`, returning `(a, rest)` where
    `∀ x ∈ l, x = a ∨ x ∈ rest` and `a ∈ l` and `rest.length + 1 = l.length`. -/
def extractFirst {α : Type} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | a :: xs =>
      if p a then some (a, xs)
      else match extractFirst p xs with
        | none => none
        | some (b, rest) => some (b, a :: rest)

theorem extractFirst_none {α : Type} {p : α → Bool} {l : List α}
    (h : extractFirst p l = none) : ∀ a ∈ l, p a = false := by
  induction l with
  | nil => intro _ ha; exact nomatch ha
  | cons a xs ih =>
    unfold extractFirst at h
    cases hpa : p a with
    | true => rw [hpa] at h; simp at h
    | false =>
      rw [hpa] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases hrec : extractFirst p xs with
      | none =>
        intro x hx
        cases hx with
        | head => exact hpa
        | tail _ hxs => exact ih hrec x hxs
      | some br =>
        rw [hrec] at h; simp at h

theorem extractFirst_some {α : Type} {p : α → Bool} {l : List α} {a : α} {rest : List α}
    (h : extractFirst p l = some (a, rest)) :
    p a = true ∧ a ∈ l ∧ (∀ x ∈ rest, x ∈ l) ∧ (∀ x ∈ l, x = a ∨ x ∈ rest) ∧
    rest.length + 1 = l.length := by
  induction l generalizing rest with
  | nil => simp [extractFirst] at h
  | cons x xs ih =>
    unfold extractFirst at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨hpx, List.Mem.head _, fun y hy => List.Mem.tail _ hy, ?_, by simp⟩
      intro y hy
      cases hy with
      | head => exact Or.inl rfl
      | tail _ hxs => exact Or.inr hxs
    | false =>
      rw [hpx] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases hrec : extractFirst p xs with
      | none => rw [hrec] at h; simp at h
      | some br =>
        rcases br with ⟨b, rest'⟩
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases ih hrec with ⟨hpb, hmem, hsub, hcov, hlen⟩
        refine ⟨hpb, List.Mem.tail _ hmem, ?_, ?_, by simp [hlen]⟩
        · intro y hy
          cases hy with
          | head => exact List.Mem.head _
          | tail _ hr => exact List.Mem.tail _ (hsub y hr)
        · intro y hy
          cases hy with
          | head => exact Or.inr (List.Mem.head _)
          | tail _ hxs =>
            rcases hcov y hxs with rfl | hr
            · exact Or.inl rfl
            · exact Or.inr (List.Mem.tail _ hr)

/-- Constructive snoc on `Fin (d + 1)` avoiding `Fin.lastCases` (which uses `Classical.choice` in Init). -/
private def finSnoc {α : Type} {d : Nat} (last : α) (v : Fin d → α) (i : Fin (d + 1)) : α :=
  if h : i.val < d then v ⟨i.val, h⟩ else last

private theorem finSnoc_castSucc {α : Type} {d : Nat} (last : α) (v : Fin d → α) (i : Fin d) :
    finSnoc last v i.castSucc = v i := by
  unfold finSnoc
  simp only [Fin.val_castSucc, i.isLt, dite_true, Fin.eta]

private theorem finSnoc_last {α : Type} {d : Nat} (last : α) (v : Fin d → α) :
    finSnoc last v (Fin.last d) = last := by
  unfold finSnoc
  exact dite_eq_right_iff.2 (fun h => absurd h (Nat.lt_irrefl d))

private theorem fin_last_or_castSucc {d : Nat} (P : Fin (d + 1) → Prop)
    (hlast : P (Fin.last d)) (hcast : ∀ j : Fin d, P j.castSucc) (i : Fin (d + 1)) : P i := by
  if h : i.val < d then
    have hi : (⟨i.val, h⟩ : Fin d).castSucc = i := Fin.ext rfl
    rw [← hi]; exact hcast ⟨i.val, h⟩
  else
    have hi : i = Fin.last d :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt h))
    rw [hi]; exact hlast

/-- Any system of `< d` homogeneous linear equations in `d` rational unknowns has a
    nonzero solution (proved constructively by elimination on `d`). -/
theorem exists_nonzero_ortho : ∀ {d : Nat} (S : List (Fin d → RatQ)), S.length < d →
    ∃ h : Fin d → RatQ, (∃ i : Fin d, h i ≠ 0) ∧ ∀ v ∈ S, dotQ h v = 0
  | 0, _, hS => nomatch Nat.not_lt_zero _ hS
  | d + 1, S, hS => by
    cases hex : extractFirst (fun v : Fin (d + 1) → RatQ => decide (v (Fin.last d) ≠ 0)) S with
    | none =>
      have hall0 := extractFirst_none hex
      let h : Fin (d + 1) → RatQ := fun i => if i = Fin.last d then 1 else 0
      refine ⟨h, ⟨Fin.last d, by simp [h]; decide⟩, ?_⟩
      intro v hv
      have hlast0 : v (Fin.last d) = 0 := by
        by_cases hz : v (Fin.last d) = 0
        · exact hz
        · exfalso
          have hf := hall0 v hv
          have ht : decide (v (Fin.last d) ≠ 0) = true := decide_eq_true hz
          rw [ht] at hf; cases hf
      rw [dotQ_succ]
      have hpre : dotQ (fun i : Fin d => h i.castSucc) (fun i : Fin d => v i.castSucc) = 0 := by
        change sumFinQ (fun i : Fin d => h i.castSucc * v i.castSucc) = 0
        rw [sumFinQ_congr (g := fun _ => 0)]
        · exact sumFinQ_zero
        · intro i
          have hne : i.castSucc ≠ Fin.last d := by
            intro heq
            have hv' := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hv'
            omega
          simp only [h, hne, ite_false, RatQ.zero_mul]
      rw [hpre, hlast0, RatQ.mul_zero, RatQ.add_zero]
    | some pr =>
      rcases pr with ⟨v, rest⟩
      rcases extractFirst_some hex with ⟨hpv, _, _, hcov, hlen⟩
      have hvlast : v (Fin.last d) ≠ 0 := of_decide_eq_true hpv
      let elimRow : (Fin (d + 1) → RatQ) → (Fin d → RatQ) :=
        fun w i => w i.castSucc - (w (Fin.last d) / v (Fin.last d)) * v i.castSucc
      let S' : List (Fin d → RatQ) := rest.map elimRow
      have hS'len : S'.length < d := by simp only [S', List.length_map]; omega
      rcases exists_nonzero_ortho S' hS'len with ⟨h', ⟨j', hj'⟩, hortho'⟩
      let hlastVal : RatQ :=
        -(dotQ h' (fun i : Fin d => v i.castSucc)) / v (Fin.last d)
      let h : Fin (d + 1) → RatQ :=
        finSnoc hlastVal h'
      have hcast : ∀ i : Fin d, h i.castSucc = h' i := fun i => finSnoc_castSucc hlastVal h' i
      have hlast : h (Fin.last d) = hlastVal := finSnoc_last hlastVal h'
      have hdotv : dotQ h v = 0 := by
        rw [dotQ_succ]
        have h1 : dotQ (fun i : Fin d => h i.castSucc) (fun i : Fin d => v i.castSucc) =
            dotQ h' (fun i : Fin d => v i.castSucc) :=
          sumFinQ_congr (fun i => by dsimp only; rw [hcast i])
        rw [h1, hlast]
        dsimp only [hlastVal]
        rw [RatQ.div_mul_cancel _ hvlast, RatQ.add_neg_cancel]
      refine ⟨h, ⟨j'.castSucc, by rw [hcast j']; exact hj'⟩, ?_⟩
      intro w hw
      rcases hcov w hw with rfl | hwrest
      · exact hdotv
      · have hw' : dotQ h' (elimRow w) = 0 := hortho' (elimRow w) (List.mem_map_of_mem hwrest)
        have hdecomp : dotQ h w = dotQ h' (elimRow w) + (w (Fin.last d) / v (Fin.last d)) * dotQ h v := by
          rw [dotQ_succ, dotQ_succ]
          have h1 : dotQ (fun i : Fin d => h i.castSucc) (fun i : Fin d => w i.castSucc) =
              dotQ h' (fun i : Fin d => w i.castSucc) :=
            sumFinQ_congr (fun i => by dsimp only; rw [hcast i])
          have h2 : dotQ (fun i : Fin d => h i.castSucc) (fun i : Fin d => v i.castSucc) =
              dotQ h' (fun i : Fin d => v i.castSucc) :=
            sumFinQ_congr (fun i => by dsimp only; rw [hcast i])
          rw [h1, h2]
          have helim : dotQ h' (elimRow w) =
              dotQ h' (fun i : Fin d => w i.castSucc) -
              (w (Fin.last d) / v (Fin.last d)) * dotQ h' (fun i : Fin d => v i.castSucc) := by
            change sumFinQ (fun i => h' i * (w i.castSucc - (w (Fin.last d) / v (Fin.last d)) * v i.castSucc)) =
              sumFinQ (fun i => h' i * w i.castSucc) -
              (w (Fin.last d) / v (Fin.last d)) * sumFinQ (fun i => h' i * v i.castSucc)
            rw [← sumFinQ_mul_left, ← sumFinQ_sub]
            apply sumFinQ_congr
            intro i
            rw [RatQ.mul_sub, RatQ.mul_left_comm (h' i)]
          rw [helim, RatQ.mul_add]
          have hcancel : (w (Fin.last d) / v (Fin.last d)) * (h (Fin.last d) * v (Fin.last d)) =
              h (Fin.last d) * w (Fin.last d) := by
            rw [RatQ.mul_left_comm _ (h (Fin.last d)), RatQ.div_mul_cancel _ hvlast]
          rw [hcancel, RatQ.sub_eq_add_neg]
          let A := dotQ h' (fun i : Fin d => w i.castSucc)
          let B := (w (Fin.last d) / v (Fin.last d)) * dotQ h' (fun i : Fin d => v i.castSucc)
          let C := h (Fin.last d) * w (Fin.last d)
          calc A + C = (A + (-B + B)) + C := by rw [RatQ.neg_add_cancel, RatQ.add_zero]
            _ = (A + -B) + (B + C) := by rw [← RatQ.add_assoc A (-B) B, RatQ.add_assoc]
        rw [hdecomp, hw', hdotv, RatQ.mul_zero, RatQ.add_zero]

/-- Linear independence of a list of vectors in `RatQ^d`. -/
def LinIndep {d : Nat} (S : List (Fin d → RatQ)) : Prop :=
  ∀ c : Fin S.length → RatQ,
    (∀ j : Fin d, sumFinQ (fun k : Fin S.length => c k * S[k.val] j) = 0) →
    ∀ k : Fin S.length, c k = 0

theorem linIndep_nil {d : Nat} : LinIndep (d := d) [] := by
  intro c _ k
  exact nomatch k

theorem linIndep_length_le {d : Nat} {S : List (Fin d → RatQ)} (hli : LinIndep S) :
    S.length ≤ d := by
  by_cases hle : S.length ≤ d
  · exact hle
  · exfalso
    have hlt : d < S.length := by omega
    let cols : List (Fin S.length → RatQ) :=
      List.ofFn (fun j : Fin d => fun k : Fin S.length => S[k.val] j)
    have hlen : cols.length < S.length := by simp [cols, hlt]
    rcases exists_nonzero_ortho cols hlen with ⟨c, ⟨k0, hk0⟩, hortho⟩
    have hall : ∀ j : Fin d, sumFinQ (fun k : Fin S.length => c k * S[k.val] j) = 0 := by
      intro j
      have hmem : (fun k : Fin S.length => S[k.val] j) ∈ cols := by
        simp only [cols, List.mem_ofFn]
        exact ⟨j, rfl⟩
      exact hortho _ hmem
    exact hk0 (hli c hall k0)

theorem linIndep_cons_of_ortho {d : Nat} {S : List (Fin d → RatQ)} {w h : Fin d → RatQ}
    (hli : LinIndep S)
    (hortho : ∀ v ∈ S, dotQ h v = 0)
    (hne : dotQ h w ≠ 0) :
    LinIndep (w :: S) := by
  intro c hcomb
  -- Take inner product of `∑ c_k (w :: S)_k = 0` with `h`:
  have hdot0 : sumFinQ (fun k : Fin (w :: S).length => c k * dotQ h (w :: S)[k.val]) = 0 := by
    have h1 : sumFinQ (fun k : Fin (w :: S).length => c k * dotQ h (w :: S)[k.val]) =
        sumFinQ (fun j : Fin d => h j * sumFinQ (fun k : Fin (w :: S).length => c k * (w :: S)[k.val] j)) := by
      calc sumFinQ (fun k => c k * dotQ h (w :: S)[k.val])
          = sumFinQ (fun k => sumFinQ (fun j => c k * (h j * (w :: S)[k.val] j))) := by
              apply sumFinQ_congr; intro k
              change c k * sumFinQ (fun j => h j * (w :: S)[k.val] j) = _
              rw [← sumFinQ_mul_left]
        _ = sumFinQ (fun j => sumFinQ (fun k => c k * (h j * (w :: S)[k.val] j))) :=
              sumFinQ_comm _
        _ = sumFinQ (fun j => h j * sumFinQ (fun k => c k * (w :: S)[k.val] j)) := by
              apply sumFinQ_congr; intro j
              rw [← sumFinQ_mul_left]
              exact sumFinQ_congr (fun k => RatQ.mul_left_comm (c k) (h j) _)
    rw [h1]
    rw [sumFinQ_congr (g := fun _ => 0)]
    · exact sumFinQ_zero
    · intro j; rw [hcomb j, RatQ.mul_zero]
  -- Split off index 0 from `sumFinQ`:
  have hsum_split : ∀ {m : Nat} (f : Fin (m + 1) → RatQ),
      sumFinQ f = f ⟨0, Nat.zero_lt_succ m⟩ + sumFinQ (fun i : Fin m => f i.succ) := by
    intro m
    induction m with
    | zero =>
      intro f
      change (0 : RatQ) + f ⟨0, by omega⟩ = f ⟨0, by omega⟩ + 0
      rw [RatQ.zero_add, RatQ.add_zero]
    | succ m ih =>
      intro f
      change sumFinQ (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) =
        f ⟨0, by omega⟩ + (sumFinQ (fun i : Fin m => f i.castSucc.succ) + f (Fin.last m).succ)
      rw [ih (fun i : Fin (m + 1) => f i.castSucc)]
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      have hmid : sumFinQ (fun i : Fin m => f i.succ.castSucc) =
          sumFinQ (fun i : Fin m => f i.castSucc.succ) :=
        sumFinQ_congr (fun i => congrArg f (Fin.ext rfl))
      rw [h0, hlast, hmid, RatQ.add_assoc]
  have hrest0 : sumFinQ (fun k : Fin S.length => c k.succ * dotQ h (w :: S)[k.succ.val]) = 0 := by
    rw [sumFinQ_congr (g := fun _ => 0)]
    · exact sumFinQ_zero
    · intro k
      have hmem : (w :: S)[k.succ.val] ∈ S := by
        change S[k.val] ∈ S
        exact List.getElem_mem k.isLt
      rw [hortho _ hmem, RatQ.mul_zero]
  have hc0dot : c ⟨0, Nat.zero_lt_succ S.length⟩ * dotQ h w = 0 := by
    have hs := hsum_split (fun k : Fin (w :: S).length => c k * dotQ h (w :: S)[k.val])
    rw [hdot0, hrest0, RatQ.add_zero] at hs
    exact hs.symm
  have hc0 : c ⟨0, Nat.zero_lt_succ S.length⟩ = 0 := by
    have hmul := congrArg (fun z => z * RatQ.inv (dotQ h w)) hc0dot
    rw [RatQ.mul_assoc, RatQ.mul_inv_cancel hne, RatQ.mul_one, RatQ.zero_mul] at hmul
    exact hmul
  have htail_comb : ∀ j : Fin d, sumFinQ (fun k : Fin S.length => c k.succ * S[k.val] j) = 0 := by
    intro j
    have hs := hsum_split (fun k : Fin (w :: S).length => c k * (w :: S)[k.val] j)
    rw [hcomb j, hc0, RatQ.zero_mul, RatQ.zero_add] at hs
    exact hs.symm
  have htail : ∀ k : Fin S.length, c k.succ = 0 := hli (fun k => c k.succ) htail_comb
  intro k
  refine Fin.cases ?_ ?_ k
  · exact hc0
  · intro k'; exact htail k'

theorem linIndep_trivial_ker {d : Nat} {S : List (Fin d → RatQ)}
    (hli : LinIndep S) (hlen : S.length = d)
    {h : Fin d → RatQ} (hortho : ∀ v ∈ S, dotQ h v = 0) :
    ∀ j : Fin d, h j = 0 := by
  intro j
  by_cases hj : h j = 0
  · exact hj
  · exfalso
    have hpos : (0 : RatQ) < dotQ h h := normSqQ_pos_of_ne_zero hj
    have hne : dotQ h h ≠ 0 := fun hz => by
      rw [hz] at hpos
      exact ((RatQ.lt_iff_le_not_le 0 0).mp hpos).2 (RatQ.le_refl 0)
    have hli' : LinIndep (h :: S) := linIndep_cons_of_ortho hli hortho hne
    have hle := linIndep_length_le hli'
    simp only [List.length_cons, hlen] at hle
    omega

/-- Constructive Gaussian-elimination linear system solver over `RatQ`.
    Solves `∀ (a, b) ∈ eqs, dotQ x a = b` uniquely when `eqs` has trivial kernel. -/
def solveLinSys : {d : Nat} → List ((Fin d → RatQ) × RatQ) → Option (Fin d → RatQ)
  | 0, _ => some (fun i => nomatch i)
  | d + 1, eqs =>
      match extractFirst (fun p => decide (p.1 (Fin.last d) ≠ 0)) eqs with
      | none => none
      | some ((a, b), rest) =>
          let pivot := a (Fin.last d)
          let rest' : List ((Fin d → RatQ) × RatQ) :=
            rest.map (fun p =>
              let c := p.1 (Fin.last d) / pivot
              (fun i : Fin d => p.1 i.castSucc - c * a i.castSucc, p.2 - c * b))
          match solveLinSys rest' with
          | none => none
          | some x' =>
              let xlast := (b - dotQ x' (fun i : Fin d => a i.castSucc)) / pivot
              some (finSnoc xlast x')

theorem solveLinSys_unique : ∀ {d : Nat} (eqs : List ((Fin d → RatQ) × RatQ)) (x : Fin d → RatQ),
    (∀ p ∈ eqs, dotQ x p.1 = p.2) →
    (∀ h : Fin d → RatQ, (∀ p ∈ eqs, dotQ h p.1 = 0) → ∀ i : Fin d, h i = 0) →
    solveLinSys eqs = some x
  | 0, _, x, _, _ => by
    unfold solveLinSys
    congr 1; funext i; exact nomatch i
  | d + 1, eqs, x, hsat, hker => by
    unfold solveLinSys
    cases hex : extractFirst (fun p : (Fin (d + 1) → RatQ) × RatQ => decide (p.1 (Fin.last d) ≠ 0)) eqs with
    | none =>
      exfalso
      have hall0 := extractFirst_none hex
      let h : Fin (d + 1) → RatQ := fun i => if i = Fin.last d then 1 else 0
      have hortho : ∀ p ∈ eqs, dotQ h p.1 = 0 := by
        intro p hp
        have hlast0 : p.1 (Fin.last d) = 0 := by
          by_cases hz : p.1 (Fin.last d) = 0
          · exact hz
          · exfalso
            have hf := hall0 p hp
            have ht : decide (p.1 (Fin.last d) ≠ 0) = true := decide_eq_true hz
            rw [ht] at hf; cases hf
        rw [dotQ_succ]
        have hpre : dotQ (fun i : Fin d => h i.castSucc) (fun i : Fin d => p.1 i.castSucc) = 0 := by
          change sumFinQ (fun i : Fin d => h i.castSucc * p.1 i.castSucc) = 0
          rw [sumFinQ_congr (g := fun _ => 0)]
          · exact sumFinQ_zero
          · intro i
            have hne : i.castSucc ≠ Fin.last d := by
              intro heq
              have hv' := congrArg Fin.val heq
              simp only [Fin.val_castSucc, Fin.val_last] at hv'
              omega
            simp only [h, hne, ite_false, RatQ.zero_mul]
        rw [hpre, hlast0, RatQ.mul_zero, RatQ.add_zero]
      have h0 := hker h hortho (Fin.last d)
      simp only [h, ite_true] at h0
      exact (by decide : (1 : RatQ) ≠ 0) h0
    | some pr =>
      rcases pr with ⟨⟨a, b⟩, rest⟩
      rcases extractFirst_some hex with ⟨hpiv, hab_mem, hsub, hcov, _⟩
      have hpiv_ne : a (Fin.last d) ≠ 0 := of_decide_eq_true hpiv
      let pivot := a (Fin.last d)
      let x' : Fin d → RatQ := fun i => x i.castSucc
      let rest' : List ((Fin d → RatQ) × RatQ) :=
        rest.map (fun p =>
          let c := p.1 (Fin.last d) / pivot
          (fun i : Fin d => p.1 i.castSucc - c * a i.castSucc, p.2 - c * b))
      have hsat_a : dotQ x a = b := hsat (a, b) hab_mem
      have hsat' : ∀ p' ∈ rest', dotQ x' p'.1 = p'.2 := by
        intro p' hp'
        rcases List.mem_map.mp hp' with ⟨p, hp_rest, rfl⟩
        dsimp only
        have hsat_p : dotQ x p.1 = p.2 := hsat p (hsub p hp_rest)
        let c := p.1 (Fin.last d) / pivot
        have hdot_sub : dotQ x' (fun i : Fin d => p.1 i.castSucc - c * a i.castSucc) =
            dotQ x' (fun i : Fin d => p.1 i.castSucc) - c * dotQ x' (fun i : Fin d => a i.castSucc) := by
          change sumFinQ (fun i => x' i * (p.1 i.castSucc - c * a i.castSucc)) =
            sumFinQ (fun i => x' i * p.1 i.castSucc) - c * sumFinQ (fun i => x' i * a i.castSucc)
          rw [← sumFinQ_mul_left, ← sumFinQ_sub]
          exact sumFinQ_congr (fun i => by rw [RatQ.mul_sub, RatQ.mul_left_comm (x' i)])
        rw [hdot_sub]
        have hp_eq : dotQ x' (fun i : Fin d => p.1 i.castSucc) = p.2 - x (Fin.last d) * p.1 (Fin.last d) := by
          rw [← hsat_p, dotQ_succ]
          change dotQ x' (fun i => p.1 i.castSucc) = (dotQ x' (fun i => p.1 i.castSucc) + _) - _
          rw [RatQ.add_sub_cancel]
        have ha_eq : dotQ x' (fun i : Fin d => a i.castSucc) = b - x (Fin.last d) * pivot := by
          rw [← hsat_a, dotQ_succ]
          change dotQ x' (fun i => a i.castSucc) = (dotQ x' (fun i => a i.castSucc) + _) - _
          rw [RatQ.add_sub_cancel]
        rw [hp_eq, ha_eq, RatQ.mul_sub]
        have hc_mul : c * (x (Fin.last d) * pivot) = x (Fin.last d) * p.1 (Fin.last d) := by
          rw [RatQ.mul_left_comm c (x (Fin.last d)) pivot]
          dsimp only [c]; rw [RatQ.div_mul_cancel _ hpiv_ne]
        rw [hc_mul]
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
        let A := p.2
        let B := x (Fin.last d) * p.1 (Fin.last d)
        let C := c * b
        calc (A + -B) + (-C + B)
            = A + ((-B + B) + -C) := by
                rw [RatQ.add_assoc, RatQ.add_comm (-C) B, ← RatQ.add_assoc (-B) B (-C)]
          _ = A + -C := by rw [RatQ.neg_add_cancel, RatQ.zero_add]
      have hker' : ∀ h' : Fin d → RatQ, (∀ p' ∈ rest', dotQ h' p'.1 = 0) → ∀ i : Fin d, h' i = 0 := by
        intro h' hortho' i
        let hlastVal : RatQ := -(dotQ h' (fun j : Fin d => a j.castSucc)) / pivot
        let h : Fin (d + 1) → RatQ := finSnoc hlastVal h'
        have hcast : ∀ j : Fin d, h j.castSucc = h' j := fun j => finSnoc_castSucc hlastVal h' j
        have hlast : h (Fin.last d) = hlastVal := finSnoc_last hlastVal h'
        have hdota : dotQ h a = 0 := by
          rw [dotQ_succ]
          have h1 : dotQ (fun j : Fin d => h j.castSucc) (fun j : Fin d => a j.castSucc) =
              dotQ h' (fun j : Fin d => a j.castSucc) := sumFinQ_congr (fun j => by dsimp only; rw [hcast j])
          rw [h1, hlast]; dsimp only [hlastVal]
          rw [RatQ.div_mul_cancel _ hpiv_ne, RatQ.add_neg_cancel]
        have hortho_all : ∀ p ∈ eqs, dotQ h p.1 = 0 := by
          intro p hp
          rcases hcov p hp with rfl | hprest
          · exact hdota
          · have hp' : dotQ h' (fun j : Fin d => p.1 j.castSucc - (p.1 (Fin.last d) / pivot) * a j.castSucc) = 0 :=
              hortho' _ (List.mem_map_of_mem hprest)
            let c := p.1 (Fin.last d) / pivot
            have hdecomp : dotQ h p.1 =
                dotQ h' (fun j : Fin d => p.1 j.castSucc - c * a j.castSucc) + c * dotQ h a := by
              rw [dotQ_succ, dotQ_succ]
              have h1 : dotQ (fun j : Fin d => h j.castSucc) (fun j : Fin d => p.1 j.castSucc) =
                  dotQ h' (fun j : Fin d => p.1 j.castSucc) := sumFinQ_congr (fun j => by dsimp only; rw [hcast j])
              have h2 : dotQ (fun j : Fin d => h j.castSucc) (fun j : Fin d => a j.castSucc) =
                  dotQ h' (fun j : Fin d => a j.castSucc) := sumFinQ_congr (fun j => by dsimp only; rw [hcast j])
              rw [h1, h2]
              have hsub' : dotQ h' (fun j : Fin d => p.1 j.castSucc - c * a j.castSucc) =
                  dotQ h' (fun j : Fin d => p.1 j.castSucc) - c * dotQ h' (fun j : Fin d => a j.castSucc) := by
                change sumFinQ (fun j => h' j * (p.1 j.castSucc - c * a j.castSucc)) =
                  sumFinQ (fun j => h' j * p.1 j.castSucc) - c * sumFinQ (fun j => h' j * a j.castSucc)
                rw [← sumFinQ_mul_left, ← sumFinQ_sub]
                exact sumFinQ_congr (fun j => by rw [RatQ.mul_sub, RatQ.mul_left_comm (h' j)])
              rw [hsub', RatQ.mul_add]
              have hcancel : c * (h (Fin.last d) * pivot) = h (Fin.last d) * p.1 (Fin.last d) := by
                rw [RatQ.mul_left_comm c (h (Fin.last d)) pivot]
                dsimp only [c]; rw [RatQ.div_mul_cancel _ hpiv_ne]
              rw [hcancel, RatQ.sub_eq_add_neg]
              let A := dotQ h' (fun j : Fin d => p.1 j.castSucc)
              let B := c * dotQ h' (fun j : Fin d => a j.castSucc)
              let C := h (Fin.last d) * p.1 (Fin.last d)
              calc A + C = (A + (-B + B)) + C := by rw [RatQ.neg_add_cancel, RatQ.add_zero]
                _ = (A + -B) + (B + C) := by rw [← RatQ.add_assoc A (-B) B, RatQ.add_assoc]
            rw [hdecomp, hp', hdota, RatQ.mul_zero, RatQ.add_zero]
        have h0 := hker h hortho_all i.castSucc
        rwa [hcast i] at h0
      have ih := solveLinSys_unique rest' x' hsat' hker'
      dsimp only
      rw [ih]
      dsimp only
      congr 1
      funext i
      refine fin_last_or_castSucc (fun i => finSnoc ((b - dotQ x' (fun j : Fin d => a j.castSucc)) / pivot) x' i = x i) ?_ ?_ i
      · rw [finSnoc_last]
        have hxlast : (b - dotQ x' (fun j : Fin d => a j.castSucc)) / pivot = x (Fin.last d) := by
          rw [← hsat_a, dotQ_succ]
          change (dotQ x' (fun j => a j.castSucc) + x (Fin.last d) * pivot -
              dotQ x' (fun j => a j.castSucc)) / pivot = x (Fin.last d)
          rw [RatQ.add_comm, RatQ.add_sub_cancel]
          change (x (Fin.last d) * pivot) * RatQ.inv pivot = x (Fin.last d)
          rw [RatQ.mul_assoc, RatQ.mul_inv_cancel hpiv_ne, RatQ.mul_one]
        exact hxlast
      · intro j; rw [finSnoc_castSucc]

/-! ### Part 3: Vertex Climbing and Rational Polar-Polytope Optimality -/

def InPolarQ {d : Nat} (X : List (Fin d → Int)) (q : Fin d → RatQ) : Prop :=
  ∀ v ∈ X, -(1 : RatQ) ≤ dotQI q v ∧ dotQI q v ≤ 1

def InPolarC {d : Nat} (X : List (Fin d → Int)) (q : Fin d → CReal) : Prop :=
  ∀ v ∈ X, -(1 : CReal) ≤ dotCI q v ∧ dotCI q v ≤ 1

def IsAntipodal {d : Nat} (X : List (Fin d → Int)) : Prop :=
  ∀ v ∈ X, (fun i => -(v i)) ∈ X

def SpansQ {d : Nat} (X : List (Fin d → Int)) : Prop :=
  ∀ h : Fin d → RatQ, (∀ v ∈ X, dotQI h v = 0) → ∀ i : Fin d, h i = 0

/-- Minimum element of a nonempty list under a `RatQ` score function. -/
def argminQ {α : Type} (score : α → RatQ) : (l : List α) → l ≠ [] → α
  | [], h => absurd rfl h
  | [a], _ => a
  | a :: b :: xs, _ =>
      let m := argminQ score (b :: xs) (List.cons_ne_nil _ _)
      if score a ≤ score m then a else m

theorem argminQ_mem {α : Type} (score : α → RatQ) :
    ∀ (l : List α) (h : l ≠ []), argminQ score l h ∈ l
  | [], h => absurd rfl h
  | [_], _ => List.Mem.head _
  | a :: b :: xs, _ => by
    unfold argminQ
    by_cases hle : score a ≤ score (argminQ score (b :: xs) (List.cons_ne_nil _ _))
    · simp only [hle, ite_true]; exact List.Mem.head _
    · simp only [hle, ite_false]; exact List.Mem.tail _ (argminQ_mem score (b :: xs) _)

theorem argminQ_le {α : Type} (score : α → RatQ) :
    ∀ (l : List α) (h : l ≠ []) (x : α), x ∈ l → score (argminQ score l h) ≤ score x
  | [], h, _, _ => absurd rfl h
  | [a], _, x, hx => by
    cases hx with
    | head => exact RatQ.le_refl _
    | tail _ h' => exact nomatch h'
  | a :: b :: xs, _, x, hx => by
    let m := argminQ score (b :: xs) (List.cons_ne_nil _ _)
    change score (if score a ≤ score m then a else m) ≤ score x
    have hm : ∀ y ∈ b :: xs, score m ≤ score y := argminQ_le score (b :: xs) _
    by_cases hle : score a ≤ score m
    · simp only [hle, ite_true]
      cases hx with
      | head => exact RatQ.le_refl _
      | tail _ hxs => exact RatQ.le_trans hle (hm x hxs)
    · simp only [hle, ite_false]
      cases hx with
      | head => exact RatQ.le_of_lt (ratQ_lt_of_not_le hle)
      | tail _ hxs => exact hm x hxs

/-- Maximum element of a nonempty list under a `RatQ` score function. -/
def argmaxQ {α : Type} (score : α → RatQ) : (l : List α) → l ≠ [] → α
  | [], h => absurd rfl h
  | [a], _ => a
  | a :: b :: xs, _ =>
      let m := argmaxQ score (b :: xs) (List.cons_ne_nil _ _)
      if score m ≤ score a then a else m

theorem argmaxQ_mem {α : Type} (score : α → RatQ) :
    ∀ (l : List α) (h : l ≠ []), argmaxQ score l h ∈ l
  | [], h => absurd rfl h
  | [_], _ => List.Mem.head _
  | a :: b :: xs, _ => by
    unfold argmaxQ
    by_cases hle : score (argmaxQ score (b :: xs) (List.cons_ne_nil _ _)) ≤ score a
    · simp only [hle, ite_true]; exact List.Mem.head _
    · simp only [hle, ite_false]; exact List.Mem.tail _ (argmaxQ_mem score (b :: xs) _)

theorem argmaxQ_ge {α : Type} (score : α → RatQ) :
    ∀ (l : List α) (h : l ≠ []) (x : α), x ∈ l → score x ≤ score (argmaxQ score l h)
  | [], h, _, _ => absurd rfl h
  | [a], _, x, hx => by
    cases hx with
    | head => exact RatQ.le_refl _
    | tail _ h' => exact nomatch h'
  | a :: b :: xs, _, x, hx => by
    let m := argmaxQ score (b :: xs) (List.cons_ne_nil _ _)
    change score x ≤ score (if score m ≤ score a then a else m)
    have hm : ∀ y ∈ b :: xs, score y ≤ score m := argmaxQ_ge score (b :: xs) _
    by_cases hle : score m ≤ score a
    · simp only [hle, ite_true]
      cases hx with
      | head => exact RatQ.le_refl _
      | tail _ hxs => exact RatQ.le_trans (hm x hxs) hle
    · simp only [hle, ite_false]
      cases hx with
      | head => exact RatQ.le_of_lt (ratQ_lt_of_not_le hle)
      | tail _ hxs => exact hm x hxs

/-- Constructive vertex-climbing induction: from any `q ∈ P°(X)` and linearly independent
    active set `S ⊆ X`, climb in `d - S.length` steps to an extreme vertex `q' ∈ P°(X)`
    with `‖q‖^2 ≤ ‖q'‖^2` and a full-rank active `d`-tuple `S' ⊆ X`. -/
theorem polar_vertex_climb {d : Nat} {X : List (Fin d → Int)}
    (hanti : IsAntipodal X) (hspan : SpansQ X) :
    ∀ (k : Nat) (S : List (Fin d → Int)) (q : Fin d → RatQ),
      S.length + k = d →
      (∀ v ∈ S, v ∈ X) →
      LinIndep (S.map ofIntVec) →
      InPolarQ X q →
      (∀ v ∈ S, dotQI q v = 1) →
      ∃ (S' : List (Fin d → Int)) (q' : Fin d → RatQ),
        S'.length = d ∧ (∀ v ∈ S', v ∈ X) ∧
        (∀ h : Fin d → RatQ, (∀ v ∈ S', dotQI h v = 0) → ∀ i : Fin d, h i = 0) ∧
        InPolarQ X q' ∧ (∀ v ∈ S', dotQI q' v = 1) ∧ normSqQ q ≤ normSqQ q'
  | 0, S, q, hlen, hsub, hli, hpol, hact => by
    have hSlen : S.length = d := by omega
    refine ⟨S, q, hSlen, hsub, ?_, hpol, hact, RatQ.le_refl _⟩
    intro h hortho
    have hli_len : (S.map ofIntVec).length = d := by simp [hSlen]
    apply linIndep_trivial_ker hli hli_len
    intro v hv
    rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact hortho w hw
  | k + 1, S, q, hlen, hsub, hli, hpol, hact => by
    have hlt : (S.map ofIntVec).length < d := by simp only [List.length_map]; omega
    rcases exists_nonzero_ortho (S.map ofIntVec) hlt with ⟨h0, ⟨j0, hj0⟩, hortho0⟩
    -- Orient `h` so that `0 ≤ dotQ q h`:
    have hex_h : ∃ h : Fin d → RatQ, (∃ j : Fin d, h j ≠ 0) ∧
        (∀ v ∈ S, dotQI h v = 0) ∧ (0 : RatQ) ≤ dotQ q h := by
      by_cases hqh : (0 : RatQ) ≤ dotQ q h0
      · refine ⟨h0, ⟨j0, hj0⟩, ?_, hqh⟩
        intro v hv; exact hortho0 (ofIntVec v) (List.mem_map_of_mem hv)
      · refine ⟨fun i => -(h0 i), ⟨j0, fun hz => hj0 (by dsimp only at hz; rw [← RatQ.neg_neg (h0 j0), hz, RatQ.neg_zero])⟩, ?_, ?_⟩
        · intro v hv
          rw [dotQI_eq_dotQ, dotQ_neg_left, hortho0 (ofIntVec v) (List.mem_map_of_mem hv), RatQ.neg_zero]
        · rw [dotQ_neg_right]
          have := RatQ.neg_le_neg (RatQ.le_of_lt (ratQ_lt_of_not_le hqh))
          rwa [RatQ.neg_zero] at this
    rcases hex_h with ⟨h, ⟨jh, hjh⟩, hortho, hqh_nn⟩
    -- Since `X` spans and is antipodal, `posX` is nonempty (proved constructively):
    let posX : List (Fin d → Int) := X.filter (fun v => decide ((0 : RatQ) < dotQI h v))
    have hpos_ne : posX ≠ [] := by
      intro hemp
      have hno : ∀ v ∈ X, ¬ ((0 : RatQ) < dotQI h v) := by
        intro v hv hpos
        have hmem : v ∈ posX := List.mem_filter.mpr ⟨hv, decide_eq_true hpos⟩
        rw [hemp] at hmem
        cases hmem
      have hall0 : ∀ v ∈ X, dotQI h v = 0 := by
        intro v hv
        have hle1 : dotQI h v ≤ 0 := ratQ_le_of_not_lt (hno v hv)
        have hle2 : dotQI h (fun i => -(v i)) ≤ 0 := ratQ_le_of_not_lt (hno _ (hanti v hv))
        rw [dotQI_neg_right] at hle2
        have hge1 : (0 : RatQ) ≤ dotQI h v := by
          have := RatQ.neg_le_neg hle2
          rwa [RatQ.neg_neg, RatQ.neg_zero] at this
        exact RatQ.le_antisymm hle1 hge1
      exact hjh (hspan h hall0 jh)
    let αScore : (Fin d → Int) → RatQ := fun v => ((1 : RatQ) - dotQI q v) / dotQI h v
    let vstar : Fin d → Int := argminQ αScore posX hpos_ne
    have hvstar_posX : vstar ∈ posX := argminQ_mem αScore posX hpos_ne
    have hvstar_mem : vstar ∈ X := (List.mem_filter.mp hvstar_posX).1
    have hvstar_dot_pos : (0 : RatQ) < dotQI h vstar :=
      of_decide_eq_true (List.mem_filter.mp hvstar_posX).2
    have hvstar_dot_ne : dotQI h vstar ≠ 0 := fun hz => by
      rw [hz] at hvstar_dot_pos
      exact ((RatQ.lt_iff_le_not_le 0 0).mp hvstar_dot_pos).2 (RatQ.le_refl 0)
    let α : RatQ := αScore vstar
    have hα_nn : (0 : RatQ) ≤ α := by
      apply RatQ.div_nonneg _ hvstar_dot_pos
      exact RatQ.sub_nonneg_iff.mpr (hpol vstar hvstar_mem).2
    let q1 : Fin d → RatQ := fun i => q i + α * h i
    have hdot_q1 : ∀ v : Fin d → Int, dotQI q1 v = dotQI q v + α * dotQI h v := fun v => by
      rw [dotQI_eq_dotQ, dotQ_add_left, dotQ_smul_left]; rfl
    have hq1_ub : ∀ v ∈ X, dotQI q1 v ≤ 1 := by
      intro v hv
      rw [hdot_q1 v]
      by_cases hpos : (0 : RatQ) < dotQI h v
      · have hv_pos : v ∈ posX := List.mem_filter.mpr ⟨hv, decide_eq_true hpos⟩
        have hle : α ≤ ((1 : RatQ) - dotQI q v) / dotQI h v := argminQ_le αScore posX hpos_ne v hv_pos
        have hmul : α * dotQI h v ≤ (1 : RatQ) - dotQI q v := by
          have h1 := RatQ.mul_le_mul_of_nonneg_right hle (RatQ.le_of_lt hpos)
          have hne : dotQI h v ≠ 0 := fun hz => by
            rw [hz] at hpos
            exact ((RatQ.lt_iff_le_not_le 0 0).mp hpos).2 (RatQ.le_refl 0)
          rwa [RatQ.div_mul_cancel _ hne] at h1
        have h2 := RatQ.add_le_add_left hmul (dotQI q v)
        rwa [RatQ.sub_eq_add_neg, RatQ.add_comm (1 : RatQ), ← RatQ.add_assoc,
             RatQ.add_neg_cancel, RatQ.zero_add] at h2
      · have hle0 : dotQI h v ≤ 0 := ratQ_le_of_not_lt hpos
        have hmul0 : α * dotQI h v ≤ 0 := by
          have := RatQ.mul_le_mul_of_nonneg_left hle0 hα_nn
          rwa [RatQ.mul_zero] at this
        have hsum := RatQ.add_le_add (hpol v hv).2 hmul0
        rwa [RatQ.add_zero] at hsum
    have hq1_pol : InPolarQ X q1 := by
      intro v hv
      refine ⟨?_, hq1_ub v hv⟩
      have hneg := hq1_ub (fun i => -(v i)) (hanti v hv)
      rw [dotQI_neg_right] at hneg
      have := RatQ.neg_le_neg hneg
      rwa [RatQ.neg_neg] at this
    have hq1_act : ∀ v ∈ vstar :: S, dotQI q1 v = 1 := by
      intro v hv
      cases hv with
      | head =>
        rw [hdot_q1 vstar]
        dsimp only [α, αScore]
        rw [RatQ.div_mul_cancel _ hvstar_dot_ne, RatQ.sub_eq_add_neg,
            RatQ.add_comm (1 : RatQ), ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
      | tail _ hvS =>
        rw [hdot_q1 v, hortho v hvS, RatQ.mul_zero, RatQ.add_zero, hact v hvS]
    have hnorm_ge : normSqQ q ≤ normSqQ q1 := by
      dsimp only [q1]
      rw [normSqQ_add_smul]
      have h1 : (0 : RatQ) ≤ (RatQ.ofInt 2 * α) * dotQ q h :=
        RatQ.mul_nonneg (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.ofInt 2) hα_nn) hqh_nn
      have h2 : (0 : RatQ) ≤ (α * α) * normSqQ h :=
        RatQ.mul_nonneg (ratQ_sq_nonneg α) (normSqQ_nonneg h)
      have h12 : (0 : RatQ) ≤ (RatQ.ofInt 2 * α) * dotQ q h + (α * α) * normSqQ h := by
        have := RatQ.add_le_add h1 h2; rwa [RatQ.add_zero] at this
      rw [RatQ.add_assoc]
      have := RatQ.add_le_add_left h12 (normSqQ q)
      rwa [RatQ.add_zero] at this
    have hli' : LinIndep ((vstar :: S).map ofIntVec) := by
      simp only [List.map_cons]
      apply linIndep_cons_of_ortho hli
      · intro v hv
        rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        exact hortho w hw
      · exact hvstar_dot_ne
    have hsub' : ∀ v ∈ vstar :: S, v ∈ X := by
      intro v hv
      cases hv with
      | head => exact hvstar_mem
      | tail _ hvS => exact hsub v hvS
    rcases polar_vertex_climb hanti hspan k (vstar :: S) q1 (by simp; omega) hsub' hli' hq1_pol hq1_act with
      ⟨S', q', hS'len, hS'sub, hS'ker, hq'pol, hq'act, hq'norm⟩
    exact ⟨S', q', hS'len, hS'sub, hS'ker, hq'pol, hq'act, RatQ.le_trans hnorm_ge hq'norm⟩

/-- Symbolic finite enumeration of all `k`-tuples from a list `X` (never evaluated at runtime;
    used purely to witness finiteness of polar extreme vertices constructively). -/
def tuplesOfLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, X => X.flatMap (fun a => (tuplesOfLen k X).map (fun rest => a :: rest))

theorem mem_tuplesOfLen {α : Type} {X : List α} :
    ∀ {k : Nat} {S : List α}, S.length = k → (∀ v ∈ S, v ∈ X) → S ∈ tuplesOfLen k X
  | 0, [], _, _ => List.Mem.head _
  | 0, _ :: _, hlen, _ => nomatch hlen
  | _ + 1, [], hlen, _ => nomatch hlen
  | k + 1, a :: rest, hlen, hsub => by
    unfold tuplesOfLen
    rw [List.mem_flatMap]
    refine ⟨a, hsub a (List.Mem.head _), ?_⟩
    exact List.mem_map_of_mem (mem_tuplesOfLen (Nat.succ.inj hlen) (fun v hv => hsub v (List.Mem.tail _ hv)))

def inPolarQBool {d : Nat} (X : List (Fin d → Int)) (q : Fin d → RatQ) : Bool :=
  X.all (fun v => decide (-(1 : RatQ) ≤ dotQI q v ∧ dotQI q v ≤ 1))

theorem inPolarQBool_iff {d : Nat} {X : List (Fin d → Int)} {q : Fin d → RatQ} :
    inPolarQBool X q = true ↔ InPolarQ X q := by
  unfold inPolarQBool InPolarQ
  rw [List.all_eq_true]
  constructor
  · intro h v hv; exact of_decide_eq_true (h v hv)
  · intro h v hv; exact decide_eq_true (h v hv)

def polarCandidates (d : Nat) (X : List (Fin d → Int)) : List (Fin d → RatQ) :=
  (tuplesOfLen d X).filterMap (fun S =>
    match solveLinSys (S.map (fun v => (ofIntVec v, (1 : RatQ)))) with
    | none => none
    | some w => if inPolarQBool X w then some w else none)

theorem mem_polarCandidates_of_vertex {d : Nat} {X : List (Fin d → Int)}
    {S : List (Fin d → Int)} {q : Fin d → RatQ}
    (hlen : S.length = d) (hsub : ∀ v ∈ S, v ∈ X)
    (hker : ∀ h : Fin d → RatQ, (∀ v ∈ S, dotQI h v = 0) → ∀ i : Fin d, h i = 0)
    (hpol : InPolarQ X q) (hact : ∀ v ∈ S, dotQI q v = 1) :
    q ∈ polarCandidates d X := by
  unfold polarCandidates
  rw [List.mem_filterMap]
  refine ⟨S, mem_tuplesOfLen hlen hsub, ?_⟩
  have hsol : solveLinSys (S.map (fun v => (ofIntVec v, (1 : RatQ)))) = some q := by
    apply solveLinSys_unique
    · intro p hp
      rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
      exact hact v hv
    · intro h hortho
      apply hker h
      intro v hv
      exact hortho (ofIntVec v, 1) (List.mem_map_of_mem hv)
  rw [hsol]
  dsimp only
  rw [inPolarQBool_iff.mpr hpol]
  rfl

theorem inPolarQ_of_mem_polarCandidates {d : Nat} {X : List (Fin d → Int)} {w : Fin d → RatQ}
    (hw : w ∈ polarCandidates d X) : InPolarQ X w := by
  unfold polarCandidates at hw
  rw [List.mem_filterMap] at hw
  rcases hw with ⟨S, _, hmatch⟩
  cases hsol : solveLinSys (S.map (fun v => (ofIntVec v, (1 : RatQ)))) with
  | none => rw [hsol] at hmatch; simp at hmatch
  | some w' =>
    rw [hsol] at hmatch
    dsimp only at hmatch
    cases hb : inPolarQBool X w' with
    | false => rw [hb] at hmatch; simp at hmatch
    | true =>
      rw [hb] at hmatch
      simp only [ite_true, Option.some.injEq] at hmatch
      subst hmatch
      exact inPolarQBool_iff.mp hb

/-- Rational Polar-Polytope Maximum Theorem (constructive, zero `Classical.choice`):
    for any finite, antipodal, spanning integer point set `X ⊂ Z^d`, there exists an
    exact rational extreme vertex `w* ∈ P°(X) ∩ RatQ^d` maximizing `‖q‖^2` over ALL
    `q ∈ P°(X) ∩ RatQ^d`. -/
theorem polar_max_is_rational {d : Nat} {X : List (Fin d → Int)}
    (hanti : IsAntipodal X) (hspan : SpansQ X) :
    ∃ wstar : Fin d → RatQ,
      InPolarQ X wstar ∧ ∀ q : Fin d → RatQ, InPolarQ X q → normSqQ q ≤ normSqQ wstar := by
  have hzero_pol : InPolarQ X (fun _ => 0) := by
    intro v _
    have hz : dotQI (fun _ => 0) v = 0 := by
      change sumFinQ (fun i => (0 : RatQ) * RatQ.ofInt (v i)) = 0
      rw [sumFinQ_congr (g := fun _ => 0) (fun i => RatQ.zero_mul _)]
      exact sumFinQ_zero
    rw [hz]
    exact ⟨by decide, by decide⟩
  rcases polar_vertex_climb hanti hspan d [] (fun _ => 0) (by simp) (fun _ h => nomatch h)
      linIndep_nil hzero_pol (fun _ h => nomatch h) with
    ⟨S0, q0, hS0len, hS0sub, hS0ker, hq0pol, hq0act, _⟩
  have hq0_mem : q0 ∈ polarCandidates d X :=
    mem_polarCandidates_of_vertex hS0len hS0sub hS0ker hq0pol hq0act
  have hcand_ne : polarCandidates d X ≠ [] := by
    intro hemp; rw [hemp] at hq0_mem; cases hq0_mem
  let wstar := argmaxQ normSqQ (polarCandidates d X) hcand_ne
  refine ⟨wstar, inPolarQ_of_mem_polarCandidates (argmaxQ_mem normSqQ _ hcand_ne), ?_⟩
  intro q hq
  rcases polar_vertex_climb hanti hspan d [] q (by simp) (fun _ h => nomatch h)
      linIndep_nil hq (fun _ h => nomatch h) with
    ⟨S', q', hS'len, hS'sub, hS'ker, hq'pol, hq'act, hq'ge⟩
  have hq'_mem : q' ∈ polarCandidates d X :=
    mem_polarCandidates_of_vertex hS'len hS'sub hS'ker hq'pol hq'act
  exact RatQ.le_trans hq'ge (argmaxQ_ge normSqQ _ hcand_ne q' hq'_mem)

/-! ### Part 4: Constructive `CReal` Density Lift (Zero `Classical.choice`) -/

theorem sumFinC_congr {n : Nat} {f g : Fin n → CReal} (h : ∀ i, f i = g i) :
    sumFinC f = sumFinC g :=
  crealRingView.sumFinR_congr h

theorem sumFinC_add {n : Nat} (f g : Fin n → CReal) :
    sumFinC (fun i => f i + g i) = sumFinC f + sumFinC g :=
  crealRingView.sumFinR_add f g

theorem sumFinC_neg {n : Nat} (f : Fin n → CReal) :
    sumFinC (fun i => -(f i)) = -(sumFinC f) :=
  crealRingView.sumFinR_neg f

theorem sumFinC_sub {n : Nat} (f g : Fin n → CReal) :
    sumFinC (fun i => f i - g i) = sumFinC f - sumFinC g := by
  have hf : (fun i => f i - g i) = (fun i => f i + -(g i)) := by
    funext i; exact CReal.sub_eq_add_neg _ _
  rw [hf, sumFinC_add, sumFinC_neg, ← CReal.sub_eq_add_neg]

theorem sumFinC_ofRat {n : Nat} (f : Fin n → RatQ) :
    sumFinC (fun i => CReal.ofRat (f i)) = CReal.ofRat (sumFinQ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumFinC (fun i : Fin n => CReal.ofRat (f i.castSucc)) + CReal.ofRat (f (Fin.last n)) =
      CReal.ofRat (sumFinQ (fun i : Fin n => f i.castSucc) + f (Fin.last n))
    rw [ih, CReal.ofRat_add]

theorem dotCI_ofRat {d : Nat} (a : Fin d → RatQ) (v : Fin d → Int) :
    dotCI (fun i => CReal.ofRat (a i)) v = CReal.ofRat (dotQI a v) := by
  unfold dotCI dotC dotQI dotQ RingView.dotR
  change sumFinC (fun i => CReal.ofRat (a i) * CReal.ofRat (RatQ.ofInt (v i))) =
    CReal.ofRat (sumFinQ (fun i => a i * RatQ.ofInt (v i)))
  rw [← sumFinC_ofRat]
  exact crealRingView.sumFinR_congr (fun i => (CReal.ofRat_mul _ _).symm)

theorem normSqC_ofRat {d : Nat} (a : Fin d → RatQ) :
    normSqC (fun i => CReal.ofRat (a i)) = CReal.ofRat (normSqQ a) := by
  unfold normSqC normSqQ RingView.normSqR RingView.dotR
  change sumFinC (fun i => CReal.ofRat (a i) * CReal.ofRat (a i)) =
    CReal.ofRat (sumFinQ (fun i => a i * a i))
  rw [← sumFinC_ofRat]
  exact crealRingView.sumFinR_congr (fun i => (CReal.ofRat_mul _ _).symm)

theorem sumFinC_le_sumFinC {n : Nat} {f g : Fin n → CReal} (h : ∀ i, f i ≤ g i) :
    sumFinC f ≤ sumFinC g := by
  induction n with
  | zero => exact CReal.le_refl 0
  | succ n ih =>
    change sumFinC (fun i : Fin n => f i.castSucc) + f (Fin.last n) ≤
      sumFinC (fun i : Fin n => g i.castSucc) + g (Fin.last n)
    exact creal_add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem creal_neg_le_neg {a b : CReal} (h : a ≤ b) : -b ≤ -a := by
  have h1 := creal_sub_le_sub (CReal.le_refl (0 : CReal)) h
  rwa [CReal.sub_eq_add_neg, CReal.zero_add, CReal.sub_eq_add_neg, CReal.zero_add] at h1

theorem creal_mul_le_of_bounds {x : CReal} {ε B : RatQ} (_hε : 0 ≤ ε) (_hB : 0 ≤ B)
    (hxlo : CReal.ofRat (-ε) ≤ x) (hxhi : x ≤ CReal.ofRat ε)
    {y : CReal} (hylo : CReal.ofRat (-B) ≤ y) (hyhi : y ≤ CReal.ofRat B) :
    x * y ≤ CReal.ofRat (ε * B) := by
  -- Use `(ε - x) ≥ 0`, `(B - y) ≥ 0`, `(ε + x) ≥ 0`, `(B + y) ≥ 0`:
  -- Wait: `2 (ε B - x y) = (ε - x)(B + y) + (ε + x)(B - y) ≥ 0`!
  -- Even simpler: `(ε - x)(B + y) + (ε + x)(B - y) = 2 ε B - 2 x y ≥ 0`!
  have h1 : (0 : CReal) ≤ CReal.ofRat ε - x := by
    have := creal_sub_le_sub hxhi (CReal.le_refl x)
    rwa [CReal.sub_self] at this
  have h2 : (0 : CReal) ≤ CReal.ofRat B + y := by
    have := creal_add_le_add (CReal.le_refl (CReal.ofRat B)) hylo
    rwa [← CReal.ofRat_add, RatQ.add_neg_cancel] at this
  have h3 : (0 : CReal) ≤ CReal.ofRat ε + x := by
    have := creal_add_le_add (CReal.le_refl (CReal.ofRat ε)) hxlo
    rwa [← CReal.ofRat_add, RatQ.add_neg_cancel] at this
  have h4 : (0 : CReal) ≤ CReal.ofRat B - y := by
    have := creal_sub_le_sub hyhi (CReal.le_refl y)
    rwa [CReal.sub_self] at this
  have hp1 : (0 : CReal) ≤ (CReal.ofRat ε - x) * (CReal.ofRat B + y) := by
    have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h1 (CReal.le_refl 0) h2
    rwa [CReal.zero_mul] at this
  have hp2 : (0 : CReal) ≤ (CReal.ofRat ε + x) * (CReal.ofRat B - y) := by
    have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h3 (CReal.le_refl 0) h4
    rwa [CReal.zero_mul] at this
  have hsum : (0 : CReal) ≤
      (CReal.ofRat ε - x) * (CReal.ofRat B + y) + (CReal.ofRat ε + x) * (CReal.ofRat B - y) := by
    have := creal_add_le_add hp1 hp2
    rwa [CReal.add_zero] at this
  have halg : (CReal.ofRat ε - x) * (CReal.ofRat B + y) + (CReal.ofRat ε + x) * (CReal.ofRat B - y) =
      CReal.ofRat (RatQ.ofInt 2) * (CReal.ofRat (ε * B) - x * y) := by
    let E := CReal.ofRat ε
    let K := CReal.ofRat B
    have h2' : CReal.ofRat (RatQ.ofInt 2) = (1 : CReal) + 1 := by
      have : RatQ.ofInt 2 = (1 : RatQ) + 1 := by decide
      rw [this, CReal.ofRat_add]; rfl
    rw [CReal.ofRat_mul, h2', CReal.add_mul (1 : CReal) 1, CReal.one_mul]
    rw [CReal.sub_mul, CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.mul_sub, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg]
    rw [CReal.neg_add]
    -- Both sides equal `(E*K + -(x*y)) + (E*K + -(x*y))` after cancelling `E*y` and `x*K`!
    let a := E * K
    let b := E * y
    let c := x * K
    let d := x * y
    have hL : ((a + b) + (-c + -d)) + ((a + -b) + (c + -d)) = (a + -d) + (a + -d) := by
      calc ((a + b) + (-c + -d)) + ((a + -b) + (c + -d))
          = ((a + b) + (a + -b)) + ((-c + -d) + (c + -d)) := by
              rw [CReal.add_assoc (a + b), CReal.add_left_comm (-c + -d) (a + -b), ← CReal.add_assoc]
        _ = (a + a) + (-d + -d) := by
              have hA : (a + b) + (a + -b) = a + a := by
                calc (a + b) + (a + -b) = (a + a) + (b + -b) := by
                        rw [CReal.add_assoc a b, CReal.add_left_comm b a (-b), ← CReal.add_assoc]
                  _ = a + a := by rw [CReal.add_neg_cancel, CReal.add_zero]
              have hC : (-c + -d) + (c + -d) = -d + -d := by
                calc (-c + -d) + (c + -d) = (-c + c) + (-d + -d) := by
                        rw [CReal.add_assoc (-c) (-d), CReal.add_left_comm (-d) c (-d), ← CReal.add_assoc]
                  _ = -d + -d := by rw [CReal.neg_add_cancel, CReal.zero_add]
              rw [hA, hC]
        _ = (a + -d) + (a + -d) := by
              rw [CReal.add_assoc a a, CReal.add_left_comm a (-d) (-d), ← CReal.add_assoc]
    exact hL
  rw [halg] at hsum
  -- Multiply by `1/2 > 0`
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.inv (RatQ.ofInt 2)) :=
    CReal.ofRat_le_ofRat.mpr (by decide)
  have hm := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hhalf_nn (CReal.le_refl 0) hsum
  rw [CReal.zero_mul, ← CReal.mul_assoc, ← CReal.ofRat_mul,
      RatQ.inv_mul_cancel (by decide : RatQ.ofInt 2 ≠ 0)] at hm
  change (0 : CReal) ≤ (1 : CReal) * (CReal.ofRat (ε * B) - x * y) at hm
  rw [CReal.one_mul] at hm
  have hfin := creal_add_le_add hm (CReal.le_refl (x * y))
  rwa [CReal.zero_add, CReal.sub_add_cancel] at hfin

theorem creal_mul_ofInt_bounds {x : CReal} {ε : RatQ} (hε : 0 ≤ ε)
    (hxlo : CReal.ofRat (-ε) ≤ x) (hxhi : x ≤ CReal.ofRat ε) (c : Int) :
    CReal.ofRat (-(RatQ.ofNat c.natAbs * ε)) ≤ x * CReal.ofRat (RatQ.ofInt c) ∧
    x * CReal.ofRat (RatQ.ofInt c) ≤ CReal.ofRat (RatQ.ofNat c.natAbs * ε) := by
  have hB : (0 : RatQ) ≤ RatQ.ofNat c.natAbs := RatQ.ofNat_nonneg c.natAbs
  have hclo : CReal.ofRat (-(RatQ.ofNat c.natAbs)) ≤ CReal.ofRat (RatQ.ofInt c) := by
    apply CReal.ofRat_le_ofRat.mpr
    have : (-(c.natAbs : Int)) ≤ c := by omega
    rw [show -(RatQ.ofNat c.natAbs) = RatQ.ofInt (-(c.natAbs : Int)) from (RatQ.ofInt_neg _).symm]
    change PreRat.le (PreRat.ofInt (-(c.natAbs : Int))) (PreRat.ofInt c)
    unfold PreRat.le PreRat.ofInt; dsimp only; omega
  have hchi : CReal.ofRat (RatQ.ofInt c) ≤ CReal.ofRat (RatQ.ofNat c.natAbs) := by
    apply CReal.ofRat_le_ofRat.mpr
    have : c ≤ (c.natAbs : Int) := by omega
    change PreRat.le (PreRat.ofInt c) (PreRat.ofInt (c.natAbs : Int))
    unfold PreRat.le PreRat.ofInt; dsimp only; omega
  constructor
  · have hnx_lo : CReal.ofRat (-ε) ≤ -x := by
      have := creal_neg_le_neg hxhi; rwa [← CReal.ofRat_neg] at this
    have hnx_hi : -x ≤ CReal.ofRat ε := by
      have := creal_neg_le_neg hxlo; rwa [← CReal.ofRat_neg, RatQ.neg_neg] at this
    have hup := creal_mul_le_of_bounds hε hB hnx_lo hnx_hi hclo hchi
    rw [CReal.neg_mul, RatQ.mul_comm ε] at hup
    have := creal_neg_le_neg hup
    rwa [CReal.neg_neg, ← CReal.ofRat_neg] at this
  · have hup := creal_mul_le_of_bounds hε hB hxlo hxhi hclo hchi
    rwa [RatQ.mul_comm ε] at hup

/-- Constructive coordinate-wise rational approximation for `Fin d → CReal`
    (uses only `Quot.ind` into `Prop`, ZERO `Classical.choice`!). -/
theorem fin_creal_approx : ∀ (d : Nat) (q : Fin d → CReal) (k : Nat),
    ∃ a : Fin d → RatQ, ∀ i : Fin d,
      CReal.ofRat (a i - RatQ.invNat (k + 1)) ≤ q i ∧
      q i ≤ CReal.ofRat (a i + RatQ.invNat (k + 1))
  | 0, _, _ => ⟨(fun i => nomatch i), (fun i => nomatch i)⟩
  | d + 1, q, k => by
    rcases fin_creal_approx d (fun i : Fin d => q i.castSucc) k with ⟨a', ha'⟩
    have hlast : ∃ r : RatQ,
        CReal.ofRat (r - RatQ.invNat (k + 1)) ≤ q (Fin.last d) ∧
        q (Fin.last d) ≤ CReal.ofRat (r + RatQ.invNat (k + 1)) := by
      generalize q (Fin.last d) = z
      induction z using Quot.ind with
      | _ u => exact ⟨u.approx k, regReal_approx_bounds u k⟩
    rcases hlast with ⟨r, hlo, hhi⟩
    refine ⟨finSnoc r a', ?_⟩
    intro i
    refine fin_last_or_castSucc
      (fun i =>
        CReal.ofRat (finSnoc r a' i - RatQ.invNat (k + 1)) ≤ q i ∧
        q i ≤ CReal.ofRat (finSnoc r a' i + RatQ.invNat (k + 1))) ?_ ?_ i
    · rw [finSnoc_last]; exact ⟨hlo, hhi⟩
    · intro j; rw [finSnoc_castSucc]; exact ha' j

def sumFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem sumFinQ_ofNat {n : Nat} (f : Fin n → Nat) :
    sumFinQ (fun i => RatQ.ofNat (f i)) = RatQ.ofNat (sumFinNat f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumFinQ (fun i : Fin n => RatQ.ofNat (f i.castSucc)) + RatQ.ofNat (f (Fin.last n)) =
      RatQ.ofNat (sumFinNat (fun i : Fin n => f i.castSucc) + f (Fin.last n))
    rw [ih]
    change RatQ.ofInt _ + RatQ.ofInt _ = RatQ.ofInt _
    rw [← RatQ.ofInt_add]
    exact congrArg RatQ.ofInt (by omega)

def vecL1 {d : Nat} (v : Fin d → Int) : Nat :=
  sumFinNat (fun i => (v i).natAbs)

def listMaxNat : List Nat → Nat
  | [] => 0
  | a :: xs => Nat.max a (listMaxNat xs)

theorem le_listMaxNat {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ listMaxNat l := by
  induction l with
  | nil => cases hx
  | cons a xs ih =>
    unfold listMaxNat
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ hxs => exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)

theorem ratQ_abs_le_one_add_sq (x : RatQ) : RatQ.abs x ≤ (1 : RatQ) + x * x := by
  have hsq : (0 : RatQ) ≤ (RatQ.abs x - 1) * (RatQ.abs x - 1) := ratQ_sq_nonneg _
  have habs_sq : RatQ.abs x * RatQ.abs x = x * x := by
    by_cases hx : 0 ≤ x
    · rw [RatQ.abs_of_nonneg hx]
    · have hle := RatQ.le_of_lt (ratQ_lt_of_not_le hx)
      rw [RatQ.abs_of_nonpos hle, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  have hexp : (RatQ.abs x - 1) * (RatQ.abs x - 1) = (x * x + 1) - (RatQ.abs x + RatQ.abs x) := by
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_one, RatQ.one_mul, habs_sq]
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.neg_add, RatQ.neg_neg, RatQ.neg_add]
    let A := x * x
    let B := RatQ.abs x
    calc (A + -B) + (-B + 1) = A + ((-B + -B) + 1) := by rw [RatQ.add_assoc, ← RatQ.add_assoc (-B)]
      _ = A + (1 + (-B + -B)) := by rw [RatQ.add_comm (-B + -B) 1]
      _ = (A + 1) + (-B + -B) := (RatQ.add_assoc _ _ _).symm
  rw [hexp] at hsq
  have h2le : RatQ.abs x + RatQ.abs x ≤ x * x + 1 := RatQ.sub_nonneg_iff.mp hsq
  have h1le : RatQ.abs x ≤ RatQ.abs x + RatQ.abs x := by
    have := RatQ.add_le_add_left (RatQ.abs_nonneg x) (RatQ.abs x)
    rwa [RatQ.add_zero] at this
  have hfin := RatQ.le_trans h1le h2le
  rwa [RatQ.add_comm] at hfin

theorem ratQ_coord_sq_le_normSqQ {d : Nat} (a : Fin d → RatQ) (j : Fin d) :
    a j * a j ≤ normSqQ a := by
  induction d with
  | zero => exact nomatch j
  | succ d ih =>
    change a j * a j ≤ normSqQ (fun i : Fin d => a i.castSucc) + a (Fin.last d) * a (Fin.last d)
    refine Fin.lastCases ?_ ?_ j
    · have := RatQ.add_le_add_right (normSqQ_nonneg (fun i : Fin d => a i.castSucc))
        (a (Fin.last d) * a (Fin.last d))
      rwa [RatQ.zero_add] at this
    · intro j'
      have h1 := ih (fun i : Fin d => a i.castSucc) j'
      have h2 := RatQ.add_le_add_left (ratQ_sq_nonneg (a (Fin.last d)))
        (normSqQ (fun i : Fin d => a i.castSucc))
      rw [RatQ.add_zero] at h2
      exact RatQ.le_trans h1 h2

/-- Global `CReal` Optimality Lift (ZERO `Classical.choice`!):
    if `W : RatQ` upper-bounds `‖a‖^2` for all rational points `a ∈ P°(X) ∩ RatQ^d`,
    then `CReal.ofRat W` upper-bounds `‖q‖^2` for ALL constructive reals `q : Fin d → CReal`
    in `P°(X)`! -/
theorem polar_max_extends_to_creal {d : Nat} {X : List (Fin d → Int)} {W : RatQ}
    (hWnn : (0 : RatQ) ≤ W)
    (hrat : ∀ a : Fin d → RatQ, InPolarQ X a → normSqQ a ≤ W)
    (q : Fin d → CReal) (hq : InPolarC X q) :
    normSqC q ≤ CReal.ofRat W := by
  let M : Nat := listMaxNat (X.map vecL1)
  let Mq : RatQ := RatQ.ofNat M
  have hMnn : (0 : RatQ) ≤ Mq := RatQ.ofNat_nonneg M
  let onePlusM : RatQ := (1 : RatQ) + Mq
  have h1M_nn : (0 : RatQ) ≤ onePlusM := by
    have := RatQ.add_le_add (by decide : (0 : RatQ) ≤ 1) hMnn
    rwa [RatQ.add_zero] at this
  let Bcoord : RatQ := (1 : RatQ) + (onePlusM * onePlusM) * W
  have hBcoord_nn : (0 : RatQ) ≤ Bcoord := by
    have hprod := RatQ.mul_nonneg (RatQ.mul_nonneg h1M_nn h1M_nn) hWnn
    have := RatQ.add_le_add (by decide : (0 : RatQ) ≤ 1) hprod
    rwa [RatQ.add_zero] at this
  let Cconst : RatQ :=
    ((RatQ.ofInt 2 * Mq + Mq * Mq) * W) +
    RatQ.ofNat d * (RatQ.ofInt 2 * Bcoord + 1)
  have hCnn : (0 : RatQ) ≤ Cconst := by
    have h1 : (0 : RatQ) ≤ RatQ.ofInt 2 * Mq + Mq * Mq := by
      have := RatQ.add_le_add
        (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.ofInt 2) hMnn)
        (RatQ.mul_nonneg hMnn hMnn)
      rwa [RatQ.add_zero] at this
    have h2 : (0 : RatQ) ≤ RatQ.ofInt 2 * Bcoord + 1 := by
      have := RatQ.add_le_add
        (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.ofInt 2) hBcoord_nn)
        (by decide : (0 : RatQ) ≤ 1)
      rwa [RatQ.add_zero] at this
    have h3 := RatQ.add_le_add (RatQ.mul_nonneg h1 hWnn) (RatQ.mul_nonneg (RatQ.ofNat_nonneg d) h2)
    rwa [RatQ.add_zero] at h3
  apply creal_le_of_forall_add_invNat hCnn
  intro k
  let ε : RatQ := RatQ.invNat (k + 1)
  have hε_nn : (0 : RatQ) ≤ ε := RatQ.invNat_nonneg (Nat.succ_pos k)
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [RatQ.invNat_eq_one_div (k + 1) (Nat.succ_pos k),
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos k)), RatQ.one_mul]
    change RatQ.ofNat 1 ≤ RatQ.ofNat (k + 1)
    exact RatQ.ofNat_le_ofNat (by omega)
  rcases fin_creal_approx d q k with ⟨a, ha⟩
  -- For each `i`, `q i - a i ∈ [-ε, ε]`
  have hdiff : ∀ i : Fin d,
      CReal.ofRat (-ε) ≤ q i - CReal.ofRat (a i) ∧
      q i - CReal.ofRat (a i) ≤ CReal.ofRat ε := by
    intro i
    constructor
    · have h1 := creal_sub_le_sub (ha i).1 (CReal.le_refl (CReal.ofRat (a i)))
      rw [← CReal.ofRat_sub, RatQ.sub_eq_add_neg (a i - ε), RatQ.sub_eq_add_neg,
          RatQ.add_comm (a i) (-ε), RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h1
      exact h1
    · have h1 := creal_sub_le_sub (ha i).2 (CReal.le_refl (CReal.ofRat (a i)))
      rw [← CReal.ofRat_sub, RatQ.add_comm (a i) ε, RatQ.add_sub_cancel] at h1
      exact h1
  -- Show `s := 1 + Mq * ε ≥ 1 > 0` scales `a` into `P°(X) ∩ RatQ^d`
  let s : RatQ := (1 : RatQ) + Mq * ε
  have hs_ge1 : (1 : RatQ) ≤ s := by
    have := RatQ.add_le_add_left (RatQ.mul_nonneg hMnn hε_nn) (1 : RatQ)
    rwa [RatQ.add_zero] at this
  have hs_pos : (0 : RatQ) < s := RatQ.lt_of_lt_of_le (by decide : (0 : RatQ) < 1) hs_ge1
  have hs_ne : s ≠ 0 := fun hz => by
    rw [hz] at hs_pos
    exact ((RatQ.lt_iff_le_not_le 0 0).mp hs_pos).2 (RatQ.le_refl 0)
  have hs_le1M : s ≤ onePlusM := by
    apply RatQ.add_le_add_left
    have := RatQ.mul_le_mul_of_nonneg_left hε_le1 hMnn
    rwa [RatQ.mul_one] at this
  have ha_scaled_pol : InPolarQ X (fun i => a i / s) := by
    intro v hv
    have hvL1_le : vecL1 v ≤ M := le_listMaxNat (List.mem_map_of_mem hv)
    have hvL1_leQ : RatQ.ofNat (vecL1 v) ≤ Mq := RatQ.ofNat_le_ofNat hvL1_le
    -- `dotCI q v - CReal.ofRat (dotQI a v) = sumFinC (fun i => (q i - a i) * v i)`
    have hdot_diff : dotCI q v - CReal.ofRat (dotQI a v) =
        sumFinC (fun i => (q i - CReal.ofRat (a i)) * CReal.ofRat (RatQ.ofInt (v i))) := by
      rw [← dotCI_ofRat a v]
      change sumFinC (fun i => q i * CReal.ofRat (RatQ.ofInt (v i))) -
          sumFinC (fun i => CReal.ofRat (a i) * CReal.ofRat (RatQ.ofInt (v i))) = _
      rw [← sumFinC_sub]
      exact sumFinC_congr (fun i => (CReal.sub_mul _ _ _).symm)
    have hterm_lo : ∀ i : Fin d,
        CReal.ofRat (-(RatQ.ofNat (v i).natAbs * ε)) ≤
        (q i - CReal.ofRat (a i)) * CReal.ofRat (RatQ.ofInt (v i)) :=
      fun i => (creal_mul_ofInt_bounds hε_nn (hdiff i).1 (hdiff i).2 (v i)).1
    have hterm_hi : ∀ i : Fin d,
        (q i - CReal.ofRat (a i)) * CReal.ofRat (RatQ.ofInt (v i)) ≤
        CReal.ofRat (RatQ.ofNat (v i).natAbs * ε) :=
      fun i => (creal_mul_ofInt_bounds hε_nn (hdiff i).1 (hdiff i).2 (v i)).2
    have hsum_hi : dotCI q v - CReal.ofRat (dotQI a v) ≤ CReal.ofRat (Mq * ε) := by
      rw [hdot_diff]
      have h1 := sumFinC_le_sumFinC hterm_hi
      rw [sumFinC_ofRat, sumFinQ_mul_right, sumFinQ_ofNat] at h1
      exact CReal.le_trans h1 (CReal.ofRat_le_ofRat.mpr (RatQ.mul_le_mul_of_nonneg_right hvL1_leQ hε_nn))
    have hsum_lo : CReal.ofRat (-(Mq * ε)) ≤ dotCI q v - CReal.ofRat (dotQI a v) := by
      rw [hdot_diff]
      have h1 := sumFinC_le_sumFinC hterm_lo
      rw [sumFinC_ofRat, sumFinQ_neg, sumFinQ_mul_right, sumFinQ_ofNat] at h1
      have hle' : -(Mq * ε) ≤ -(RatQ.ofNat (vecL1 v) * ε) :=
        RatQ.neg_le_neg (RatQ.mul_le_mul_of_nonneg_right hvL1_leQ hε_nn)
      exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr hle') h1
    have hq_dot_hi : dotQI a v ≤ s := by
      apply CReal.ofRat_le_ofRat.mp
      -- `a·v = q·v - (q·v - a·v) ≤ 1 - (-Mq*ε) = 1 + Mq*ε = s`
      have hsub := creal_sub_le_sub (hq v hv).2 hsum_lo
      rw [CReal.sub_eq_add_neg (dotCI q v), CReal.sub_eq_add_neg (dotCI q v),
          CReal.neg_add, CReal.neg_neg, ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add] at hsub
      change CReal.ofRat (dotQI a v) ≤ CReal.ofRat 1 - CReal.ofRat (-(Mq * ε)) at hsub
      rw [← CReal.ofRat_sub, RatQ.sub_eq_add_neg, RatQ.neg_neg] at hsub
      exact hsub
    have hq_dot_lo : -s ≤ dotQI a v := by
      apply CReal.ofRat_le_ofRat.mp
      have hsub := creal_sub_le_sub (hq v hv).1 hsum_hi
      rw [CReal.sub_eq_add_neg (dotCI q v), CReal.sub_eq_add_neg (dotCI q v),
          CReal.neg_add, CReal.neg_neg, ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add] at hsub
      change CReal.ofRat (-1) - CReal.ofRat (Mq * ε) ≤ CReal.ofRat (dotQI a v) at hsub
      rw [← CReal.ofRat_sub, RatQ.sub_eq_add_neg] at hsub
      have hneg_s : -(1 : RatQ) + -(Mq * ε) = -s := (RatQ.neg_add 1 (Mq * ε)).symm
      rwa [hneg_s] at hsub
    have hscaled : dotQI (fun i => a i / s) v = dotQI a v / s := by
      unfold dotQI dotQ RingView.dotR
      change sumFinQ (fun i => (a i / s) * RatQ.ofInt (v i)) =
        sumFinQ (fun i => a i * RatQ.ofInt (v i)) / s
      have heq : sumFinQ (fun i => (a i / s) * RatQ.ofInt (v i)) =
          sumFinQ (fun i => (a i * RatQ.ofInt (v i)) * RatQ.inv s) :=
        sumFinQ_congr (fun i => by
          change (a i * RatQ.inv s) * RatQ.ofInt (v i) = _
          rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv s), ← RatQ.mul_assoc])
      rw [heq, sumFinQ_mul_right]
      rfl
    rw [hscaled]
    constructor
    · have h1 := RatQ.mul_le_mul_of_nonneg_right hq_dot_lo (RatQ.le_of_lt (RatQ.inv_pos hs_pos))
      change (-s) * RatQ.inv s ≤ dotQI a v / s at h1
      rw [RatQ.neg_mul, RatQ.mul_inv_cancel hs_ne] at h1
      exact h1
    · rw [RatQ.div_le_iff hs_pos, RatQ.one_mul]
      exact hq_dot_hi
  -- Rational bound gives `normSqQ a ≤ s^2 * W`
  have hnorm_scaled : normSqQ (fun i => a i / s) ≤ W := hrat _ ha_scaled_pol
  have hnorm_eq : normSqQ (fun i => a i / s) = normSqQ a / (s * s) := by
    unfold normSqQ RingView.normSqR RingView.dotR
    change sumFinQ (fun i => (a i / s) * (a i / s)) = sumFinQ (fun i => a i * a i) / (s * s)
    have h1 : sumFinQ (fun i => (a i / s) * (a i / s)) =
        sumFinQ (fun i => (a i * a i) * RatQ.inv (s * s)) := by
      apply sumFinQ_congr; intro i
      rw [RatQ.inv_mul_rev s s hs_ne hs_ne]
      change (a i * RatQ.inv s) * (a i * RatQ.inv s) = _
      calc (a i * RatQ.inv s) * (a i * RatQ.inv s)
          = a i * (RatQ.inv s * (a i * RatQ.inv s)) := RatQ.mul_assoc _ _ _
        _ = a i * (a i * (RatQ.inv s * RatQ.inv s)) := by rw [RatQ.mul_left_comm (RatQ.inv s)]
        _ = (a i * a i) * (RatQ.inv s * RatQ.inv s) := (RatQ.mul_assoc _ _ _).symm
    rw [h1, sumFinQ_mul_right]
    rfl
  rw [hnorm_eq, RatQ.div_le_iff (RatQ.mul_pos hs_pos hs_pos)] at hnorm_scaled
  have hnorm_a_le : normSqQ a ≤ (s * s) * W := by rwa [RatQ.mul_comm W (s * s)] at hnorm_scaled
  -- Bound `normSqQ a ≤ (1 + M)^2 * W` (for coordinate bound) and `≤ W + (2M + M^2)*W*ε`
  have hs2_le1M : s * s ≤ onePlusM * onePlusM :=
    RatQ.mul_le_mul_of_nonneg (RatQ.le_of_lt hs_pos) hs_le1M (RatQ.le_of_lt hs_pos) hs_le1M
  have hnorm_a_unif : normSqQ a ≤ (onePlusM * onePlusM) * W :=
    RatQ.le_trans hnorm_a_le (RatQ.mul_le_mul_of_nonneg_right hs2_le1M hWnn)
  have hs2_eps : s * s ≤ (1 : RatQ) + (RatQ.ofInt 2 * Mq + Mq * Mq) * ε := by
    have hexp : s * s = (1 : RatQ) + (RatQ.ofInt 2 * Mq) * ε + (Mq * Mq) * (ε * ε) := by
      have h2 : RatQ.ofInt 2 = (1 : RatQ) + 1 := by decide
      have h2M : (RatQ.ofInt 2 * Mq) * ε = Mq * ε + Mq * ε := by
        rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul]
      have hsq : (Mq * ε) * (Mq * ε) = (Mq * Mq) * (ε * ε) := by
        calc (Mq * ε) * (Mq * ε) = Mq * (ε * (Mq * ε)) := RatQ.mul_assoc _ _ _
          _ = Mq * (Mq * (ε * ε)) := by rw [RatQ.mul_left_comm ε Mq ε]
          _ = (Mq * Mq) * (ε * ε) := (RatQ.mul_assoc _ _ _).symm
      calc s * s
          = (1 + Mq * ε) * (1 + Mq * ε) := rfl
        _ = 1 * (1 + Mq * ε) + (Mq * ε) * (1 + Mq * ε) := RatQ.add_mul _ _ _
        _ = (1 + Mq * ε) + (Mq * ε * 1 + (Mq * ε) * (Mq * ε)) := by
              rw [RatQ.one_mul, RatQ.mul_add]
        _ = (1 + Mq * ε) + (Mq * ε + (Mq * Mq) * (ε * ε)) := by
              rw [RatQ.mul_one, hsq]
        _ = (1 + Mq * ε + Mq * ε) + (Mq * Mq) * (ε * ε) := (RatQ.add_assoc _ _ _).symm
        _ = (1 + (Mq * ε + Mq * ε)) + (Mq * Mq) * (ε * ε) := by rw [RatQ.add_assoc (1 : RatQ)]
        _ = 1 + (RatQ.ofInt 2 * Mq) * ε + (Mq * Mq) * (ε * ε) := by rw [h2M]
    rw [hexp, RatQ.add_assoc, RatQ.add_mul]
    apply RatQ.add_le_add_left
    apply RatQ.add_le_add_left
    have hε2 : ε * ε ≤ ε := by
      have := RatQ.mul_le_mul_of_nonneg_left hε_le1 hε_nn
      rwa [RatQ.mul_one] at this
    exact RatQ.mul_le_mul_of_nonneg_left hε2 (RatQ.mul_nonneg hMnn hMnn)
  have hnorm_a_eps : normSqQ a ≤ W + ((RatQ.ofInt 2 * Mq + Mq * Mq) * W) * ε := by
    have h1 := RatQ.le_trans hnorm_a_le (RatQ.mul_le_mul_of_nonneg_right hs2_eps hWnn)
    rw [RatQ.add_mul, RatQ.one_mul] at h1
    have hcomm : ((RatQ.ofInt 2 * Mq + Mq * Mq) * ε) * W = ((RatQ.ofInt 2 * Mq + Mq * Mq) * W) * ε := by
      rw [RatQ.mul_assoc, RatQ.mul_comm ε W, ← RatQ.mul_assoc]
    rwa [hcomm] at h1
  -- Coordinate-wise bound: `q i * q i - (a i * a i) ≤ (2 * Bcoord + 1) * ε`
  have hcoord_sq : ∀ i : Fin d,
      q i * q i - CReal.ofRat (a i * a i) ≤ CReal.ofRat ((RatQ.ofInt 2 * Bcoord + 1) * ε) := by
    intro i
    have hai_le : RatQ.abs (a i) ≤ Bcoord := by
      have h1 := ratQ_abs_le_one_add_sq (a i)
      have h2 := RatQ.le_trans (ratQ_coord_sq_le_normSqQ a i) hnorm_a_unif
      exact RatQ.le_trans h1 (RatQ.add_le_add_left h2 (1 : RatQ))
    have hai_bounds := RatQ.abs_le_iff.mp hai_le
    -- `q i + a i ∈ [-(2 * Bcoord + 1), 2 * Bcoord + 1]`
    have hsum_hi : q i + CReal.ofRat (a i) ≤ CReal.ofRat (RatQ.ofInt 2 * Bcoord + 1) := by
      have h1 := creal_add_le_add (ha i).2 (CReal.le_refl (CReal.ofRat (a i)))
      rw [← CReal.ofRat_add] at h1
      apply CReal.le_trans h1
      apply CReal.ofRat_le_ofRat.mpr
      have h2B : RatQ.ofInt 2 * Bcoord = Bcoord + Bcoord := by
        have : RatQ.ofInt 2 = (1 : RatQ) + 1 := by decide
        rw [this, RatQ.add_mul, RatQ.one_mul]
      rw [h2B]
      have hsum_ab := RatQ.add_le_add (RatQ.add_le_add hai_bounds.2 hε_le1) hai_bounds.2
      calc a i + ε + a i ≤ Bcoord + 1 + Bcoord := hsum_ab
        _ = Bcoord + Bcoord + 1 := by rw [RatQ.add_assoc, RatQ.add_comm (1 : RatQ) Bcoord, ← RatQ.add_assoc]
    have hsum_lo : CReal.ofRat (-(RatQ.ofInt 2 * Bcoord + 1)) ≤ q i + CReal.ofRat (a i) := by
      have h1 := creal_add_le_add (ha i).1 (CReal.le_refl (CReal.ofRat (a i)))
      rw [← CReal.ofRat_add] at h1
      apply CReal.le_trans _ h1
      apply CReal.ofRat_le_ofRat.mpr
      have h2B : RatQ.ofInt 2 * Bcoord = Bcoord + Bcoord := by
        have : RatQ.ofInt 2 = (1 : RatQ) + 1 := by decide
        rw [this, RatQ.add_mul, RatQ.one_mul]
      rw [h2B, RatQ.neg_add, RatQ.neg_add]
      have hne_le : -(1 : RatQ) ≤ -ε := RatQ.neg_le_neg hε_le1
      have hsum_ab := RatQ.add_le_add (RatQ.add_le_add hai_bounds.1 hne_le) hai_bounds.1
      rw [RatQ.sub_eq_add_neg]
      calc -Bcoord + -Bcoord + -1
          = -Bcoord + (-Bcoord + -1) := RatQ.add_assoc _ _ _
        _ = -Bcoord + (-1 + -Bcoord) := by rw [RatQ.add_comm (-Bcoord) (-1)]
        _ = -Bcoord + -1 + -Bcoord := (RatQ.add_assoc _ _ _).symm
        _ ≤ a i + -ε + a i := hsum_ab
    have hfact : q i * q i - CReal.ofRat (a i * a i) =
        (q i - CReal.ofRat (a i)) * (q i + CReal.ofRat (a i)) := by
      rw [CReal.ofRat_mul, CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.mul_comm (CReal.ofRat (a i)) (q i)]
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add]
      let X1 := q i * q i
      let Y1 := q i * CReal.ofRat (a i)
      let Z1 := CReal.ofRat (a i) * CReal.ofRat (a i)
      calc X1 + -Z1 = X1 + ((Y1 + -Y1) + -Z1) := by rw [CReal.add_neg_cancel, CReal.zero_add]
        _ = X1 + (Y1 + (-Y1 + -Z1)) := by rw [CReal.add_assoc Y1 (-Y1) (-Z1)]
        _ = (X1 + Y1) + (-Y1 + -Z1) := (CReal.add_assoc X1 Y1 (-Y1 + -Z1)).symm
    rw [hfact]
    have hB2_nn : (0 : RatQ) ≤ RatQ.ofInt 2 * Bcoord + 1 := by
      have := RatQ.add_le_add
        (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.ofInt 2) hBcoord_nn)
        (by decide : (0 : RatQ) ≤ 1)
      rwa [RatQ.add_zero] at this
    have hup := creal_mul_le_of_bounds hε_nn hB2_nn (hdiff i).1 (hdiff i).2 hsum_lo hsum_hi
    rwa [RatQ.mul_comm ε] at hup
  -- Sum coordinate bounds to bound `normSqC q - CReal.ofRat (normSqQ a)`
  have hnorm_diff : normSqC q - CReal.ofRat (normSqQ a) ≤
      CReal.ofRat ((RatQ.ofNat d * (RatQ.ofInt 2 * Bcoord + 1)) * ε) := by
    rw [← normSqC_ofRat a]
    change sumFinC (fun i => q i * q i) - sumFinC (fun i => CReal.ofRat (a i) * CReal.ofRat (a i)) ≤ _
    rw [← sumFinC_sub]
    have h1 : sumFinC (fun i : Fin d => q i * q i - CReal.ofRat (a i) * CReal.ofRat (a i)) ≤
        sumFinC (fun _ : Fin d => CReal.ofRat ((RatQ.ofInt 2 * Bcoord + 1) * ε)) :=
      sumFinC_le_sumFinC (fun i => by rw [← CReal.ofRat_mul]; exact hcoord_sq i)
    rw [sumFinC_ofRat, sumFinQ_const, ← RatQ.mul_assoc] at h1
    exact h1
  -- Combine `normSqC q ≤ normSqQ a + d(2B+1)ε` and `normSqQ a ≤ W + (2M+M^2)Wε`
  have hnorm_q_a : normSqC q ≤
      CReal.ofRat (normSqQ a) + CReal.ofRat ((RatQ.ofNat d * (RatQ.ofInt 2 * Bcoord + 1)) * ε) := by
    have := creal_add_le_add hnorm_diff (CReal.le_refl (CReal.ofRat (normSqQ a)))
    rwa [CReal.sub_add_cancel, CReal.add_comm] at this
  have htot := CReal.le_trans hnorm_q_a
    (creal_add_le_add (CReal.ofRat_le_ofRat.mpr hnorm_a_eps) (CReal.le_refl _))
  rw [CReal.ofRat_add, CReal.add_assoc, ← CReal.ofRat_add, ← RatQ.add_mul] at htot
  exact htot

/-! ### Part 5: Exact Scaled-Inverse Cramer Uniqueness Certificate -/

/-- If integer matrices `A, B` satisfy `B * A = D * I` with `D ≠ 0`, then:
    1. `A` has trivial kernel over `RatQ`,
    2. `q_j := (∑_k B_{j,k} * rhs_k) / D` is the UNIQUE `RatQ` solution to `A q = rhs`, and
    3. `CReal.ofRat ∘ q` is the UNIQUE `CReal` solution to `A x = rhs`. -/
theorem scaled_inv_cramer_cert {d : Nat}
    (A B : Fin d → Fin d → Int) (D : Int) (hD : D ≠ 0) (rhs : Fin d → Int)
    (hBA : ∀ i j : Fin d, sumFin (fun k => B i k * A k j) = if i = j then D else 0) :
    let q : Fin d → RatQ := fun i =>
      RatQ.ofInt (sumFin (fun k => B i k * rhs k)) / RatQ.ofInt D
    (∀ h : Fin d → RatQ, (∀ k : Fin d, dotQI h (A k) = 0) → ∀ i : Fin d, h i = 0) ∧
    (∀ x : Fin d → RatQ, (∀ k : Fin d, dotQI x (A k) = RatQ.ofInt (rhs k)) → ∀ i : Fin d, x i = q i) ∧
    (∀ x : Fin d → CReal,
      (∀ k : Fin d, dotCI x (A k) = CReal.ofRat (RatQ.ofInt (rhs k))) →
      ∀ i : Fin d, x i = CReal.ofRat (q i)) := by
  intro q
  have hDq_ne : RatQ.ofInt D ≠ 0 := RatQ.ofInt_ne_zero hD
  have hring' : ∀ {α : Type} (rv : RingView α) (x : Fin d → α) (r : Fin d → α),
      (∀ k : Fin d, rv.dotR x (fun j => rv.ofInt (A k j)) = r k) →
      ∀ i : Fin d, rv.mul (rv.ofInt D) (x i) = rv.sumFinR (fun k => rv.mul (rv.ofInt (B i k)) (r k)) := by
    intro α rv x r hsat i
    symm
    calc rv.sumFinR (fun k => rv.mul (rv.ofInt (B i k)) (r k))
        = rv.sumFinR (fun k => rv.mul (rv.ofInt (B i k)) (rv.sumFinR (fun j => rv.mul (x j) (rv.ofInt (A k j))))) := by
            apply rv.sumFinR_congr; intro k; rw [← hsat k]; rfl
      _ = rv.sumFinR (fun k => rv.sumFinR (fun j => rv.mul (rv.ofInt (B i k)) (rv.mul (x j) (rv.ofInt (A k j))))) := by
            apply rv.sumFinR_congr; intro k; rw [← rv.sumFinR_mul_left]
      _ = rv.sumFinR (fun j => rv.sumFinR (fun k => rv.mul (rv.ofInt (B i k)) (rv.mul (x j) (rv.ofInt (A k j))))) :=
            rv.sumFinR_comm _
      _ = rv.sumFinR (fun j => rv.mul (rv.ofInt (sumFin (fun k => B i k * A k j))) (x j)) := by
            apply rv.sumFinR_congr; intro j
            rw [← rv.sumFinR_ofInt, ← rv.sumFinR_mul_right]
            apply rv.sumFinR_congr; intro k
            rw [rv.ofInt_mul, rv.mul_comm (x j), ← rv.mul_assoc]
      _ = rv.sumFinR (fun j => if i = j then rv.mul (rv.ofInt D) (x j) else rv.zero) := by
            apply rv.sumFinR_congr; intro j
            rw [hBA i j]
            by_cases hij : i = j
            · simp only [hij, ite_true]
            · simp only [hij, ite_false, rv.ofInt_zero, rv.zero_mul]
      _ = rv.mul (rv.ofInt D) (x i) := rv.sumFinR_ite_eq i _
  refine ⟨?_, ?_, ?_⟩
  · intro h hortho i
    have hmul : RatQ.ofInt D * h i = sumFinQ (fun k => RatQ.ofInt (B i k) * 0) :=
      hring' ratQRingView h (fun _ => 0) hortho i
    rw [sumFinQ_congr (g := fun _ => 0) (fun k => RatQ.mul_zero _), sumFinQ_zero] at hmul
    have hinv := congrArg (fun z => RatQ.inv (RatQ.ofInt D) * z) hmul
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hDq_ne, RatQ.one_mul, RatQ.mul_zero] at hinv
    exact hinv
  · intro x hsat i
    have hmul : RatQ.ofInt D * x i = sumFinQ (fun k => RatQ.ofInt (B i k) * RatQ.ofInt (rhs k)) :=
      hring' ratQRingView x (fun k => RatQ.ofInt (rhs k)) hsat i
    have hrhs : sumFinQ (fun k => RatQ.ofInt (B i k) * RatQ.ofInt (rhs k)) =
        RatQ.ofInt (sumFin (fun k => B i k * rhs k)) := by
      have := ratQRingView.sumFinR_ofInt (fun k => B i k * rhs k)
      change sumFinQ (fun k => RatQ.ofInt (B i k * rhs k)) = RatQ.ofInt (sumFin (fun k => B i k * rhs k)) at this
      rw [← this]
      exact sumFinQ_congr (fun k => (RatQ.ofInt_mul _ _).symm)
    rw [hrhs] at hmul
    have hinv := congrArg (fun z => RatQ.inv (RatQ.ofInt D) * z) hmul
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hDq_ne, RatQ.one_mul, RatQ.mul_comm] at hinv
    exact hinv
  · intro x hsat i
    have hmul : CReal.ofRat (RatQ.ofInt D) * x i =
        sumFinC (fun k => CReal.ofRat (RatQ.ofInt (B i k)) * CReal.ofRat (RatQ.ofInt (rhs k))) :=
      hring' crealRingView x (fun k => CReal.ofRat (RatQ.ofInt (rhs k))) hsat i
    have hrhs : sumFinC (fun k => CReal.ofRat (RatQ.ofInt (B i k)) * CReal.ofRat (RatQ.ofInt (rhs k))) =
        CReal.ofRat (RatQ.ofInt (sumFin (fun k => B i k * rhs k))) := by
      have := crealRingView.sumFinR_ofInt (fun k => B i k * rhs k)
      change sumFinC (fun k => CReal.ofRat (RatQ.ofInt (B i k * rhs k))) =
        CReal.ofRat (RatQ.ofInt (sumFin (fun k => B i k * rhs k))) at this
      rw [← this]
      exact sumFinC_congr (fun k => by rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul])
    rw [hrhs] at hmul
    have hinv := congrArg (fun z => CReal.ofRat (RatQ.inv (RatQ.ofInt D)) * z) hmul
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, RatQ.inv_mul_cancel hDq_ne] at hinv
    change (1 : CReal) * x i = _ at hinv
    rw [CReal.one_mul, ← CReal.ofRat_mul, RatQ.mul_comm] at hinv
    exact hinv

end LeechUnconditionalPiDefect
