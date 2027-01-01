import Init

/-!
# A signed elimination certificate over a linearly ordered field

The slaved and free dimensions are a and b. A point consists of z and u.
The field can be Rat. Complex data must first be pulled back to real
coordinates with the appropriate multiplicities.

`LocalCheck` states the signed decomposition and residual enclosure.
`Assembly` states how inputs and outputs are wired.
`Tree` also requires the negative-column maps and coverage by positive gains.
The principal conclusions are `signedBound`, `nonpositiveIndex`,
`shiftedIndex`, `deflate` and `coercive`. The final example instantiates the
hypotheses on a singular matrix. No numerical run is taken as a premise.

The definitions model the real, zero free-map specialization of the
signed-tree argument in the certificate. They are independent of the
original Lean files and of the challenge's analytic hypotheses.
-/

open Std Lean.Grind

namespace Stage13

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {R : Type} [Field R]

variable {n m k : Nat}

/-- Vectors are functions on a finite ordinal. -/
abbrev V (R : Type) (n : Nat) := Fin n → R

def zeroV (R : Type) [Field R] (n : Nat) : V R n := fun _ => 0

def mix (t : R) (x y : V R n) : V R n := fun i => t * x i + y i

def Linear (f : V R n → V R m) : Prop := ∀ t x y, f (mix t x y) = mix t (f x) (f y)

theorem Linear.zero {f : V R n → V R m} (hf : Linear f) : f (zeroV R n) = zeroV R m := by
  have eq : mix (1 : R) (zeroV R n) (zeroV R n) = zeroV R n := by
    funext i
    simp only [mix, zeroV, Semiring.mul_zero, Semiring.add_zero]
  have h := hf 1 (zeroV R n) (zeroV R n)
  rw [eq] at h
  funext i
  have hi := congrFun h i
  unfold mix at hi
  change f (zeroV R n) i = 0
  grind only

theorem Linear.inj {f : V R n → V R m} (hf : Linear f)
    (hk : ∀ v, f v = zeroV R m → v = zeroV R n) : Function.Injective f := by
  intro x y eq
  have hd : f (mix (-1) y x) = zeroV R m := by
    rw [hf, eq]
    funext i
    unfold mix zeroV
    grind only
  funext i
  have hi := congrFun (hk _ hd) i
  unfold mix zeroV at hi
  grind only

private def cons (a : R) (v : V R n) : V R (n+1) := Fin.cases a v

private theorem consLinear : Linear (cons (n := n) (0 : R)) := by
  intro c x y
  funext j
  cases j using Fin.cases <;> simp [cons, mix, Semiring.mul_zero, Semiring.add_zero]

private def swap (i j : Fin (m+1)) :=
  if j = 0 then i else if j = i then 0 else j

private theorem all_swap (i : Fin (m+1)) (P : Fin (m+1) → Prop)
    (h0 : P i) (hs : ∀ j : Fin m, P (swap i j.succ)) (j : Fin (m+1)) : P j := by
  have ha : ∀ t, P (swap i t) := by
    intro t
    cases t using Fin.cases
    · simpa [swap] using h0
    · exact hs _
  have eq : swap i (swap i j) = j := by
    unfold swap
    split <;> simp_all
  exact eq ▸ ha (swap i j)

/-- Eliminate the pivot at i and drop that output coordinate. -/
private def reduce (p : V R (m+1)) (i : Fin (m+1)) (x : V R (m+1)) : V R m :=
  fun j => x (swap i j.succ) - x i * (p i)⁻¹ * p (swap i j.succ)

private theorem reduceLinear (p : V R (m+1)) (i : Fin (m+1)) : Linear (reduce p i) := by
  intro c x y
  funext j
  unfold mix reduce
  grind only

private theorem liftSolution (p x y : V R (m+1)) (i : Fin (m+1)) (hi : p i ≠ 0)
    (eq : reduce p i x = reduce p i y) :
    ∃ t : R, mix t p x = y := by
  refine ⟨(y i - x i) * (p i)⁻¹, ?_⟩
  funext j
  unfold mix
  refine all_swap i (fun j => (y i - x i) * (p i)⁻¹ * p j + x j = y j) ?_ ?_ j
  · have := Field.inv_mul_cancel hi
    grind only
  · intro k
    have h := congrFun eq k
    unfold reduce at h
    grind only

/-- A finite-dimensional injection has enough output coordinates. Equality
of dimensions gives surjectivity. The induction uses one scalar pivot at a time. -/
theorem rank (f : V R n → V R m) (hf : Linear f) (hinj : Function.Injective f) :
    n ≤ m ∧ (m ≤ n → Function.Surjective f) := by
  induction n generalizing m with
  | zero =>
    refine ⟨Nat.zero_le _, fun h y => ⟨zeroV R 0, ?_⟩⟩
    funext i
    have := i.isLt
    omega
  | succ n ih =>
    let e := cons (1 : R) (zeroV R n)
    have he : e ≠ zeroV R (n+1) := by
      intro h
      have h0 := congrFun h 0
      simp only [e, cons, Fin.cases_zero, zeroV] at h0
      grind only
    have hex : ∃ i, f e i ≠ 0 := by
      apply Classical.byContradiction
      intro h
      apply he
      apply hinj
      rw [hf.zero]
      funext i
      change f e i = 0
      exact Classical.byContradiction (fun hi => h ⟨i, hi⟩)
    cases m with
    | zero =>
      obtain ⟨i, _⟩ := hex
      exact Fin.elim0 i
    | succ m =>
      obtain ⟨i, hp⟩ := hex
      let g : V R n → V R m := fun v => reduce (f e) i (f (cons 0 v))
      have hg : Linear g := by
        intro t x y
        unfold g
        rw [consLinear t x y, hf, reduceLinear (f e) i t]
      have hginj : Function.Injective g := by
        intro x y eq
        obtain ⟨t, ht⟩ := liftSolution (f e) (f (cons 0 x)) (f (cons 0 y)) i hp eq
        rw [← hf] at ht
        funext j
        have hj := congrFun (hinj ht) j.succ
        simp only [mix, e, cons, Fin.cases_succ, zeroV] at hj
        grind only
      obtain ⟨hle, hsur⟩ := ih g hg hginj
      refine ⟨Nat.succ_le_succ hle, ?_⟩
      intro h y
      obtain ⟨x, hx⟩ := hsur (Nat.le_of_succ_le_succ h) (reduce (f e) i y)
      obtain ⟨t, ht⟩ := liftSolution (f e) (f (cons 0 x)) y i hp hx
      exact ⟨mix t e (cons 0 x), (hf t e (cons 0 x)).trans ht⟩

/-- Finite sums used in the certificate. -/
def total : {d : Nat} → V R d → R
  | 0, _ => 0
  | d+1, f => f 0 + total (d := d) (fun i => f i.succ)

theorem total_add (f g : V R n) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => simp [total, Semiring.add_zero]
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind only

theorem total_mul (a : R) (f : V R n) : total (fun i => a * f i) = a * total f := by
  induction n with
  | zero => simp [total, Semiring.mul_zero]
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.succ)]
    grind only

theorem total_swap (f : Fin n → Fin m → R) :
    total (fun i => total (fun j => f i j)) = total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero =>
    change 0 = total (fun _ : Fin m => (0:R))
    clear f
    induction m with
    | zero => rfl
    | succ m ih => simp [total, ← ih, Semiring.add_zero]
  | succ n ih =>
    simp only [total]
    rw [ih (fun i j => f i.succ j), total_add]

def sq (v : V R n) := total (fun i => (v i)^2)

theorem sq_zero : sq (zeroV R n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0:R)^2 + sq (zeroV R n) = 0
    grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R]

theorem total_le (f g : V R n) (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    exact OrderedAdd.add_le_add (h 0) (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

variable [LawfulOrderLT R]

theorem sq_nonneg (v : V R n) : 0 ≤ sq v := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    have h := ih (fun i => v i.succ)
    have h0 := OrderedRing.sq_nonneg (a := v 0)
    change 0 ≤ v 0 ^ 2 + sq (n := n) (fun i => v i.succ)
    grind only

theorem sq_pos (v : V R n) (hv : v ≠ zeroV R n) : 0 < sq v := by
  induction n with
  | zero => exact False.elim (hv (funext (fun i => Fin.elim0 i)))
  | succ n ih =>
    let t : V R n := fun i => v i.succ
    change 0 < v 0 ^ 2 + sq t
    by_cases h : v 0 = 0
    · have ht : t ≠ zeroV R n := by
        intro e
        apply hv
        funext i
        cases i using Fin.cases
        · exact h
        · exact congrFun e _
      have := ih t ht
      grind only
    · have := OrderedRing.sq_pos h
      have := sq_nonneg t
      grind only

def quad (E : Fin n → Fin n → R) (v : V R n) :=
  total (fun i => total (fun j => E i j * v i * v j))

def charge (r : V R n) (v : V R n) := total (fun i => (v i)^2 * r i)

private theorem charge_pair (x y e r : R) (hl : -r ≤ e) (hu : e ≤ r) :
    (-2) * (e*x*y) ≤ x^2 * r + y^2 * r := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ r+e by grind only) (OrderedRing.sq_nonneg (a := x+y))
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ r-e by grind only) (OrderedRing.sq_nonneg (a := x-y))
  have eq : 2*(x^2*r + y^2*r + 2*(e*x*y)) =
      (r+e)*(x+y)^2+(r-e)*(x-y)^2 := by grind only
  grind only

/-- Lower bound on a real quadratic residual. The coordinates can already
include a diagonal rescaling. U can cover several sources of error at once. -/
theorem rowCharge (E U : Fin n → Fin n → R) (r v : V R n)
    (hs : ∀ i j, U i j = U j i)
    (hb : ∀ i j, -U i j ≤ E i j ∧ E i j ≤ U i j)
    (hr : ∀ i, total (U i) ≤ r i) : -charge r v ≤ quad E v := by
  let C := fun i j => (v i)^2 * U i j
  have hC : total (fun i => total (C i)) ≤ charge r v := by
    apply total_le
    intro i
    unfold C
    rw [total_mul]
    exact OrderedRing.mul_le_mul_of_nonneg_left (hr i) OrderedRing.sq_nonneg
  have hp : (-2)*quad E v ≤ total (fun i => total (fun j => C i j + C j i)) := by
    unfold quad
    rw [← total_mul]
    apply total_le
    intro i
    rw [← total_mul]
    apply total_le
    intro j
    unfold C
    rw [hs j i]
    exact charge_pair _ _ _ _ (hb i j).1 (hb i j).2
  simp only [total_add] at hp
  rw [← total_swap C] at hp
  grind only

/-- Scalar step inside a signed LDL factorization. Here r is the
retained quadratic form and h is the cross term as a function of the
retained variables. This identity allows either sign of pivot. -/
theorem schurIdentity (p t h r : R) (hp : p ≠ 0) :
    p * t^2 + 2*t*h + r = p * (t + p⁻¹*h)^2 + (r - p⁻¹*h^2) := by
  have := Field.mul_inv_cancel hp
  grind only

theorem positiveSchur (p t h r : R) (hp : 0 < p) :
    r - p⁻¹*h^2 ≤ p*t^2 + 2*t*h + r := by
  rw [schurIdentity p t h r (Preorder.ne_of_gt hp)]
  have := OrderedRing.mul_nonneg (Preorder.le_of_lt hp)
    (OrderedRing.sq_nonneg (a := t + p⁻¹*h))
  grind only

theorem negativeSchur (p t h r : R) (hp : p < 0) :
    p*t^2 + 2*t*h + r ≤ r - p⁻¹*h^2 := by
  rw [schurIdentity p t h r (Preorder.ne_of_lt hp)]
  have := OrderedRing.mul_nonneg (show 0 ≤ -p by grind only)
    (OrderedRing.sq_nonneg (a := t + p⁻¹*h))
  grind only

/-- One front, evaluated on the original variables. The output includes
the separator charge that will be passed on to the parent. -/
structure Front (R X : Type) where
  d : Nat
  p : Nat
  l : Nat
  input : X → R
  output : X → R
  coord : X → V R d
  pos : X → V R p
  neg : X → V R l
  shift : V R d
  radius : V R d
  error : Fin d → Fin d → R
  majorant : Fin d → Fin d → R

variable {X : Type}

def Front.drop (F : Front R X) (x : X) := F.input x - F.output x
def Front.loss (F : Front R X) (x : X) := sq (F.neg x)
def Front.gain (F : Front R X) (x : X) :=
  charge F.shift (F.coord x) - charge F.radius (F.coord x)

/-- Local proof obligations for the signed factorization, including its
entrywise error enclosure. On a separator the shift can equal the radius. -/
structure LocalCheck (F : Front R X) : Prop where
  symmetric : ∀ i j, F.majorant i j = F.majorant j i
  encloses : ∀ i j, -F.majorant i j ≤ F.error i j ∧ F.error i j ≤ F.majorant i j
  rows : ∀ i, total (F.majorant i) ≤ F.radius i
  decomposition : ∀ x, F.drop x = charge F.shift (F.coord x)
      + sq (F.pos x) - F.loss x + quad F.error (F.coord x)

theorem signedSchur (F : Front R X) (h : LocalCheck F) (x : X) :
    F.gain x ≤ F.drop x + F.loss x := by
  have he := rowCharge F.error F.majorant F.radius (F.coord x) h.symmetric h.encloses h.rows
  have hp := sq_nonneg (F.pos x)
  unfold Front.gain
  rw [h.decomposition x]
  grind only

/-- Every internal output is consumed exactly once in aggregate. Edge
(i,j) is the contribution of node i to node j, extended by zero on
nonedges. Unused root output is allowed only with a nonnegative total. -/
structure Assembly (F : Fin n → Front R X) (q : X → R) where
  leaf : Fin n → X → R
  edge : Fin n → Fin n → X → R
  terminal : Fin n → X → R
  incoming : ∀ i x, (F i).input x = leaf i x + total (fun j => edge j i x)
  outgoing : ∀ i x, (F i).output x = terminal i x + total (fun j => edge i j x)
  root : ∀ x, 0 ≤ total (fun i => terminal i x)
  lower : ∀ x, total (fun i => leaf i x) ≤ q x

theorem telescope {F : Fin n → Front R X} {q : X → R} (H : Assembly F q) (x : X) :
    total (fun i => (F i).drop x) ≤ q x := by
  have heq : total (fun i => (F i).drop x) + total (fun i => (F i).output x)
      = total (fun i => (F i).input x) := by
    rw [← total_add]
    apply congrArg total
    funext i
    unfold Front.drop
    grind only
  simp only [H.incoming, H.outgoing, total_add] at heq
  rw [total_swap (fun i j => H.edge i j x)] at heq
  have h := H.lower x
  have hr := H.root x
  grind only

variable {a b c : Nat}
abbrev PairV (R : Type) (a b : Nat) := V R a × V R b

/-- A tree after pulling all coordinates back to one space. Its internal
edges cancel in the balance inequality. A and B give the slaved and free
parts of the concatenation of the negative columns, written as rows. -/
structure Tree (q : PairV R a b → R) (δ : R) (c : Nat) where
  nodes : Nat
  front : Fin nodes → Front R (PairV R a b)
  A : V R a → V R c
  B : V R b → V R c
  linA : Linear A
  linB : Linear B
  checked : ∀ i, LocalCheck (front i)
  assembly : Assembly front q
  losses : ∀ z u, total (fun i => (front i).loss (z,u)) = sq (mix 1 (A z) (B u))
  coverage : ∀ z u, δ * (sq z + sq u) ≤ total (fun i => (front i).gain (z,u))
  positive : 0 < δ

variable {q : PairV R a b → R} {δ : R}

theorem signedBound (T : Tree q δ c) (z : V R a) (u : V R b) :
    δ * (sq z + sq u) ≤ q (z,u) + sq (mix 1 (T.A z) (T.B u)) := by
  have h := total_le _ _ (fun i => signedSchur (T.front i) (T.checked i) (z,u))
  rw [total_add, T.losses] at h
  exact Std.le_trans (T.coverage z u)
    (Std.le_trans h (OrderedAdd.add_le_add (telescope T.assembly (z,u)) (Std.le_refl _)))

theorem strictKernel (T : Tree q δ c) (z : V R a) (u : V R b)
    (hl : mix 1 (T.A z) (T.B u) = zeroV R c) (hq : q (z,u) ≤ 0) :
    z = zeroV R a ∧ u = zeroV R b := by
  have h := signedBound T z u
  rw [hl, sq_zero] at h
  have hz := sq_nonneg z
  have hu := sq_nonneg u
  have hsum : ¬ 0 < sq z + sq u := by
    intro hs
    have := OrderedRing.mul_pos T.positive hs
    grind only
  constructor
  · apply Classical.byContradiction
    intro hn
    have := sq_pos z hn
    grind only
  · apply Classical.byContradiction
    intro hn
    have := sq_pos u hn
    grind only

/-- A d-dimensional linear parametrization without redundancy, on which
the predicate P holds at every nonzero parameter. -/
def Frame (q : PairV R a b → R) (P : R → Prop) (d : Nat) : Prop :=
  ∃ (z : V R d → V R a) (u : V R d → V R b),
    Linear z ∧ Linear u ∧
    (∀ v, z v = zeroV R a → u v = zeroV R b → v = zeroV R d) ∧
    ∀ v, v ≠ zeroV R d → P (q (z v,u v))

def HasIndex (q : PairV R a b → R) (P : R → Prop) (d : Nat) : Prop :=
  Frame q P d ∧ ∀ k, Frame q P k → k ≤ d

omit [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
private theorem kernelRank (T : Tree q δ c) {g : PairV R a b → R} {P : R → Prop}
    (hk : ∀ z u, mix 1 (T.A z) (T.B u) = zeroV R c → P (g (z,u)) →
      z = zeroV R a ∧ u = zeroV R b)
    (H : Frame g P k) : k ≤ c := by
  obtain ⟨z, u, hz, hu, ker, hn⟩ := H
  let f : V R k → V R c := fun v => mix 1 (T.A (z v)) (T.B (u v))
  have lin : Linear f := by
    intro t x y
    unfold f
    rw [hz, hu, T.linA, T.linB]
    funext j
    unfold mix
    grind only
  have inj : Function.Injective f := by
    apply lin.inj
    intro v hv
    apply Classical.byContradiction
    intro h
    obtain ⟨hz0, hu0⟩ := hk (z v) (u v) hv (hn v h)
    exact h (ker v hz0 hu0)
  exact (rank f lin inj).1

/-- Even a nonpositive subspace (including null vectors) has dimension
at most the number of signed losses. -/
theorem indexBound (T : Tree q δ c) {P : R → Prop} (hp : ∀ r, P r → r ≤ 0)
    (H : Frame q P k) : k ≤ c := by
  exact kernelRank T (fun z u hl h => strictKernel T z u hl (hp _ h)) H

omit [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
private theorem freeFrame {P : R → Prop} (h : ∀ u, u ≠ zeroV R b → P (q (zeroV R a,u))) :
    Frame q P b := by
  refine ⟨fun _ => zeroV R a, fun u => u, ?_, fun _ _ _ => rfl, fun _ _ h0 => h0, h⟩
  intro t x y
  funext j
  simp [mix, zeroV, Semiring.mul_zero, Semiring.add_zero]

/-- Nonpositive free slice, allowing null vectors. The column count is
forced to saturate, even if the negative index itself is smaller. -/
theorem nonpositiveIndex (T : Tree q δ c) (count : c ≤ b)
    (base : ∀ u, q (zeroV R a,u) ≤ 0) :
    c = b ∧ HasIndex q (fun r => r ≤ 0) b := by
  have h : Frame q (fun r => r ≤ 0) b := freeFrame (fun u _ => base u)
  have hbc := indexBound T (fun _ h0 => h0) h
  exact ⟨Nat.le_antisymm count hbc, h,
         fun _ H => Nat.le_trans (indexBound T (fun _ h0 => h0) H) count⟩

/-- Strict negativity on a b-dimensional slice is a separate premise for
claiming exactly b negative directions of q. -/
theorem negativeIndex (T : Tree q δ c) (count : c ≤ b)
    (neg : ∀ u, u ≠ zeroV R b → q (zeroV R a,u) < 0) :
    HasIndex q (fun r => r < 0) b :=
  ⟨freeFrame neg,
   fun _ H => Nat.le_trans (indexBound T (fun _ h => Preorder.le_of_lt h) H) count⟩

def shifted (q : PairV R a b → R) (s : R) (x : PairV R a b) :=
  q x - s * (sq x.1 + sq x.2)

/-- A strictly smaller positive shift than the certified gain gives
exactly b negative directions, including when the free slice had zeros. -/
theorem shiftedIndex (T : Tree q δ c) (count : c ≤ b)
    (base : ∀ u, q (zeroV R a,u) ≤ 0) (s : R) (hs : 0 < s) (hδ : s < δ) :
    HasIndex (shifted q s) (fun r => r < 0) b := by
  constructor
  · apply freeFrame
    intro u hu
    change q (zeroV R a,u) - s * (sq (zeroV R a) + sq u) < 0
    rw [sq_zero, AddCommMonoid.zero_add]
    have := OrderedRing.mul_pos hs (sq_pos u hu)
    have := base u
    grind only
  · intro k H
    refine Nat.le_trans (kernelRank T ?_ H) count
    intro z u hl hneg
    have h := signedBound T z u
    rw [hl, sq_zero, Semiring.add_zero] at h
    have hsum : 0 ≤ sq z + sq u := by
      have := sq_nonneg z
      have := sq_nonneg u
      grind only
    have hle := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt hδ) hsum
    change q (z,u) - s * (sq z + sq u) < 0 at hneg
    grind only

/-- The free-to-loss map is injective by the strict pivot gain. A rank
argument makes it onto. This produces an annihilator for every z. -/
theorem deflate (T : Tree q δ c) (count : c ≤ b)
    (base : ∀ u, q (zeroV R a,u) ≤ 0) (z : V R a) :
    ∃ u, mix 1 (T.A z) (T.B u) = zeroV R c ∧ δ * (sq z + sq u) ≤ q (z,u) := by
  have inj : Function.Injective T.B := by
    apply T.linB.inj
    intro v hv
    have eq : mix 1 (T.A (zeroV R a)) (T.B v) = zeroV R c := by
      rw [T.linA.zero, hv]
      funext j
      simp [mix, zeroV, Semiring.mul_zero, Semiring.add_zero]
    exact (strictKernel T _ _ eq (base v)).2
  obtain ⟨u, hu⟩ := (rank T.B T.linB inj).2 count (fun i => -T.A z i)
  have eq : mix 1 (T.A z) (T.B u) = zeroV R c := by
    rw [hu]
    funext i
    unfold mix zeroV
    grind only
  have h := signedBound T z u
  rw [eq, sq_zero, Semiring.add_zero] at h
  exact ⟨u, eq, h⟩

/-- Terminal estimate. The state dominates the assembled lower form for
every free correction. A single base state supplies the nonpositive slice.
In an application Q can already have the prescribed coercivity subtracted. -/
theorem coercive (T : Tree q δ c) (count : c ≤ b)
    (Q : X → R) (z : X → V R a) (x0 : X)
    (h0 : z x0 = zeroV R a) (hQ : Q x0 ≤ 0)
    (state : ∀ x u, q (z x,u) ≤ Q x) :
    ∀ x, δ * sq (z x) ≤ Q x ∧ 0 ≤ Q x := by
  have base : ∀ u, q (zeroV R a,u) ≤ 0 := by
    intro u
    rw [← h0]
    exact Std.le_trans (state x0 u) hQ
  intro x
  obtain ⟨u, _, h⟩ := deflate T count base (z x)
  have hδ := Preorder.le_of_lt T.positive
  have hgain := OrderedRing.mul_le_mul_of_nonneg_left
    (show sq (z x) ≤ sq (z x) + sq u by have := sq_nonneg u; grind only) hδ
  have hfinal := Std.le_trans hgain (Std.le_trans h (state x u))
  exact ⟨hfinal, Std.le_trans (OrderedRing.mul_nonneg hδ (sq_nonneg _)) hfinal⟩

/-!
### A null free direction

A fully instantiated one-node certificate over the rationals for the
diagonal form (1,0). The one subtracted square cancels the free gain.
-/

namespace NullExample

abbrev Point := PairV Rat 1 1
def form (x : Point) : Rat := (x.1 0)^2

def front : Front Rat Point where
  d := 2
  p := 0
  l := 1
  input := form
  output := fun _ => 0
  coord := fun x => cons (x.1 0) x.2
  pos := fun _ => zeroV Rat 0
  neg := fun x => x.2
  shift := fun _ => 1
  radius := fun _ => 0
  error := fun _ _ => 0
  majorant := fun _ _ => 0

def cert : Tree form 1 1 where
  nodes := 1
  front := fun _ => front
  A := fun _ => zeroV Rat 1
  B := fun u => u
  linA := by
    intro t x y
    funext i
    simp only [mix, zeroV]
    grind only
  linB := fun _ _ _ => rfl
  checked := by
    intro i
    constructor
    · intro i j; rfl
    · intro i j
      change -(0:Rat) ≤ 0 ∧ (0:Rat) ≤ 0
      decide +kernel
    · intro i
      simp only [front, total]
      grind only
    · intro x
      simp only [Front.drop, Front.loss, front, form, charge, quad, sq, total, cons,
        Fin.cases_zero, Fin.cases_succ]
      grind only
  assembly := {
    leaf := fun _ => form
    edge := fun _ _ _ => 0
    terminal := fun _ _ => 0
    incoming := by intro i x; simp only [front, total, Semiring.add_zero]
    outgoing := by intro i x; simp only [front, total, Semiring.add_zero]
    root := by intro x; simp only [total, Semiring.add_zero]; exact Std.le_refl _
    lower := by intro x; simp only [total, Semiring.add_zero]; exact Std.le_refl _
  }
  losses := by
    intro z u
    simp only [Front.loss, sq, total, front, mix, zeroV]
    grind only
  coverage := by
    intro z u
    simp only [Front.gain, front, charge, sq, total, cons, Fin.cases_zero, Fin.cases_succ]
    grind only
  positive := by decide

theorem null_free :
    HasIndex form (fun r => r ≤ 0) 1 ∧
    HasIndex (shifted form (1/2)) (fun r => r < 0) 1 ∧
    ¬ Frame form (fun r => r < 0) 1 := by
  have base : ∀ u, form (zeroV Rat 1,u) ≤ 0 := by
    intro u
    simp only [form, zeroV]
    grind only
  refine ⟨(nonpositiveIndex cert (by decide) base).2,
          shiftedIndex cert (by decide) base (1/2) (by decide +kernel) (by decide +kernel), ?_⟩
  rintro ⟨z, u, _, _, _, hn⟩
  have ne : (fun _ : Fin 1 => (1:Rat)) ≠ zeroV Rat 1 := by
    intro h
    have := congrFun h 0
    exact (by decide : (1:Rat) ≠ 0) this
  have h := hn _ ne
  unfold form at h
  have := OrderedRing.sq_nonneg (a := z (fun _ => 1) 0)
  grind only

end NullExample

end Stage13
