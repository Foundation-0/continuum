/-
Schur complements, Kirchhoff determinants, Foster and Rayleigh.
Pure `Init`: no imports, no axioms. Every headline theorem is audited in section 10.
-/
set_option autoImplicit false

namespace KSF

/-! ## 0. Commutative rings, from scratch (core `Int` ring lemmas use `propext`) -/

/-- Commutative ring. Every general theorem below holds over any such `R` (`Z`, `Q`, ...). -/
class CR (R : Type) extends Add R, Mul R, Neg R, Zero R, One R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_one : ∀ a : R, a * 1 = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c

/-- Ordered commutative ring, presented by its nonnegative cone. -/
class OCR (R : Type) extends CR R where
  nn : R → Prop
  nn_add : ∀ a b : R, nn a → nn b → nn (a + b)
  nn_mul : ∀ a b : R, nn a → nn b → nn (a * b)
  nn_sq : ∀ a : R, nn (a * a)

section Ring
variable {R : Type} [CR R]
theorem addA (a b c : R) : a + b + c = a + (b + c) := CR.add_assoc a b c
theorem addC (a b : R) : a + b = b + a := CR.add_comm a b
theorem addL (a b c : R) : a + (b + c) = b + (a + c) := by rw [← addA, addC a b, addA]
theorem add0 (a : R) : a + 0 = a := CR.add_zero a
theorem zadd (a : R) : 0 + a = a := by rw [addC, add0]
theorem addN (a : R) : a + -a = 0 := CR.add_neg a
theorem nadd (a : R) : -a + a = 0 := by rw [addC, addN]
theorem mulA (a b c : R) : a * b * c = a * (b * c) := CR.mul_assoc a b c
theorem mulC (a b : R) : a * b = b * a := CR.mul_comm a b
theorem mulL (a b c : R) : a * (b * c) = b * (a * c) := by rw [← mulA, mulC a b, mulA]
theorem mul1 (a : R) : a * 1 = a := CR.mul_one a
theorem omul (a : R) : 1 * a = a := by rw [mulC, mul1]
theorem mulD (a b c : R) : a * (b + c) = a * b + a * c := CR.mul_add a b c
theorem Dmul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mulC, mulD, mulC c a, mulC c b]
theorem addCancel {a b c : R} (h : a + c = b + c) : a = b := by
  have h2 : a + c + -c = b + c + -c := by rw [h]
  rw [addA, addA, addN, add0, add0] at h2; exact h2
theorem mul0 (a : R) : a * 0 = 0 := by
  apply addCancel (c := a * 0); rw [← mulD, add0, zadd]
theorem zmul (a : R) : 0 * a = 0 := by rw [mulC, mul0]
theorem negU {a b : R} (h : a + b = 0) : a = -b := by
  apply addCancel (c := b); rw [h, nadd]
theorem eqOfSub {a b : R} (h : a + -b = 0) : a = b := by
  apply addCancel (c := -b); rw [h, addN]
theorem negN (a : R) : - -a = a := (negU (addN a)).symm
theorem negMul (a b : R) : -a * b = -(a * b) := by
  apply negU; rw [← Dmul, nadd, zmul]
theorem mulN (a b : R) : a * -b = -(a * b) := by rw [mulC, negMul, mulC]
theorem negA (a b : R) : -(a + b) = -a + -b := by
  symm; apply negU
  rw [addA, addL (-b), nadd, add0, nadd]
theorem neg0 : -(0 : R) = 0 := by have h := addN (0 : R); rw [zadd] at h; exact h
theorem addNL (a b : R) : a + (-a + b) = b := by rw [← addA, addN, zadd]
theorem naddL (a b : R) : -a + (a + b) = b := by rw [← addA, nadd, zadd]
end Ring

/-- Expand and AC-normalize (no cancellation) using only our axiom-free lemmas. -/
macro "cr" : tactic => `(tactic| (
  (conv => lhs; (try simp only [mulD, Dmul, negMul, mulN, negN, negA, neg0, mul0, zmul,
  mul1, omul, add0, zadd, mulA, mulC, mulL, addA, addC, addL, addN, nadd, addNL, naddL]))
  try (conv => rhs; (try simp only [mulD, Dmul, negMul, mulN, negN, negA, neg0, mul0, zmul,
  mul1, omul, add0, zadd, mulA, mulC, mulL, addA, addC, addL, addN, nadd, addNL, naddL]))
  try rfl))

theorem ifp {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction
theorem ifn {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

section Sums
variable {R : Type} [CR R]
def sum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n+1, f => sum n f + f n

theorem sum_congr : ∀ {n : Nat} {f g : Nat → R}, (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _, _, _ => rfl
  | n+1, f, g, h => by
    show sum n f + f n = sum n g + g n
    rw [sum_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
theorem sum_zero : ∀ {n : Nat} {f : Nat → R}, (∀ i, i < n → f i = 0) → sum n f = 0
  | 0, _, _ => rfl
  | n+1, f, h => by
    show sum n f + f n = 0
    rw [sum_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), add0]
theorem sum_add : ∀ (n : Nat) (f g : Nat → R), sum n (fun i => f i + g i) = sum n f + sum n g
  | 0, _, _ => (add0 0).symm
  | n+1, f, g => by
    show sum n (fun i => f i + g i) + (f n + g n) = sum n f + f n + (sum n g + g n)
    rw [sum_add n f g, addA, addA, addL (sum n g)]
theorem sum_mul (a : R) : ∀ (n : Nat) (f : Nat → R), a * sum n f = sum n (fun i => a * f i)
  | 0, _ => mul0 a
  | n+1, f => by
    show a * (sum n f + f n) = sum n (fun i => a * f i) + a * f n
    rw [mulD, sum_mul a n f]
theorem sum_mulr (a : R) (n : Nat) (f : Nat → R) : sum n f * a = sum n (fun i => f i * a) := by
  rw [mulC, sum_mul]; exact sum_congr (fun i _ => mulC _ _)
theorem sum_neg (n : Nat) (f : Nat → R) : -sum n f = sum n (fun i => -f i) := by
  symm; apply negU; rw [← sum_add]; exact sum_zero (fun i _ => nadd _)
theorem sum_swap : ∀ (n m : Nat) (f : Nat → Nat → R),
    sum n (fun i => sum m (fun j => f i j)) = sum m (fun j => sum n (fun i => f i j))
  | 0, m, f => (sum_zero (fun _ _ => rfl)).symm
  | n+1, m, f => by
    show sum n (fun i => sum m (fun j => f i j)) + sum m (fun j => f n j)
      = sum m (fun j => sum n (fun i => f i j) + f n j)
    rw [sum_swap n m f, sum_add]
theorem sum_first : ∀ (n : Nat) (f : Nat → R), sum (n+1) f = f 0 + sum n (fun i => f (i+1))
  | 0, f => by show 0 + f 0 = f 0 + 0; rw [addC]
  | n+1, f => by
    show sum (n+1) f + f (n+1) = f 0 + (sum n (fun i => f (i+1)) + f (n+1))
    rw [sum_first n f, addA]
theorem sum_split (a : Nat) : ∀ (b : Nat) (f : Nat → R),
    sum (a+b) f = sum a f + sum b (fun i => f (a+i))
  | 0, f => (add0 _).symm
  | b+1, f => by
    show sum (a+b) f + f (a+b) = sum a f + (sum b (fun i => f (a+i)) + f (a+b))
    rw [sum_split a b f, addA]
theorem sum_delta (a : R) : ∀ (n r : Nat), r < n → sum n (fun c => if r = c then a else 0) = a
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, r, h => by
    show sum n (fun c => if r = c then a else 0) + (if r = n then a else 0) = a
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e =>
      rw [ifp e, sum_zero, zadd]
      intro i hi; exact ifn (fun h2 => Nat.lt_irrefl n (by rw [← h2, e] at hi; exact hi))
    | inr l =>
      rw [ifn (fun e => Nat.lt_irrefl n (by rw [e] at l; exact l)), add0]
      exact sum_delta a n r l
/-- `Σ_c δ_{rc} f c = f r`. -/
theorem sum_pick (f : Nat → R) (n r : Nat) (h : r < n) :
    sum n (fun c => (if r = c then 1 else 0) * f c) = f r := by
  rw [← sum_delta (f r) n r h]; apply sum_congr; intro c _
  by_cases e : r = c
  · rw [ifp e, ifp e, omul, e]
  · rw [ifn e, ifn e, zmul]
/-- Sum of pairs `(i,j)`, `i<n+1, j<n`, vanishing under the involution `(i,j) ~ (j+1,i)`. -/
theorem sum_dbl : ∀ (n : Nat) (f : Nat → Nat → R),
    (∀ i j, i ≤ j → j < n → f i j + f (j+1) i = 0) →
    sum (n+1) (fun i => sum n (fun j => f i j)) = 0
  | 0, _, _ => zadd 0
  | n+1, f, h => by
    show sum (n+1) (fun i => sum n (fun j => f i j) + f i n) + sum (n+1) (fun j => f (n+1) j) = 0
    rw [sum_add, sum_dbl n f (fun i j a b => h i j a (Nat.lt_succ_of_lt b)), zadd, ← sum_add]
    exact sum_zero (fun i hi => h i n (Nat.le_of_lt_succ hi) (Nat.lt_succ_self n))
end Sums

theorem snz (n : Nat) : n+1 ≠ 0 := fun h => Nat.noConfusion h

/-! ## 1. Determinants of arbitrary size -/
def skip : Nat → Nat → Nat
  | 0, r => r+1
  | _+1, 0 => 0
  | i+1, r+1 => skip i r + 1
theorem skip_lt : ∀ {n : Nat} (i r : Nat), i < n+1 → r < n → skip i r < n+1
  | _, 0, _, _, h => Nat.succ_lt_succ h
  | _, _+1, 0, _, _ => Nat.succ_pos _
  | 0, _+1, _+1, _, h => absurd h (Nat.not_lt_zero _)
  | _+1, i+1, r+1, h, h2 =>
    Nat.succ_lt_succ (skip_lt i r (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h2))
theorem skip_ge : ∀ {i r : Nat}, i ≤ r → skip i r = r+1
  | 0, _, _ => rfl
  | _+1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _+1, _+1, h => congrArg (· + 1) (skip_ge (Nat.le_of_succ_le_succ h))
theorem skip_lo : ∀ {i r : Nat}, r < i → skip i r = r
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _+1, 0, _ => rfl
  | _+1, _+1, h => congrArg (· + 1) (skip_lo (Nat.lt_of_succ_lt_succ h))
theorem skip_le : ∀ (i r : Nat), skip i r ≤ r+1
  | 0, _ => Nat.le_refl _
  | _+1, 0 => Nat.zero_le _
  | i+1, r+1 => Nat.succ_le_succ (skip_le i r)
theorem skip_skip : ∀ (i j r : Nat), i ≤ j → skip i (skip j r) = skip (j+1) (skip i r)
  | 0, _, _, _ => rfl
  | _+1, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _+1, _+1, 0, _ => rfl
  | i+1, j+1, r+1, h => congrArg (· + 1) (skip_skip i j r (Nat.le_of_succ_le_succ h))

section Det
variable {R : Type} [CR R]
def sg : Nat → R
  | 0 => 1
  | n+1 => -(sg n)
/-- Laplace expansion along the first column. -/
def det : Nat → (Nat → Nat → R) → R
  | 0, _ => 1
  | n+1, M => sum (n+1) (fun i => sg i * M i 0 * det n (fun r c => M (skip i r) (c+1)))

theorem det_succ (n : Nat) (M : Nat → Nat → R) : det (n+1) M =
    sum (n+1) (fun i => sg i * M i 0 * det n (fun r c => M (skip i r) (c+1))) := rfl
theorem det_congr : ∀ {n : Nat} {M N : Nat → Nat → R},
    (∀ r c, r < n → c < n → M r c = N r c) → det n M = det n N
  | 0, _, _, _ => rfl
  | n+1, M, N, h => by
    rw [det_succ, det_succ]; apply sum_congr; intro i hi
    rw [h i 0 hi (Nat.succ_pos n), det_congr (fun r c hr hc =>
      h (skip i r) (c+1) (skip_lt i r hi hr) (Nat.succ_lt_succ hc))]

/-- Linearity in column `q`. -/
theorem det_lin : ∀ (n q : Nat) (t : R) (M A B : Nat → Nat → R), q < n →
    (∀ r, r < n → M r q = A r q + t * B r q) →
    (∀ r c, r < n → c < n → c ≠ q → M r c = A r c ∧ M r c = B r c) →
    det n M = det n A + t * det n B
  | 0, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n+1, 0, t, M, A, B, _, h1, h2 => by
    rw [det_succ, det_succ, det_succ, sum_mul, ← sum_add]; apply sum_congr; intro i hi
    rw [h1 i hi, det_congr (N := fun r c => A (skip i r) (c+1)) (fun r c hr hc =>
      (h2 _ _ (skip_lt i r hi hr) (Nat.succ_lt_succ hc) (snz c)).1),
      ← det_congr (M := fun r c => A (skip i r) (c+1)) (N := fun r c => B (skip i r) (c+1))
        (fun r c hr hc => by
          have h3 := h2 _ _ (skip_lt i r hi hr) (Nat.succ_lt_succ hc) (snz c)
          exact h3.1.symm.trans h3.2)]
    generalize (det n _ : R) = d
    cr
  | n+1, q+1, t, M, A, B, hq, h1, h2 => by
    rw [det_succ, det_succ, det_succ, sum_mul, ← sum_add]; apply sum_congr; intro i hi
    have h3 := h2 i 0 hi (Nat.succ_pos n) (fun e => snz q e.symm)
    rw [← h3.1, ← h3.2, det_lin n q t (fun r c => M (skip i r) (c+1)) (fun r c => A (skip i r) (c+1))
      (fun r c => B (skip i r) (c+1)) (Nat.lt_of_succ_lt_succ hq)
      (fun r hr => h1 _ (skip_lt i r hi hr))
      (fun r c hr hc hne => h2 _ _ (skip_lt i r hi hr) (Nat.succ_lt_succ hc)
        (fun e => hne (Nat.succ.inj e)))]
    generalize (det n _ : R) = d
    generalize (det n _ : R) = d'
    cr

/-- Two-column expansion summand. -/
def two (n : Nat) (x y : Nat → R) (W : Nat → Nat → R) (i j : Nat) : R :=
  sg i * x i * (sg j * y (skip i j) * det n (fun r c => W (skip i (skip j r)) c))
theorem det_two (n : Nat) (M : Nat → Nat → R) : det (n+2) M = sum (n+2) (fun i => sum (n+1) (fun j =>
    two n (fun r => M r 0) (fun r => M r 1) (fun r c => M r (c+2)) i j)) := by
  rw [det_succ]; apply sum_congr; intro i _
  rw [det_succ, sum_mul]; rfl
theorem two_swap (n : Nat) (x y : Nat → R) (W : Nat → Nat → R) (i j : Nat) (h : i ≤ j) :
    two n x y W (j+1) i = -(two n y x W i j) := by
  unfold two
  rw [skip_ge h, skip_lo (Nat.lt_succ_of_le h), det_congr (M := fun r c => W (skip (j+1) (skip i r)) c)
    (N := fun r c => W (skip i (skip j r)) c) (fun r c _ _ => by rw [skip_skip i j r h])]
  generalize (det n _ : R) = d
  show -(sg j) * x (j+1) * (sg i * y i * d) = -(sg i * y i * (sg j * x (j+1) * d))
  cr
theorem det_eq01 (n : Nat) (M : Nat → Nat → R) (h : ∀ r, r < n+2 → M r 0 = M r 1) :
    det (n+2) M = 0 := by
  rw [det_two]; apply sum_dbl; intro i j hij hj
  rw [two_swap _ _ _ _ i j hij]
  have e : two n (fun r => M r 1) (fun r => M r 0) (fun r c => M r (c+2)) i j
      = two n (fun r => M r 0) (fun r => M r 1) (fun r c => M r (c+2)) i j := by
    unfold two
    show sg i * M i 1 * (sg j * M (skip i j) 0 * _) = sg i * M i 0 * (sg j * M (skip i j) 1 * _)
    rw [skip_ge hij, h i (Nat.lt_of_le_of_lt hij (Nat.lt_succ_of_lt hj)), h (j+1) (Nat.succ_lt_succ hj)]
  rw [e, addN]
def sw : Nat → Nat
  | 0 => 1
  | 1 => 0
  | c+2 => c+2
/-- Swapping the first two columns negates the determinant. -/
theorem det_swap01 (n : Nat) (M : Nat → Nat → R) :
    det (n+2) (fun r c => M r (sw c)) = -det (n+2) M := by
  apply negU; rw [det_two, det_two, ← sum_add]
  rw [sum_congr (fun i _ => (sum_add (n+1) _ _).symm)]
  apply sum_dbl; intro i j hij _
  rw [two_swap _ _ _ _ i j hij, two_swap _ _ _ _ i j hij]
  show two n (fun r => M r 1) (fun r => M r 0) (fun r c => M r (c+2)) i j +
    two n (fun r => M r 0) (fun r => M r 1) (fun r c => M r (c+2)) i j +
    (-two n (fun r => M r 0) (fun r => M r 1) (fun r c => M r (c+2)) i j +
    -two n (fun r => M r 1) (fun r => M r 0) (fun r c => M r (c+2)) i j) = 0
  rw [← negA, addC (two n (fun r => M r 0) _ _ i j), addN]
theorem det_minors0 (n : Nat) (M : Nat → Nat → R)
    (h : ∀ i, i < n+1 → det n (fun r c => M (skip i r) (c+1)) = 0) : det (n+1) M = 0 := by
  rw [det_succ]; apply sum_zero; intro i hi; rw [h i hi, mul0]
/-- Alternating: two equal columns give determinant zero. -/
theorem det_eqcol : ∀ (n p q : Nat) (M : Nat → Nat → R), p < q → q < n →
    (∀ r, r < n → M r p = M r q) → det n M = 0
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, _, 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n+1, p+1, q+1, M, hp, hq, h => det_minors0 n M (fun i hi =>
      det_eqcol n p q _ (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq)
        (fun r hr => h _ (skip_lt i r hi hr)))
  | 1, 0, _+1, _, _, h, _ => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | n+2, 0, 1, M, _, _, h => det_eq01 n M h
  | n+2, 0, q+2, M, _, hq, h => by
    have h2 : det (n+2) (fun r c => M r (sw c)) = 0 := det_minors0 (n+1) _ (fun i hi =>
      det_eqcol (n+1) 0 (q+1) _ (Nat.succ_pos q) (Nat.lt_of_succ_lt_succ hq)
        (fun r hr => h _ (skip_lt i r hi hr)))
    rw [det_swap01] at h2; rw [← negN (det (n+2) M), h2, neg0]

def upd (M : Nat → Nat → R) (q : Nat) (x : Nat → R) : Nat → Nat → R :=
  fun r c => if c = q then x r else M r c
omit [CR R] in
theorem upd_eq (M : Nat → Nat → R) (q : Nat) (x : Nat → R) (r : Nat) : upd M q x r q = x r := ifp rfl
omit [CR R] in
theorem upd_ne (M : Nat → Nat → R) (q : Nat) (x : Nat → R) (r c : Nat) (h : c ≠ q) :
    upd M q x r c = M r c := ifn h
theorem det_upd_lin (n q : Nat) (t : R) (M : Nat → Nat → R) (x y : Nat → R) (hq : q < n) :
    det n (upd M q (fun r => x r + t * y r)) = det n (upd M q x) + t * det n (upd M q y) := by
  apply det_lin n q t _ _ _ hq
  · intro r _; rw [upd_eq, upd_eq, upd_eq]
  · intro r c _ _ h; rw [upd_ne _ _ _ _ _ h, upd_ne _ _ _ _ _ h, upd_ne _ _ _ _ _ h]; exact ⟨rfl, rfl⟩
theorem det_upd_col (n p q : Nat) (M : Nat → Nat → R) (hp : p < n) (hq : q < n) (h : p ≠ q) :
    det n (upd M q (fun r => M r p)) = 0 := by
  cases Nat.lt_or_ge p q with
  | inl l => exact det_eqcol n p q _ l hq (fun r _ => by rw [upd_eq, upd_ne _ _ _ _ _ h])
  | inr g => exact det_eqcol n q p _ (Nat.lt_of_le_of_ne g (Ne.symm h)) hp
              (fun r _ => by rw [upd_eq, upd_ne _ _ _ _ _ h])
/-- Column operation: add a combination of other columns to column `q`. -/
theorem det_colop (n q : Nat) (M : Nat → Nat → R) (a : Nat → R) (hq : q < n) :
    ∀ k, k ≤ n → (∀ p, p < k → p = q → a p = 0) →
    det n (upd M q (fun r => M r q + sum k (fun p => a p * M r p))) = det n M
  | 0, _, _ => det_congr (fun r c _ _ => by
      by_cases e : c = q
      · rw [e, upd_eq]; exact add0 _
      · rw [upd_ne _ _ _ _ _ e])
  | k+1, hk, ha => by
    rw [det_congr (N := upd M q (fun r => (M r q + sum k (fun p => a p * M r p)) + a k * M r k))
      (fun r c _ _ => by
        by_cases e : c = q
        · rw [e, upd_eq, upd_eq, addA]; rfl
        · rw [upd_ne _ _ _ _ _ e, upd_ne _ _ _ _ _ e]),
      det_upd_lin n q (a k) M (fun r => M r q + sum k (fun p => a p * M r p)) (fun r => M r k) hq,
      det_colop n q M a hq k (Nat.le_of_succ_le hk) (fun p hp => ha p (Nat.lt_succ_of_lt hp))]
    by_cases e : k = q
    · rw [ha k (Nat.lt_succ_self k) e, zmul, add0]
    · rw [det_upd_col n k q M hk hq e, mul0, add0]

/-- Rows `0..k` supported on columns `< k` force determinant zero. -/
theorem det_zero_blk : ∀ (n k : Nat) (M : Nat → Nat → R), k < n →
    (∀ r c, r ≤ k → k ≤ c → c < n → M r c = 0) → det n M = 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n+1, 0, M, _, h => by
    rw [det_succ]; apply sum_zero; intro i hi
    cases i with
    | zero => rw [h 0 0 (Nat.le_refl 0) (Nat.le_refl 0) (Nat.succ_pos n), mul0, zmul]
    | succ i =>
      rw [det_zero_blk n 0 (fun r c => M (skip (i+1) r) (c+1))
        (Nat.lt_of_le_of_lt (Nat.zero_le i) (Nat.lt_of_succ_lt_succ hi))
        (fun r c hr _ hc => by
          rw [Nat.le_antisymm hr (Nat.zero_le r)]; exact h 0 (c+1) (Nat.le_refl 0) (Nat.zero_le _) (Nat.succ_lt_succ hc)), mul0]
  | n+1, k+1, M, hk, h => det_minors0 n M (fun i _ => det_zero_blk n k _ (Nat.lt_of_succ_lt_succ hk)
      (fun r c hr hkc hc => h _ _ (Nat.le_trans (skip_le i r) (Nat.succ_le_succ hr))
        (Nat.succ_le_succ hkc) (Nat.succ_lt_succ hc)))

/-- Block lower triangular determinant, arbitrary block sizes. -/
theorem det_blk_tri : ∀ (k m : Nat) (M : Nat → Nat → R),
    (∀ r c, r < k → k ≤ c → c < k+m → M r c = 0) →
    det (k+m) M = det k M * det m (fun r c => M (k+r) (k+c))
  | 0, m, M, _ => by
    show _ = 1 * _
    rw [omul, Nat.zero_add]; exact det_congr (fun r c _ _ => by rw [Nat.zero_add, Nat.zero_add])
  | k+1, m, M, h => by
    have e : k+1+m = (k+m)+1 := Nat.succ_add k m
    have h' : ∀ r c, r < k+1 → k+1 ≤ c → c < (k+m)+1 → M r c = 0 := by rw [← e]; exact h
    have hs := sum_split (R := R) (k+1) m
      (fun i => sg i * M i 0 * det (k+m) (fun r c => M (skip i r) (c+1)))
    rw [e] at hs
    rw [e, det_succ, hs, sum_zero (n := m), add0, det_succ, sum_mulr]
    · apply sum_congr; intro i hi
      rw [det_blk_tri k m (fun r c => M (skip i r) (c+1)) (fun r c hr hk hc =>
        h' _ _ (skip_lt i r hi hr) (Nat.succ_le_succ hk) (Nat.succ_lt_succ hc)), ← mulA]
      apply congrArg
      apply det_congr; intro r c _ _
      rw [skip_ge (Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.le_add_right k r)),
        Nat.succ_add, Nat.succ_add]
    · intro i hi
      have hkm : k < k+m := Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
      rw [det_zero_blk (k+m) k (fun r c => M (skip (k+1+i) r) (c+1)) hkm (fun r c hr hk hc => by
        have hr' := Nat.lt_succ_of_le hr
        show M (skip (k+1+i) r) (c+1) = 0
        rw [skip_lo (Nat.lt_of_lt_of_le hr' (Nat.le_add_right (k+1) i))]
        exact h' _ _ hr' (Nat.succ_le_succ hk) (Nat.succ_lt_succ hc)), mul0]

/-- Simultaneous block column operation. -/
theorem det_blkop (k : Nat) (M X : Nat → Nat → R) (n : Nat) : ∀ m, k + m ≤ n →
    det n (fun r c => if k ≤ c ∧ c < k+m then M r c + sum k (fun p => X p c * M r p) else M r c)
      = det n M
  | 0, _ => det_congr (fun r c _ _ =>
      ifn (fun h => Nat.lt_irrefl k (Nat.lt_of_le_of_lt h.1 h.2)))
  | m+1, hm => by
    rw [← det_blkop k M X n m (Nat.le_of_succ_le hm)]
    refine Eq.trans ?_ (det_colop n (k+m) _ (fun p => X p (k+m)) hm k
        (Nat.le_trans (Nat.le_add_right k (m+1)) hm)
        (fun p hp e => absurd (Nat.le_add_right k m) (Nat.not_le_of_gt (by rw [← e]; exact hp))))
    apply det_congr; intro r c _ _
    by_cases e : c = k+m
    · rw [e, upd_eq, ifp ⟨Nat.le_add_right k m, Nat.lt_succ_self _⟩,
        ifn (fun h => Nat.lt_irrefl _ h.2)]
      apply congrArg; apply sum_congr; intro p hp
      rw [ifn (fun h => Nat.lt_irrefl k (Nat.lt_of_le_of_lt h.1 hp))]
    · rw [upd_ne _ _ _ _ _ e]
      by_cases h : k ≤ c ∧ c < k+m
      · rw [ifp h, ifp ⟨h.1, Nat.lt_succ_of_lt h.2⟩]
      · rw [ifn h, ifn (fun h2 => h ⟨h2.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2.2) e⟩)]

theorem ksub : ∀ k s : Nat, k + s - k = s
  | 0, s => by rw [Nat.zero_add]; rfl
  | k+1, s => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact ksub k s

/-- Schur with a solve witness: `A X + B = 0` gives `det M = det A * det (D + C X)`. -/
theorem schur_witness (k m : Nat) (M X : Nat → Nat → R)
    (h : ∀ r c, r < k → c < m → M r (k+c) + sum k (fun p => X p c * M r p) = 0) :
    det (k+m) M = det k M *
      det m (fun r c => M (k+r) (k+c) + sum k (fun p => X p c * M (k+r) p)) := by
  rw [← det_blkop k M (fun p c => X p (c-k)) (k+m) m (Nat.le_refl _), det_blk_tri k m]
  · congr 1
    · exact det_congr (fun r c _ hc => ifn (fun h2 => Nat.lt_irrefl k (Nat.lt_of_le_of_lt h2.1 hc)))
    · apply det_congr; intro r c _ hc
      show (if _ then _ else _) = _
      rw [ifp ⟨Nat.le_add_right k c, Nat.add_lt_add_left hc k⟩, ksub]
  · intro r c hr hk hc
    rw [ifp ⟨hk, hc⟩]
    have ⟨s, hs⟩ := Nat.le.dest hk
    subst hs
    rw [ksub]; exact h r s hr (Nat.lt_of_add_lt_add_left hc)
end Det
/-! ## 2. `Int` is an (ordered) `CR`, proved without `propext` -/
section IntRing
def dn : Nat → Nat → Int
  | a, 0 => Int.ofNat a
  | 0, b+1 => Int.negSucc b
  | a+1, b+1 => dn a b
termination_by structural _ b => b
theorem dn0 : ∀ b, dn 0 b = Int.negOfNat b
  | 0 => rfl
  | _+1 => rfl
theorem dn_shift (a b : Nat) : ∀ k, dn (a+k) (b+k) = dn a b
  | 0 => rfl
  | k+1 => dn_shift a b k
theorem dn_eq {a b c d : Nat} (h : a + d = c + b) : dn a b = dn c d := by
  rw [← dn_shift a b d, h, Nat.add_comm b d, dn_shift]
theorem zsub : ∀ a : Nat, 0 - a = 0
  | 0 => rfl
  | a+1 => congrArg Nat.pred (zsub a)
theorem snn : ∀ a b, Int.subNatNat a b = dn a b
  | 0, 0 => rfl
  | a+1, 0 => by unfold Int.subNatNat; rw [zsub (a+1)]; rfl
  | 0, _+1 => rfl
  | a+1, b+1 => by
    rw [show dn (a+1) (b+1) = dn a b from rfl, ← snn a b]
    unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
theorem dn_nf : ∀ a b, ∃ k c, (a = c+k ∧ b = 0+k) ∨ (a = 0+k ∧ b = c+k)
  | a, 0 => ⟨0, a, Or.inl ⟨rfl, rfl⟩⟩
  | 0, b+1 => ⟨0, b+1, Or.inr ⟨rfl, rfl⟩⟩
  | a+1, b+1 => match dn_nf a b with
    | ⟨k, c, Or.inl h⟩ => ⟨k+1, c, Or.inl ⟨congrArg (·+1) h.1, congrArg (·+1) h.2⟩⟩
    | ⟨k, c, Or.inr h⟩ => ⟨k+1, c, Or.inr ⟨congrArg (·+1) h.1, congrArg (·+1) h.2⟩⟩
theorem nD (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem nA (a b : Nat) : ∀ c, a*b*c = a*(b*c)
  | 0 => rfl
  | c+1 => by
    show a*b*c + a*b = a*(b*c + b)
    rw [Nat.mul_add, nA a b c]
theorem nL (a b c : Nat) : a*(b*c) = b*(a*c) := by rw [← nA, Nat.mul_comm a b, nA]
macro "nr" : tactic => `(tactic| (
  (conv => lhs; (try simp only [Nat.mul_add, nD, nA, Nat.mul_comm,
  nL, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_zero, Nat.zero_mul,
  Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]))
  try (conv => rhs; (try simp only [Nat.mul_add, nD, nA, Nat.mul_comm,
  nL, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_zero, Nat.zero_mul,
  Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]))
  try rfl))
theorem ofN_add_neg (a : Nat) : ∀ d, Int.ofNat a + dn 0 d = dn a d
  | 0 => rfl
  | d+1 => snn a (d+1)
theorem neg_add_ofN (c : Nat) : ∀ b, dn 0 b + Int.ofNat c = dn c b
  | 0 => congrArg Int.ofNat (Nat.zero_add c)
  | b+1 => snn c (b+1)
theorem neg_add_neg : ∀ b d, dn 0 b + dn 0 d = dn 0 (b+d)
  | 0, 0 => rfl
  | 0, d+1 => by rw [Nat.zero_add]; exact snn 0 (d+1)
  | b+1, 0 => snn 0 (b+1)
  | b+1, d+1 => by
    show Int.negSucc (Nat.succ (b+d)) = Int.negSucc (b+1+d)
    rw [Nat.succ_add]
theorem dn_add (a b c d : Nat) : dn a b + dn c d = dn (a+c) (b+d) := by
  have ⟨k, x, h⟩ := dn_nf a b
  have ⟨l, y, h2⟩ := dn_nf c d
  cases h with
  | inl h => cases h2 with
    | inl h2 =>
      rw [h.1, h.2, h2.1, h2.2, dn_shift, dn_shift]
      exact dn_eq (a := x+y) (b := 0) (by nr)
    | inr h2 =>
      rw [h.1, h.2, h2.1, h2.2, dn_shift, dn_shift]
      exact (ofN_add_neg x y).trans (dn_eq (by nr))
  | inr h => cases h2 with
    | inl h2 =>
      rw [h.1, h.2, h2.1, h2.2, dn_shift, dn_shift]
      exact (neg_add_ofN y x).trans (dn_eq (by nr))
    | inr h2 =>
      rw [h.1, h.2, h2.1, h2.2, dn_shift, dn_shift, neg_add_neg]
      exact dn_eq (by nr)
theorem dn_neg (a b : Nat) : -dn a b = dn b a := by
  have ⟨k, x, h⟩ := dn_nf a b
  cases h with
  | inl h => rw [h.1, h.2, dn_shift, dn_shift, dn0]; rfl
  | inr h => rw [h.1, h.2, dn_shift, dn_shift]; cases x <;> rfl
theorem mul_pn (a : Nat) : ∀ d, Int.ofNat a * dn 0 d = dn 0 (a*d)
  | 0 => rfl
  | _+1 => (dn0 _).symm
theorem mul_np (c : Nat) : ∀ b, dn 0 b * Int.ofNat c = dn 0 (b*c)
  | 0 => by rw [Nat.zero_mul]; exact congrArg Int.ofNat (Nat.zero_mul c)
  | _+1 => (dn0 _).symm
theorem mul_nn : ∀ b d, dn 0 b * dn 0 d = dn (b*d) 0
  | 0, 0 => rfl
  | 0, d+1 => by rw [Nat.zero_mul]; show Int.negOfNat (0 * (d+1)) = _; rw [Nat.zero_mul]; rfl
  | _+1, 0 => rfl
  | _+1, _+1 => rfl
theorem dn_mul (a b c d : Nat) : dn a b * dn c d = dn (a*c+b*d) (a*d+b*c) := by
  have ⟨k, x, h⟩ := dn_nf a b
  have ⟨l, y, h2⟩ := dn_nf c d
  cases h with
  | inl h => cases h2 with
    | inl h2 =>
      rw [h.1, h.2, h2.1, h2.2, dn_shift, dn_shift]
      exact dn_eq (a := x*y) (b := 0) (by nr)
    | inr h2 =>
      rw [h.1, h.2, h2.1, h2.2, dn_shift, dn_shift]
      exact (mul_pn x y).trans (dn_eq (by nr))
  | inr h => cases h2 with
    | inl h2 =>
      rw [h.1, h.2, h2.1, h2.2, dn_shift, dn_shift]
      exact (mul_np y x).trans (dn_eq (by nr))
    | inr h2 =>
      rw [h.1, h.2, h2.1, h2.2, dn_shift, dn_shift]
      exact (mul_nn x y).trans (dn_eq (by nr))
theorem dn_ex : ∀ z : Int, ∃ a b, z = dn a b
  | Int.ofNat a => ⟨a, 0, rfl⟩
  | Int.negSucc b => ⟨0, b+1, rfl⟩
theorem nn_ex : ∀ z : Int, Int.NonNeg z → ∃ n : Nat, z = Int.ofNat n
  | _, Int.NonNeg.mk n => ⟨n, rfl⟩
instance : CR Int where
  add_assoc x y z := by
    have ⟨a, b, h⟩ := dn_ex x; have ⟨c, d, h2⟩ := dn_ex y; have ⟨e, f, h3⟩ := dn_ex z
    rw [h, h2, h3, dn_add, dn_add, dn_add, dn_add, Nat.add_assoc, Nat.add_assoc]
  add_comm x y := by
    have ⟨a, b, h⟩ := dn_ex x; have ⟨c, d, h2⟩ := dn_ex y
    rw [h, h2, dn_add, dn_add, Nat.add_comm a, Nat.add_comm b]
  add_zero x := by cases x <;> rfl
  add_neg x := by
    have ⟨a, b, h⟩ := dn_ex x
    rw [h, dn_neg, dn_add]; exact dn_eq (c := 0) (d := 0) (by nr)
  mul_assoc x y z := by
    have ⟨a, b, h⟩ := dn_ex x; have ⟨c, d, h2⟩ := dn_ex y; have ⟨e, f, h3⟩ := dn_ex z
    rw [h, h2, h3, dn_mul, dn_mul, dn_mul, dn_mul]; exact dn_eq (by nr)
  mul_comm x y := by
    have ⟨a, b, h⟩ := dn_ex x; have ⟨c, d, h2⟩ := dn_ex y
    rw [h, h2, dn_mul, dn_mul]; exact dn_eq (by nr)
  mul_one x := by
    have ⟨a, b, h⟩ := dn_ex x
    rw [h]; exact (dn_mul a b 1 0).trans (dn_eq (by nr))
  mul_add x y z := by
    have ⟨a, b, h⟩ := dn_ex x; have ⟨c, d, h2⟩ := dn_ex y; have ⟨e, f, h3⟩ := dn_ex z
    rw [h, h2, h3, dn_add, dn_mul, dn_mul, dn_mul, dn_add]; exact dn_eq (by nr)
instance : OCR Int where
  nn := Int.NonNeg
  nn_add x y h h2 := by
    have ⟨a, e⟩ := nn_ex x h; have ⟨b, e2⟩ := nn_ex y h2
    rw [e, e2]; exact Int.NonNeg.mk (a+b)
  nn_mul x y h h2 := by
    have ⟨a, e⟩ := nn_ex x h; have ⟨b, e2⟩ := nn_ex y h2
    rw [e, e2]; exact Int.NonNeg.mk (a*b)
  nn_sq x := by
    cases x with
    | ofNat a => exact Int.NonNeg.mk (a*a)
    | negSucc a => exact Int.NonNeg.mk ((a+1)*(a+1))
/-- Cancellation of a positive integer factor. -/
theorem int_cancel (k : Nat) (x y : Int) (h : Int.ofNat (k+1) * x = Int.ofNat (k+1) * y) : x = y := by
  have h2 : Int.ofNat (k+1) * (x + -y) = 0 := by rw [mulD, mulN, h, addN]
  apply eqOfSub
  generalize x + -y = z at h2
  cases z with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m => exact absurd (Int.ofNat.inj h2) (snz _)
  | negSucc m => exact Int.noConfusion h2
end IntRing

/-! ## 3. Schur complement, congruence and Kron reduction (cleared denominators)

`InvS t k A G` says `A G = t I_k`, so `A⁻¹ = G / t`. `t = 1` is a true inverse. -/
section Schur
variable {R : Type} [CR R]
def dot (n : Nat) (x y : Nat → R) : R := sum n (fun i => x i * y i)
def mv (n : Nat) (A : Nat → Nat → R) (x : Nat → R) : Nat → R := fun r => sum n (fun p => A r p * x p)
def InvS (t : R) (k : Nat) (A G : Nat → Nat → R) : Prop :=
  ∀ r c, r < k → c < k → sum k (fun p => A r p * G p c) = if r = c then t else 0
/-- Cleared Schur complement `t D - C G B`. -/
def schurC (t : R) (k : Nat) (M G : Nat → Nat → R) : Nat → Nat → R := fun r c =>
  t * M (k+r) (k+c) + -(sum k (fun p => M (k+r) p * mv k G (fun q => M q (k+c)) p))

theorem sum_pickt (t : R) (f : Nat → R) (n r : Nat) (h : r < n) :
    sum n (fun c => (if r = c then t else 0) * f c) = t * f r := by
  rw [← sum_delta (t * f r) n r h]; apply sum_congr; intro c _
  by_cases e : r = c
  · rw [ifp e, ifp e, e]
  · rw [ifn e, ifn e, zmul]
theorem dot_comm (n : Nat) (x y : Nat → R) : dot n x y = dot n y x := sum_congr (fun _ _ => mulC _ _)
theorem dot_addl (n : Nat) (x y z : Nat → R) : dot n (fun i => x i + y i) z = dot n x z + dot n y z := by
  unfold dot; rw [← sum_add]; exact sum_congr (fun _ _ => Dmul _ _ _)
theorem dot_addr (n : Nat) (x y z : Nat → R) : dot n z (fun i => x i + y i) = dot n z x + dot n z y := by
  rw [dot_comm, dot_addl, dot_comm n x, dot_comm n y]
theorem dot_smull (n : Nat) (a : R) (x z : Nat → R) : dot n (fun i => a * x i) z = a * dot n x z := by
  unfold dot; rw [sum_mul]; exact sum_congr (fun _ _ => mulA _ _ _)
theorem dot_smulr (n : Nat) (a : R) (x z : Nat → R) : dot n z (fun i => a * x i) = a * dot n z x := by
  rw [dot_comm, dot_smull, dot_comm]
theorem dot_congr {n : Nat} {x x' y y' : Nat → R} (h : ∀ i, i < n → x i = x' i)
    (h2 : ∀ i, i < n → y i = y' i) : dot n x y = dot n x' y' :=
  sum_congr (fun i hi => by rw [h i hi, h2 i hi])
theorem mv_add (n : Nat) (A : Nat → Nat → R) (x y : Nat → R) (r : Nat) :
    mv n A (fun i => x i + y i) r = mv n A x r + mv n A y r := dot_addr n x y (A r)
theorem mv_smul (n : Nat) (A : Nat → Nat → R) (a : R) (x : Nat → R) (r : Nat) :
    mv n A (fun i => a * x i) r = a * mv n A x r := dot_smulr n a x (A r)
/-- Transpose rule `x · (A y) = y · (Aᵀ x)` for rectangular `A`. -/
theorem dot_mv (n m : Nat) (A A' : Nat → Nat → R) (x y : Nat → R)
    (h : ∀ r c, r < n → c < m → A r c = A' c r) : dot n x (mv m A y) = dot m y (mv n A' x) := by
  unfold dot mv
  rw [sum_congr (fun i _ => sum_mul (x i) m _), sum_swap]
  apply sum_congr; intro j hj; rw [sum_mul]
  apply sum_congr; intro i hi; rw [h i j hi hj]; cr
theorem inv_apply (t : R) (k : Nat) (A G : Nat → Nat → R) (h : InvS t k A G) (b : Nat → R) (r : Nat)
    (hr : r < k) : mv k A (mv k G b) r = t * b r := by
  unfold mv
  rw [sum_congr (fun i _ => sum_mul (A r i) k _), sum_swap, ← sum_pickt t b k r hr]
  apply sum_congr; intro q hq; rw [← h r q hr hq, sum_mulr]
  exact sum_congr (fun _ _ => (mulA _ _ _).symm)

/-- **Schur determinant identity**, arbitrary block sizes `k`, `m`:
`det [[A,B],[C,D]] = det A * det (D - C A⁻¹ B)`. -/
theorem schur_det (k m : Nat) (M G : Nat → Nat → R) (h : InvS 1 k M G) :
    det (k+m) M = det k M * det m (schurC 1 k M G) := by
  have key : ∀ r c, sum k (fun p => -(mv k G (fun q => M q (k+c)) p) * M r p)
      = -(sum k (fun p => M r p * mv k G (fun q => M q (k+c)) p)) := fun r c => by
    rw [sum_neg]; exact sum_congr (fun p _ => by rw [negMul, mulC])
  rw [schur_witness k m M (fun p c => -(mv k G (fun q => M q (k+c)) p))]
  · apply congrArg; apply det_congr; intro r c _ _
    rw [key]; unfold schurC; rw [omul]
  · intro r c hr _
    rw [key]
    have h2 := inv_apply 1 k M G h (fun q => M q (k+c)) r hr
    rw [show sum k (fun p => M r p * mv k G (fun q => M q (k+c)) p) = _ from h2, omul, addN]

/-- **Kron reduction preserves zero row sums**: `L 1 = 0` implies `(t L_BB - L_BI G L_IB) 1 = 0`. -/
theorem kron_row_sum (t : R) (k m : Nat) (L G : Nat → Nat → R) (hG : InvS t k G L)
    (hL : ∀ r, r < k+m → sum (k+m) (fun c => L r c) = 0) (r : Nat) (hr : r < m) :
    sum m (fun c => schurC t k L G r c) = 0 := by
  have hB : ∀ q, q < k → sum m (fun c => L q (k+c)) = -(mv k L (fun _ => 1) q) := fun q hq => by
    apply negU
    rw [show mv k L (fun _ => 1) q = sum k (fun c => L q c) from sum_congr (fun _ _ => mul1 _),
      addC, ← sum_split]
    exact hL q (Nat.lt_of_lt_of_le hq (Nat.le_add_right k m))
  have hX : ∀ p, p < k → sum m (fun c => mv k G (fun q => L q (k+c)) p) = -t := fun p hp => by
    unfold mv; rw [sum_swap]
    rw [sum_congr (g := fun q => -(G p q * mv k L (fun _ => 1) q))
      (fun q hq => by rw [← sum_mul, hB q hq, mulN]), ← sum_neg]
    have h2 := inv_apply t k G L hG (fun _ => 1) p hp
    rw [show sum k (fun q => G p q * mv k L (fun _ => 1) q) = _ from h2, mul1]
  unfold schurC
  rw [sum_add, ← sum_mul, ← sum_neg, sum_swap,
    sum_congr (n := k) (g := fun p => -(t * L (k+r) p)) (fun p hp => by
      rw [← sum_mul, hX p hp, mulN, mulC]), ← sum_neg, negN, ← sum_mul, ← mulD, addC, ← sum_split,
    hL _ (Nat.add_lt_add_left hr k), mul0]

theorem schurC_mv (t : R) (k m : Nat) (M G : Nat → Nat → R) (z : Nat → R) (r : Nat) :
    mv m (schurC t k M G) z r = t * mv m (fun i j => M (k+i) (k+j)) z r +
      -(mv k (fun i j => M (k+i) j) (mv k G (mv m (fun i j => M i (k+j)) z)) r) := by
  have e : ∀ p, mv k G (mv m (fun i j => M i (k+j)) z) p
      = sum m (fun c => mv k G (fun q => M q (k+c)) p * z c) := fun p => by
    unfold mv
    rw [sum_congr (fun q _ => sum_mul (G p q) m _), sum_swap]
    apply sum_congr; intro c _; rw [sum_mulr]; exact sum_congr (fun _ _ => (mulA _ _ _).symm)
  show sum m (fun c => schurC t k M G r c * z c) = t * sum m _ + -(sum k (fun p => _ * _))
  rw [sum_congr (n := k) (fun p _ => by rw [e p, sum_mul]), sum_swap, sum_mul, sum_neg, ← sum_add]
  apply sum_congr; intro c _
  unfold schurC; rw [Dmul, negMul, sum_mulr, mulA]
  apply congrArg; apply congrArg; exact sum_congr (fun _ _ => mulA _ _ _)

/-- The bilinear form of `M` splits into blocks. -/
theorem form_split (k m : Nat) (M : Nat → Nat → R) (u v : Nat → R) :
    dot (k+m) u (mv (k+m) M v) =
      (dot k u (mv k M v) + dot k u (mv m (fun i j => M i (k+j)) (fun i => v (k+i)))) +
      (dot m (fun i => u (k+i)) (mv k (fun i j => M (k+i) j) v) +
       dot m (fun i => u (k+i)) (mv m (fun i j => M (k+i) (k+j)) (fun i => v (k+i)))) := by
  have e : ∀ r, mv (k+m) M v r = mv k M v r + mv m (fun i j => M i (k+j)) (fun i => v (k+i)) r :=
    fun r => sum_split k m _
  rw [← dot_addr, ← dot_addr]
  exact (sum_split k m _).trans (by
    congr 1
    · exact sum_congr (fun i _ => by rw [e])
    · exact sum_congr (fun i _ => by rw [e]; rfl))

theorem ring_congr (t a b c d w : R) : (t*(t*a) + t*(t*b)) + (t*(t*c) + t*w) + t*(t*d + -w)
    = t*(t*((a+b)+(c+d))) := by
  rw [mulD t (t*d), mulN, addC (t*(t*d)), addA (t*(t*a) + t*(t*b)), addA (t*(t*c)) (t*w), addNL]; cr

/-- **Symmetric congruence / Haynsworth splitting** (cleared denominators, arbitrary sizes).
With `w(z) = G B z` and `y = t x + w(z)`, `t² uᵀ M v = y_uᵀ A y_v + t z_uᵀ (t D - C G B) z_v`. -/
theorem haynsworth_congruence (t : R) (k m : Nat) (M G : Nat → Nat → R) (hG : InvS t k M G)
    (hs : ∀ i j, M i j = M j i) (u v : Nat → R) :
    let B := fun i j => M i (k+j)
    let y := fun (x : Nat → R) i => t * x i + mv k G (mv m B (fun i => x (k+i))) i
    dot k (y u) (mv k M (y v)) + t * dot m (fun i => u (k+i)) (mv m (schurC t k M G) (fun i => v (k+i)))
      = t * (t * dot (k+m) u (mv (k+m) M v)) := by
  intro B y
  have hw : ∀ (z : Nat → R) i, i < k → mv k M (mv k G (mv m B z)) i = t * mv m B z i :=
    fun z i hi => inv_apply t k M G hG _ i hi
  have hA : ∀ x x' : Nat → R, dot k x (mv k M x') = dot k x' (mv k M x) :=
    fun x x' => dot_mv k k M M x x' (fun r c _ _ => hs r c)
  have hC : ∀ (z x : Nat → R), dot m z (mv k (fun i j => M (k+i) j) x) = dot k x (mv m B z) :=
    fun z x => dot_mv m k _ B z x (fun r c _ _ => hs _ _)
  have hS : dot m (fun i => u (k+i)) (mv m (schurC t k M G) (fun i => v (k+i))) =
      t * dot m (fun i => u (k+i)) (mv m (fun i j => M (k+i) (k+j)) (fun i => v (k+i))) +
      -(dot k (mv k G (mv m B (fun i => v (k+i)))) (mv m B (fun i => u (k+i)))) := by
    rw [← hC, ← dot_smulr, show ∀ a : R, -a = -1 * a from fun a => by rw [negMul, omul], ← dot_smulr,
      ← dot_addr]
    exact dot_congr (fun _ _ => rfl) (fun i _ => by rw [schurC_mv, negMul, omul])
  have hY : ∀ i, i < k → mv k M (y v) i = t * mv k M v i + t * mv m B (fun i => v (k+i)) i :=
    fun i hi => by rw [show mv k M (y v) i = _ from mv_add k M _ _ i, mv_smul, hw _ i hi]
  have hww : ∀ x : Nat → R, dot k (mv k G (mv m B (fun i => u (k+i)))) (mv k M x)
      = t * dot k x (mv m B (fun i => u (k+i))) := fun x => by
    rw [hA, ← dot_smulr]; exact dot_congr (fun _ _ => rfl) (fun i hi => hw _ i hi)
  have hcross : t * dot k (mv k G (mv m B (fun i => u (k+i)))) (mv m B (fun i => v (k+i)))
      = t * dot k (mv k G (mv m B (fun i => v (k+i)))) (mv m B (fun i => u (k+i))) := by
    rw [← hww, ← dot_smulr]; exact dot_congr (fun _ _ => rfl) (fun i hi => (hw _ i hi).symm)
  rw [hS, dot_congr (fun _ _ => rfl) hY, dot_addr, dot_smulr, dot_smulr,
    dot_addl, dot_addl, dot_smull, dot_smull, hww, mulD, mulD, hcross, form_split, hC]
  generalize (dot k u (mv k M v) : R) = a
  generalize (dot k u _ : R) = b
  generalize (dot k v _ : R) = c
  generalize (dot k _ _ : R) = w
  generalize (dot m _ _ : R) = d
  rw [ring_congr, addA a c, addL c b d, ← addA a b]

/-- Kron reduction preserves symmetry (`G` symmetric). -/
theorem kron_symm (t : R) (k : Nat) (M G : Nat → Nat → R) (hs : ∀ i j, M i j = M j i)
    (hg : ∀ i j, G i j = G j i) (r c : Nat) : schurC t k M G r c = schurC t k M G c r := by
  unfold schurC
  rw [hs (k+r) (k+c)]; apply congrArg; apply congrArg
  exact (dot_mv k k G G (fun p => M (k+r) p) (fun q => M q (k+c)) (fun i j _ _ => hg i j)).trans
    (dot_congr (fun i _ => hs _ _) (fun i _ => sum_congr (fun j _ => by
      show _ * M (k+r) j = _ * M j (k+r); rw [hs (k+r) j])))
end Schur

/-- **Kron reduction preserves positive semidefiniteness** over any ordered ring. -/
theorem kron_psd {R : Type} [OCR R] (t : R) (k m : Nat) (M G : Nat → Nat → R) (hG : InvS t k M G)
    (hs : ∀ i j, M i j = M j i) (hp : ∀ v, OCR.nn (dot (k+m) v (mv (k+m) M v))) (z : Nat → R) :
    OCR.nn (t * dot m z (mv m (schurC t k M G) z)) := by
  let b := mv m (fun i j => M i (k+j)) z
  let w := mv k G b
  let v : Nat → R := fun i => if i < k then -1 * w i else t * z (i-k)
  have v1 : ∀ i, i < k → v i = -1 * w i := fun i hi => ifp hi
  have v2 : ∀ i, v (k+i) = t * z i := fun i => by
    show (if _ then _ else _) = _
    rw [ifn (fun h => Nat.lt_irrefl k (Nat.lt_of_le_of_lt (Nat.le_add_right k i) h)), ksub]
  have h := hp v
  have hw : dot k w (mv k M w) = t * dot k w b := by
    rw [← dot_smulr]; exact dot_congr (fun _ _ => rfl) (fun i hi => inv_apply t k M G hG b i hi)
  have hC : dot m z (mv k (fun i j => M (k+i) j) w) = dot k w b :=
    dot_mv m k _ (fun i j => M i (k+j)) z w (fun r c _ _ => hs _ _)
  have m1 : ∀ i, mv k M v i = -1 * mv k M w i := fun i => by
    rw [← mv_smul]; exact sum_congr (fun p hp => by rw [v1 p hp])
  have m3 : ∀ i, mv k (fun i j => M (k+i) j) v i = -1 * mv k (fun i j => M (k+i) j) w i := fun i => by
    rw [← mv_smul]; exact sum_congr (fun p hp => by rw [v1 p hp])
  have m2 : ∀ (A : Nat → Nat → R) i, mv m A (fun i => v (k+i)) i = t * mv m A z i := fun A i => by
    rw [← mv_smul]; exact sum_congr (fun p _ => by
      show _ * v (k+p) = _ * (t * z p); rw [v2 p])
  have e : t * dot m z (mv m (schurC t k M G) z) = dot (k+m) v (mv (k+m) M v) := by
    rw [form_split, dot_congr v1 (fun i _ => m1 i), dot_congr v1 (fun i _ => m2 _ i),
      dot_congr (fun i _ => v2 i) (fun i _ => m3 i), dot_congr (fun i _ => v2 i) (fun i _ => m2 _ i),
      dot_smull, dot_smulr, dot_smull, dot_smulr, dot_smull, dot_smulr, dot_smull, dot_smulr, hw, hC,
      show dot k w (mv m (fun i j => M i (k+j)) z) = dot k w b from rfl,
      dot_congr (y' := fun r => t * mv m (fun i j => M (k+i) (k+j)) z r +
        -1 * mv k (fun i j => M (k+i) j) w r) (fun _ _ => rfl)
        (fun i _ => by rw [schurC_mv, negMul, omul]), dot_addr, dot_smulr, dot_smulr, hC]
    generalize dot k w b = x
    generalize dot m z _ = d
    rw [show (-1 : R) * (-1 * (t * x)) = t * x by cr, show (-1 : R) * (t * x) = -(t*x) by cr, addN, zadd]
    cr
  rw [e]; exact h

/-! ## 4. Foster's theorem and Rayleigh monotonicity -/
section Foster
variable {R : Type} [CR R]
/-- The image of `n` in `R`. -/
def nc : Nat → R
  | 0 => 0
  | n+1 => nc n + 1
theorem sum_const (a : R) : ∀ n, sum n (fun _ => a) = a * nc n
  | 0 => (mul0 a).symm
  | n+1 => by show sum n (fun _ => a) + a = a * (nc n + 1); rw [sum_const a n, mulD, mul1]
/-- **Trace cyclicity** `tr(AB) = tr(BA)` for rectangular `A : n×m`, `B : m×n`. -/
theorem trace_cyclic (n m : Nat) (A B : Nat → Nat → R) :
    sum n (fun i => sum m (fun j => A i j * B j i)) = sum m (fun j => sum n (fun i => B j i * A i j)) := by
  rw [sum_swap]; exact sum_congr (fun _ _ => sum_congr (fun _ _ => mulC _ _))
/-- Weighted reduced Laplacian `Bᵀ W B` of an edge-incidence matrix `B : E × m`. -/
def wlap (E : Nat) (w : Nat → R) (B : Nat → Nat → R) : Nat → Nat → R :=
  fun a b => sum E (fun e => w e * (B e a * B e b))
/-- Cleared effective resistance `xᵀ G x`; the true value is this over `t`. -/
def reff (m : Nat) (G : Nat → Nat → R) (x : Nat → R) : R := dot m x (mv m G x)
/-- **Foster's theorem**: `Σ_e w_e R_eff(e) = m` (`m = n-1`), in cleared form `t * m`. -/
theorem foster (t : R) (E m : Nat) (w : Nat → R) (B G : Nat → Nat → R) (h : InvS t m (wlap E w B) G) :
    sum E (fun e => w e * reff m G (B e)) = t * nc m := by
  rw [← sum_const, ← sum_congr (n := m) (f := fun b => sum m (fun a => wlap E w B b a * G a b))
    (fun b hb => (h b b hb hb).trans (ifp rfl))]
  unfold wlap reff dot mv
  rw [sum_congr (n := E) (g := fun e => sum m (fun a => sum m (fun b =>
    w e * (B e b * B e a) * G a b))) (fun e _ => by
      rw [sum_mul]; apply sum_congr; intro a _
      rw [sum_mul, sum_mul]; apply sum_congr; intro b _
      generalize B e a = x
      generalize B e b = y
      cr), sum_swap E m, sum_swap m m]
  apply sum_congr; intro a _
  rw [sum_swap E m]; apply sum_congr; intro b _
  rw [sum_mulr]
theorem foster_unit (E m : Nat) (w : Nat → R) (B G : Nat → Nat → R) (h : InvS 1 m (wlap E w B) G) :
    sum E (fun e => w e * reff m G (B e)) = nc m := by rw [foster 1 E m w B G h, omul]

/-- Rank-one updated Laplacian `L + dw v vᵀ`. -/
def Lup (L : Nat → Nat → R) (dw : R) (v : Nat → R) : Nat → Nat → R := fun a b => L a b + dw * (v a * v b)
/-- Updated cleared inverse `(t + dw vᵀGv) G - dw (Gv)(Gv)ᵀ`, over `t (t + dw vᵀGv)`. -/
def Gup (t : R) (m : Nat) (G : Nat → Nat → R) (dw : R) (v : Nat → R) : Nat → Nat → R :=
  fun a b => (t + dw * reff m G v) * G a b + -(dw * (mv m G v a * mv m G v b))
/-- **Sherman-Morrison**, cleared: `(L + dw v vᵀ) G' = t (t + dw vᵀGv) I`. -/
theorem sherman_morrison (t : R) (m : Nat) (L G : Nat → Nat → R) (dw : R) (v : Nat → R)
    (h : InvS t m L G) (hg : ∀ i j, G i j = G j i) :
    InvS (t * (t + dw * reff m G v)) m (Lup L dw v) (Gup t m G dw v) := by
  intro r c hr hc
  let s := t + dw * reff m G v
  let g := mv m G v
  have h1 : sum m (fun p => L r p * g p) = t * v r := inv_apply t m L G h v r hr
  have h2 : sum m (fun p => v p * G p c) = g c := sum_congr (fun p _ => by rw [mulC, hg])
  have h3 : sum m (fun p => v p * g p) = reff m G v := rfl
  have e : sum m (fun p => Lup L dw v r p * Gup t m G dw v p c) =
      (s * sum m (fun p => L r p * G p c) + s * dw * v r * sum m (fun p => v p * G p c)) +
      (-(dw * g c) * sum m (fun p => L r p * g p) +
       -(dw * v r * (dw * g c)) * sum m (fun p => v p * g p)) := by
    rw [sum_mul, sum_mul, sum_mul, sum_mul, ← sum_add, ← sum_add, ← sum_add]
    apply sum_congr; intro p _
    show (L r p + dw * (v r * v p)) * (s * G p c + -(dw * (g p * g c))) = _
    generalize L r p = l
    generalize G p c = q
    generalize g p = gp
    generalize g c = gc
    generalize v r = vr
    generalize v p = vp
    generalize s = s
    rw [Dmul, mulD, mulD]
    rw [show l * (s*q) = s*(l*q) from mulL _ _ _,
      show l * -(dw*(gp*gc)) = -(dw*gc)*(l*gp) by cr,
      show dw*(vr*vp)*(s*q) = s*dw*vr*(vp*q) by cr,
      show dw*(vr*vp) * -(dw*(gp*gc)) = -(dw*vr*(dw*gc))*(vp*gp) by cr]
    rw [addA, addA, ← addA (-(dw*gc)*(l*gp)), addC (-(dw*gc)*(l*gp)), addA]
  rw [e, h r c hr hc, h1, h2, h3]
  have z : s * dw * v r * g c + (-(dw * g c) * (t * v r) + -(dw * v r * (dw * g c)) * reff m G v) = 0 := by
    have q : -(dw * g c) * (t * v r) + -(dw * v r * (dw * g c)) * reff m G v = -(s * dw * v r * g c) := by
      show _ = -((t + dw * reff m G v) * dw * v r * g c)
      generalize reff m G v = x
      generalize g c = gc
      generalize v r = vr
      rw [Dmul, Dmul, Dmul, negA]
      rw [show -(dw*gc)*(t*vr) = -(t*dw*vr*gc) by cr,
        show -(dw*vr*(dw*gc))*x = -(dw*x*dw*vr*gc) by cr]
    rw [q, addN]
  rw [addA, z, add0]
  by_cases hrc : r = c
  · rw [ifp hrc, ifp hrc, mulC]
  · rw [ifn hrc, ifn hrc, mul0]
/-- Exact resistance update `R' = (t + dw vᵀGv) R - dw (uᵀGv)²`, over `t (t + dw vᵀGv)`. -/
theorem reff_update (t : R) (m : Nat) (G : Nat → Nat → R) (dw : R) (u v : Nat → R) :
    reff m (Gup t m G dw v) u = (t + dw * reff m G v) * reff m G u +
      -(dw * (dot m u (mv m G v) * dot m u (mv m G v))) := by
  let g := mv m G v
  have e : ∀ a, mv m (Gup t m G dw v) u a = (t + dw * reff m G v) * mv m G u a + -(dw * dot m u g) * g a := by
    intro a
    show sum m (fun b => (_ * G a b + -(dw * (g a * g b))) * u b) = _ * sum m _ + -(dw * sum m _) * g a
    rw [sum_mul, sum_mul, sum_neg, sum_mulr, ← sum_add]; apply sum_congr; intro b _
    rw [Dmul, mulA]; apply congrArg
    generalize g b = x
    generalize g a = y
    cr
  unfold reff
  rw [dot_congr (fun _ _ => rfl) (fun a _ => e a), dot_addr, dot_smulr, dot_smulr]
  apply congrArg; show -(dw * dot m u g) * dot m u g = _; rw [negMul, mulA]
end Foster

theorem reff_nn {R : Type} [OCR R] (t : R) (m : Nat) (L G : Nat → Nat → R) (h : InvS t m L G)
    (hp : ∀ x, OCR.nn (dot m x (mv m L x))) (v : Nat → R) : OCR.nn (t * reff m G v) := by
  have e : t * reff m G v = dot m (mv m G v) (mv m L (mv m G v)) := by
    unfold reff; rw [dot_comm, ← dot_smulr]
    exact dot_congr (fun _ _ => rfl) (fun i hi => (inv_apply t m L G h v i hi).symm)
  rw [e]; exact hp _
/-- **Rayleigh monotonicity**: adding conductance `dw ≥ 0` never increases an effective resistance;
`R_old - R_new ≥ 0` over the common denominator `t (t + dw vᵀGv)`. -/
theorem rayleigh {R : Type} [OCR R] (t : R) (m : Nat) (G : Nat → Nat → R) (dw : R) (u v : Nat → R)
    (hw : OCR.nn dw) : OCR.nn ((t + dw * reff m G v) * reff m G u + -(reff m (Gup t m G dw v) u)) := by
  rw [reff_update, negA, negN, ← addA, addN, zadd]
  exact OCR.nn_mul _ _ hw (OCR.nn_sq _)
/-- The common denominator `t (t + dw vᵀGv)` is `t² + dw (t vᵀGv)`, a sum of nonnegatives. -/
theorem rayleigh_denominator {R : Type} [OCR R] (t : R) (m : Nat) (L G : Nat → Nat → R) (dw : R)
    (v : Nat → R) (h : InvS t m L G) (hp : ∀ x, OCR.nn (dot m x (mv m L x))) (hw : OCR.nn dw) :
    t * (t + dw * reff m G v) = t * t + dw * (t * reff m G v) ∧ OCR.nn (dw * (t * reff m G v)) :=
  ⟨by rw [mulD, mulL], OCR.nn_mul _ _ hw (reff_nn t m L G h hp v)⟩
/-- A weighted Laplacian with nonnegative conductances is positive semidefinite. -/
theorem sum_nn {R : Type} [OCR R] : ∀ (n : Nat) (f : Nat → R), (∀ i, i < n → OCR.nn (f i)) →
    OCR.nn (sum n f)
  | 0, _, _ => by have h := OCR.nn_sq (0:R); rw [mul0] at h; exact h
  | n+1, f, h => OCR.nn_add _ _ (sum_nn n f (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))
theorem wlap_psd {R : Type} [OCR R] (E m : Nat) (w : Nat → R) (B : Nat → Nat → R)
    (hw : ∀ e, e < E → OCR.nn (w e)) (x : Nat → R) : OCR.nn (dot m x (mv m (wlap E w B) x)) := by
  have e : dot m x (mv m (wlap E w B) x) = sum E (fun e => w e * (dot m (B e) x * dot m (B e) x)) := by
    unfold dot mv wlap
    rw [sum_congr (n := E) (g := fun e => sum m (fun a => sum m (fun b => x a * (w e * (B e a * B e b) * x b))))
      (fun e _ => by
        rw [sum_mulr, sum_mul]; apply sum_congr; intro a _
        rw [sum_mul, sum_mul]; apply sum_congr; intro b _
        generalize B e a = p
        generalize B e b = q
        cr), sum_swap]
    apply sum_congr; intro a _
    rw [sum_swap, sum_mul]; apply sum_congr; intro b _
    rw [sum_mulr, sum_mul]
  rw [e]; exact sum_nn E _ (fun e he => OCR.nn_mul _ _ (hw e he) (OCR.nn_sq _))

/-! ## 5. Matrix-Tree determinants for all sizes -/
section Trees
variable {R : Type} [CR R]
def pw (x : R) : Nat → R
  | 0 => 1
  | n+1 => pw x n * x
def prod : Nat → (Nat → R) → R
  | 0, _ => 1
  | n+1, f => f 0 * prod n (fun i => f (i+1))
theorem prod_const (a : R) : ∀ (n : Nat) (f : Nat → R), (∀ i, i < n → f i = a) → prod n f = pw a n
  | 0, _, _ => rfl
  | n+1, f, h => by
    show f 0 * prod n _ = pw a n * a
    rw [h 0 (Nat.succ_pos n), prod_const a n _ (fun i hi => h (i+1) (Nat.succ_lt_succ hi)), mulC]
theorem prod_congr : ∀ (n : Nat) (f g : Nat → R), (∀ i, f i = g i) → prod n f = prod n g
  | 0, _, _, _ => rfl
  | n+1, f, g, h => by
    show f 0 * prod n _ = g 0 * prod n _
    rw [h 0, prod_congr n _ _ (fun i => h (i+1))]
theorem prod_split : ∀ (a b : Nat) (f : Nat → R), prod (a+b) f = prod a f * prod b (fun i => f (a+i))
  | 0, b, f => by
    rw [Nat.zero_add]; show _ = 1 * prod b _; rw [omul]
    exact prod_congr b _ _ (fun i => by rw [Nat.zero_add])
  | a+1, b, f => by
    rw [Nat.succ_add]; show f 0 * prod (a+b) _ = f 0 * prod a _ * _
    rw [prod_split a b, mulA]
    exact congrArg _ (congrArg _ (prod_congr b _ _ (fun i => by rw [Nat.succ_add])))
theorem det_ltri : ∀ (n : Nat) (M : Nat → Nat → R), (∀ r c, r < c → c < n → M r c = 0) →
    det n M = prod n (fun i => M i i)
  | 0, _, _ => rfl
  | n+1, M, h => by
    rw [det_succ, sum_first, sum_zero, add0]
    · show 1 * M 0 0 * det n (fun r c => M (r+1) (c+1)) = M 0 0 * prod n _
      rw [omul, det_ltri n _ (fun r c hr hc => h _ _ (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hc))]
    · intro i hi
      rw [det_zero_blk n 0 _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) (fun r c hr _ hc => by
        rw [Nat.le_antisymm hr (Nat.zero_le r)]
        exact h 0 (c+1) (Nat.succ_pos c) (Nat.succ_lt_succ hc)), mul0]
/-- Clear with the first column. -/
theorem det_clear (n : Nat) (M : Nat → Nat → R) (x : Nat → R) :
    det (n+1) M = det (n+1) (fun r c => if c = 0 then M r 0 else M r c + x c * M r 0) := by
  rw [← det_blkop 1 M (fun _ c => x c) (n+1) n (by rw [Nat.add_comm]; exact Nat.le_refl _)]
  apply det_congr; intro r c _ hc
  cases c with
  | zero => rw [ifn (fun h => Nat.not_succ_le_zero 0 h.1), ifp rfl]
  | succ c =>
    rw [ifp ⟨Nat.succ_le_succ (Nat.zero_le c), by rw [Nat.add_comm 1 n]; exact hc⟩, ifn (snz c)]
    show _ + (0 + _) = _; rw [zadd]
/-- Replace the first column by the row sums `s`, then clear with it. -/
theorem det_rowsum (n : Nat) (M : Nat → Nat → R) (s x : Nat → R)
    (hs : ∀ r, r < n+1 → sum (n+1) (fun c => M r c) = s r) :
    det (n+1) M = det (n+1) (fun r c => if c = 0 then s r else M r c + x c * s r) := by
  rw [← det_colop (n+1) 0 M (fun p => if p = 0 then 0 else 1) (Nat.succ_pos n) (n+1) (Nat.le_refl _)
    (fun p _ e => ifp e), det_clear n _ x]
  apply det_congr; intro r c hr _
  have e : M r 0 + sum (n+1) (fun p => (if p = 0 then 0 else 1) * M r p) = s r := by
    rw [← hs r hr, sum_first, sum_first, ifp rfl, zmul, zadd]
    exact congrArg _ (sum_congr (fun i _ => by rw [ifn (snz i), omul]))
  rw [upd_eq, e]
  by_cases h : c = 0
  · rw [ifp h, ifp h]
  · rw [ifn h, ifn h, upd_ne _ _ _ _ _ h]

/-- Reduced Laplacian of `K_n` (one vertex deleted): `n - 1` on the diagonal, `-1` elsewhere. -/
def lapK (n : Nat) : Nat → Nat → R := fun i j => if i = j then nc n + -1 else -1
/-- **Cayley's formula for every `n = k + 2`**: `det L'(K_n) = n^(n-2)`. -/
theorem cayley (k : Nat) : det (k+1) (lapK (k+2)) = pw (nc (k+2) : R) k := by
  have hM : ∀ r c, (lapK (k+2) r c : R) = (if r = c then nc (k+2) else 0) + -1 := fun r c => by
    unfold lapK
    by_cases h : r = c
    · rw [ifp h, ifp h]
    · rw [ifn h, ifn h, zadd]
  rw [det_rowsum k _ (fun _ => 1) (fun _ => 1) (fun r hr => by
    rw [sum_congr (fun c _ => hM r c), sum_add, sum_delta _ _ r hr, sum_const, negMul, omul]
    show nc (k+1) + 1 + -(nc (k+1)) = 1
    rw [addC (nc (k+1)), addA, addN, add0])]
  have hc : ∀ r c, c ≠ 0 → (if c = 0 then 1 else (lapK (k+2) r c : R) + 1 * 1) = if r = c then nc (k+2) else 0 :=
    fun r c h => by rw [ifn h, hM, mul1, addA, nadd, add0]
  rw [det_ltri]
  · show (if 0 = 0 then _ else _) * prod k _ = _
    rw [ifp rfl, omul]
    exact prod_const _ k _ (fun i _ => (hc (i+1) (i+1) (snz i)).trans (ifp rfl))
  · intro r c h _
    rw [hc r c (fun e => Nat.not_lt_zero r (by rw [← e]; exact h)),
      ifn (fun e => Nat.lt_irrefl c (by rw [← e] at h ⊢; exact h))]

/-- **Rank-one matrix determinant lemma**: `a det(a I_n + u vᵀ) = a^n (a + v·u)`, and for `n+1`
the factor `a` is already cancelled. -/
theorem det_rank_one (a : R) : ∀ (n : Nat) (u v : Nat → R),
    det (n+1) (fun i j => (if i = j then a else 0) + v j * u i) = pw a n * (a + dot (n+1) v u) := by
  have step : ∀ (n : Nat) (u v : Nat → R), det (n+1) (fun i j => (if i = j then a else 0) + v j * u i)
      = a * det n (fun i j => (if i = j then a else 0) + v (j+1) * u (i+1)) + v 0 * (u 0 * pw a n) := by
    intro n u v
    let M : Nat → Nat → R := fun i j => (if i = j then a else 0) + v j * u i
    rw [det_lin (n+1) 0 (v 0) M (upd M 0 (fun r => if r = 0 then a else 0)) (upd M 0 u) (Nat.succ_pos n)
      (fun r _ => by rw [upd_eq, upd_eq])
      (fun r c _ _ h => by rw [upd_ne _ _ _ _ _ h, upd_ne _ _ _ _ _ h]; exact ⟨rfl, rfl⟩)]
    congr 1
    · rw [det_succ, sum_first, sum_zero (fun i _ => by rw [upd_eq, ifn (snz i), mul0, zmul]), add0,
        upd_eq, ifp rfl]
      show 1 * a * _ = _
      rw [omul]; apply congrArg; apply det_congr; intro r c _ _
      rw [upd_ne _ _ _ _ _ (snz c)]
      show (if r+1 = c+1 then a else 0) + _ = _
      by_cases h : r = c
      · rw [ifp h, ifp (congrArg (·+1) h)]; rfl
      · rw [ifn h, ifn (fun e => h (Nat.succ.inj e))]; rfl
    · apply congrArg
      rw [det_clear n _ (fun c => -(v c))]
      have hc : ∀ r c, c ≠ 0 → (if c = 0 then upd M 0 u r 0 else upd M 0 u r c + -(v c) * upd M 0 u r 0)
          = if r = c then a else 0 := fun r c h => by
        rw [ifn h, upd_eq, upd_ne _ _ _ _ _ h]
        show (if r = c then a else 0) + v c * u r + _ = _
        rw [addA, negMul, addN, add0]
      rw [det_ltri]
      · show (if 0 = 0 then _ else _) * prod n _ = _
        rw [ifp rfl, upd_eq]; apply congrArg
        exact prod_const _ n _ (fun i _ => (hc (i+1) (i+1) (snz i)).trans (ifp rfl))
      · intro r c h _
        rw [hc r c (fun e => Nat.not_lt_zero r (by rw [← e]; exact h)),
          ifn (fun e => Nat.lt_irrefl c (by rw [← e] at h ⊢; exact h))]
  have base : ∀ (n : Nat) (u v : Nat → R),
      a * det n (fun i j => (if i = j then a else 0) + v j * u i) = pw a n * (a + dot n v u) := by
    intro n
    induction n with
    | zero => intro u v; show a * 1 = 1 * (a + 0); rw [mul1, omul, add0]
    | succ n ih =>
      intro u v
      rw [step, ih (fun i => u (i+1)) (fun i => v (i+1))]
      unfold dot; rw [sum_first]
      show _ = pw a n * a * _
      generalize (sum n _ : R) = x
      generalize pw a n = y
      generalize u 0 = p
      generalize v 0 = q
      rw [show a + (q * p + x) = (a + x) + q * p by rw [addC (q*p), addA]]; cr
  intro n u v
  rw [step, base n (fun i => u (i+1)) (fun i => v (i+1))]
  unfold dot; rw [sum_first n]
  generalize (sum n _ : R) = x
  generalize pw a n = y
  generalize u 0 = p
  generalize v 0 = q
  rw [show a + (q * p + x) = (a + x) + q * p by rw [addC (q*p), addA]]; cr

/-- Off-diagonal adjacency of `K_{a,b}` with parts `[0,a)` and `[a, ...)`. -/
def adjB (a r c : Nat) : R := if r < a then (if c < a then 0 else 1) else (if c < a then 1 else 0)
/-- Reduced Laplacian of `K_{a,b}`, one vertex of the `b` side deleted; size `a + (b-1)`. -/
def lapB (a b : Nat) : Nat → Nat → R :=
  fun r c => if r = c then (if r < a then nc b else nc a) else -(adjB a r c)
/-- **Spanning trees of `K_{a,b}` for all `a = p+1`, `b = q+1`**: `b^(a-1) a^(b-1)`. -/
theorem bipartite (p q : Nat) :
    det (p+1+q) (lapB (p+1) (q+1)) = pw (nc (q+1) : R) p * pw (nc (p+1)) q := by
  have e : p+1+q = (p+q)+1 := Nat.succ_add p q
  have hlo : ∀ i, ¬ (p+1+i < p+1) := fun i h =>
    Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right (p+1) i) h)
  have hd : ∀ r, (adjB (p+1) r r : R) = 0 := fun r => by
    unfold adjB; by_cases h : r < p+1
    · rw [ifp h, ifp h]
    · rw [ifn h, ifn h]
  have hM : ∀ r c, (lapB (p+1) (q+1) r c : R) =
      (if r = c then (if r < p+1 then nc (q+1) else nc (p+1)) else 0) + -(adjB (p+1) r c) := fun r c => by
    unfold lapB
    by_cases h : r = c
    · rw [ifp h, ifp h, ← h, hd, neg0, add0]
    · rw [ifn h, ifn h, zadd]
  let s : Nat → R := fun r => if r < p+1 then 1 else 0
  let x : Nat → R := fun c => if c < p+1 then 0 else 1
  have hsum : ∀ r, r < p+1+q → sum (p+1+q) (fun c => lapB (p+1) (q+1) r c) = s r := fun r hr => by
    rw [sum_congr (fun c _ => hM r c), sum_add, sum_delta _ _ r hr, ← sum_neg, sum_split]
    show _ = if r < p+1 then 1 else 0
    unfold adjB
    by_cases h : r < p+1
    · rw [ifp h, ifp h, sum_zero (fun c hc => by rw [ifp h, ifp hc]), zadd,
        sum_congr (g := fun _ => 1) (fun c _ => by rw [ifp h, ifn (hlo c)]), sum_const, omul]
      show nc q + 1 + -(nc q) = 1
      rw [addC (nc q), addA, addN, add0]
    · rw [ifn h, ifn h, sum_zero (n := q) (fun c _ => by rw [ifn h, ifn (hlo c)]), add0,
        sum_congr (g := fun _ => 1) (fun c hc => by rw [ifn h, ifp hc]), sum_const, omul, addN]
  have hx : ∀ r c, (r < p+1 ∨ p+1 ≤ c) → -(adjB (p+1) r c) + x c * s r = 0 := fun r c h => by
    show -(adjB (p+1) r c) + (if c < p+1 then 0 else 1) * (if r < p+1 then 1 else 0) = 0
    unfold adjB
    by_cases h1 : r < p+1
    · by_cases h2 : c < p+1
      · rw [ifp h1, ifp h2, zmul, neg0, add0]
      · rw [ifp h1, ifn h2, ifp h1, mul1, nadd]
    · cases h with
      | inl h => exact absurd h h1
      | inr h =>
        have h2 : ¬ c < p+1 := Nat.not_lt_of_le h
        rw [ifn h1, ifn h2, ifn h1, mul0, neg0, add0]
  rw [e] at hsum
  rw [e, det_rowsum (p+q) _ s x hsum, det_ltri]
  · rw [← e, prod_split]
    congr 1
    · show (if 0 = 0 then s 0 else _) * prod p _ = _
      rw [ifp rfl, show s 0 = 1 from ifp (Nat.succ_pos p), omul]
      apply prod_const; intro i hi
      have hi' : i+1 < p+1 := Nat.succ_lt_succ hi
      show (if i+1 = 0 then _ else lapB (p+1) (q+1) (i+1) (i+1) + x (i+1) * s (i+1)) = _
      rw [ifn (snz i), hM, addA, hx _ _ (Or.inl hi'), add0, ifp rfl, ifp hi']
    · apply prod_const; intro i _
      show (if p+1+i = 0 then _ else lapB (p+1) (q+1) (p+1+i) (p+1+i) + x (p+1+i) * s (p+1+i)) = _
      rw [ifn (fun h => Nat.not_lt_zero p (Nat.lt_of_lt_of_le (Nat.le_add_right (p+1) i) (Nat.le_of_eq h))),
        hM, addA,
        hx _ _ (Or.inr (Nat.le_add_right _ _)), add0, ifp rfl, ifn (hlo i)]
  · intro r c h _
    rw [ifn (fun e => Nat.not_lt_zero r (by rw [← e]; exact h)), hM,
      ifn (fun e => Nat.lt_irrefl c (by rw [← e] at h ⊢; exact h)), zadd]
    apply hx
    cases Nat.lt_or_ge r (p+1) with
    | inl l => exact Or.inl l
    | inr g => exact Or.inr (Nat.le_of_lt (Nat.lt_of_le_of_lt g h))

/-- `(-1, 0, 0, ...)`. -/
def e1 : Nat → R
  | 0 => -1
  | _+1 => 0
/-- Tridiagonal `(-1, 3, -1)` matrix: the opened wheel (fan type) Laplacian. -/
def tri : Nat → Nat → R
  | 0, 0 => 1+1+1
  | 0, c+1 => e1 c
  | r+1, 0 => e1 r
  | r+1, c+1 => tri r c
/-- **Exact tridiagonal recurrence** `T(n+2) = 3 T(n+1) - T(n)`. -/
theorem tri_rec (n : Nat) : det (n+2) (tri (R := R)) = (1+1+1) * det (n+1) tri + -(det n tri) := by
  have h1 : det (n+1) (fun r c => (tri (skip 1 r) (c+1) : R)) = -(det n tri) := by
    rw [det_succ, sum_first, sum_zero, add0]
    · show 1 * -1 * det n (fun r c => tri r c) = _; rw [omul, negMul, omul]
    · intro i hi
      rw [det_zero_blk n 0 _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) (fun r c hr _ _ => by
        rw [Nat.le_antisymm hr (Nat.zero_le r)]; rfl), mul0]
  rw [det_succ, sum_first, sum_first, sum_zero (fun i _ => by
    show _ * 0 * _ = _; rw [mul0, zmul]), add0]
  show 1 * (1+1+1) * det (n+1) (fun r c => tri r c) + -1 * -1 * det (n+1) (fun r c => tri (skip 1 r) (c+1)) = _
  rw [h1, show (-1 * -1 : R) = 1 by rw [negMul, omul, negN], omul, omul]
end Trees

/-! ## 6. Wheels: Lucas numbers for every rim length -/
section Wheel
variable {R : Type} [CR R]
/-- The recurrence `f(n+2) = 3 f(n+1) - f(n)` with initial values `x, y`. -/
def seq (x y : R) : Nat → R
  | 0 => x
  | 1 => y
  | n+2 => (1+1+1) * seq x y (n+1) + -(seq x y n)
theorem seq_uniq (f : Nat → R) (h : ∀ n, f (n+2) = (1+1+1) * f (n+1) + -(f n)) :
    ∀ n, f n = seq (f 0) (f 1) n ∧ f (n+1) = seq (f 0) (f 1) (n+1)
  | 0 => ⟨rfl, rfl⟩
  | n+1 => ⟨(seq_uniq f h n).2, by
      rw [h n, (seq_uniq f h n).1, (seq_uniq f h n).2]; rfl⟩
/-- `T n = det` of the `n×n` tridiagonal matrix. -/
def T (n : Nat) : R := det n tri
theorem T_rec (n : Nat) : (T (n+2) : R) = (1+1+1) * T (n+1) + -(T n) := tri_rec n
theorem T_zero : (T 0 : R) = 1 := rfl
theorem T_one : (T 1 : R) = 1+1+1 := by
  show 0 + 1 * (1+1+1) * 1 = _; rw [zadd, omul, mul1]
theorem back {a b c d : R} (h : c = a * b + -d) : a * b + -c = d := by
  rw [h, negA, negN, ← addA, addN, zadd]
theorem sum_e1 (f : Nat → R) (n : Nat) : sum (n+1) (fun p => f p * e1 p) = -(f 0) := by
  have z : sum n (fun i => f (i+1) * e1 (i+1)) = 0 := sum_zero (fun _ _ => mul0 _)
  rw [sum_first, z, add0]; show f 0 * -1 = _; rw [mulN, mul1]
/-- Action of the tridiagonal matrix on a solution of the recurrence: only boundary terms survive. -/
theorem tri_act : ∀ (r n : Nat) (f : Nat → R), (∀ i, f (i+2) = (1+1+1) * f (i+1) + -(f i)) → r < n →
    sum n (fun p => f p * tri r p) =
      (if r = 0 then (1+1+1) * f 0 + -(f 1) else 0) + (if r+1 = n then f n else 0)
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, 1, f, _, _ => by
    rw [ifp rfl, ifp rfl, addA, nadd, add0]; show 0 + f 0 * (1+1+1) = _; rw [zadd, mulC]
  | 0, n+2, f, _, _ => by
    rw [ifp rfl, ifn (fun e => snz n (Nat.succ.inj e).symm), add0, sum_first]
    show f 0 * (1+1+1) + sum (n+1) (fun p => f (p+1) * e1 p) = _
    rw [sum_e1 (fun p => f (p+1)), mulC]
  | r+1, n+1, f, hf, h => by
    rw [sum_first, ifn (snz r)]
    show f 0 * e1 r + sum n (fun p => f (p+1) * tri r p) = _
    rw [tri_act r n (fun p => f (p+1)) (fun i => hf (i+1)) (Nat.lt_of_succ_lt_succ h), back (hf 0)]
    have e : (if r+1 = n then f (n+1) else 0) = (if r+1+1 = n+1 then f (n+1) else 0) := by
      by_cases h2 : r+1 = n
      · rw [ifp h2, ifp (congrArg (·+1) h2)]
      · rw [ifn h2, ifn (fun e => h2 (Nat.succ.inj e))]
    rw [e, ← addA]; apply congrArg (· + _)
    cases r with
    | zero => rw [ifp rfl]; show f 0 * -1 + f 0 = 0; rw [mulN, mul1, nadd]
    | succ r => rw [ifn (snz r)]; show f 0 * 0 + 0 = 0; rw [mul0, add0]
/-- The reflected sequence `T(j+1-p)`, expressed without subtraction. -/
theorem seq_shift (x y : R) : ∀ n, seq x y (n+1) = seq y ((1+1+1)*y + -x) n ∧
    seq x y (n+2) = seq y ((1+1+1)*y + -x) (n+1)
  | 0 => ⟨rfl, rfl⟩
  | n+1 => ⟨(seq_shift x y n).2, by
      show (1+1+1) * seq x y (n+2) + -(seq x y (n+1)) = _
      rw [(seq_shift x y n).1, (seq_shift x y n).2]; rfl⟩
theorem refl_end : ∀ j, seq (T (j+1)) (T j) (j+1) = (1 : R) ∧ seq (T (j+1)) (T j) (j+2) = (0 : R)
  | 0 => ⟨rfl, by show (1+1+1) * 1 + -(T 1) = 0; rw [T_one, mul1, addN]⟩
  | j+1 => by
    rw [(seq_shift _ _ (j+1)).1, (seq_shift _ _ (j+1)).2, back (T_rec j)]; exact refl_end j
theorem tri_symm : ∀ r c : Nat, (tri r c : R) = tri c r
  | 0, 0 => rfl
  | 0, _+1 => rfl
  | _+1, 0 => rfl
  | r+1, c+1 => tri_symm r c
theorem tri_up : ∀ n r : Nat, r < n → (tri r n : R) = -(if r+1 = n then 1 else 0)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, 0, _ => by rw [ifp rfl]; rfl
  | n+2, 0, _ => by rw [ifn (fun e => snz n (Nat.succ.inj e).symm), neg0]; rfl
  | n+1, r+1, h => by
    show tri r n = _
    rw [tri_up n r (Nat.lt_of_succ_lt_succ h)]; apply congrArg
    by_cases h2 : r+1 = n
    · rw [ifp h2, ifp (congrArg (·+1) h2)]
    · rw [ifn h2, ifn (fun e => h2 (Nat.succ.inj e))]
/-- Reduced Laplacian of the wheel with rim length `n = k+3`, hub deleted: circulant `(3; -1, -1)`. -/
def lapW (k : Nat) : Nat → Nat → R := fun r c =>
  if (r = 0 ∧ c = k+2) ∨ (r = k+2 ∧ c = 0) then -1 else tri r c

theorem lapW_col (k r : Nat) (h : r < k+2) :
    (lapW k r (k+2) : R) = -((if r = 0 then 1 else 0) + (if r+1 = k+2 then 1 else 0)) := by
  unfold lapW
  by_cases h0 : r = 0
  · rw [ifp (Or.inl ⟨h0, rfl⟩), ifp h0, h0, ifn (fun e => snz k (Nat.succ.inj e).symm), add0]
  · rw [ifn (fun e => e.elim (fun e => h0 e.1) (fun e => snz _ e.2)), ifn h0, zadd, tri_up _ _ h]
theorem lapW_row (k c : Nat) (h : c < k+2) :
    (lapW k (k+2) c : R) = -((if c = 0 then 1 else 0) + (if c+1 = k+2 then 1 else 0)) := by
  rw [← lapW_col k c h]; unfold lapW
  by_cases h0 : c = 0
  · rw [ifp (Or.inr ⟨rfl, h0⟩), ifp (Or.inl ⟨h0, rfl⟩)]
  · rw [ifn (fun e => e.elim (fun e => snz _ e.1) (fun e => h0 e.2)),
      ifn (fun e => e.elim (fun e => h0 e.1) (fun e => snz _ e.2)), tri_symm]

/-- Schur complement of the wheel against its tridiagonal block, before cancelling `T(n-1)`. -/
theorem wheel_schur (k : Nat) : (T (k+2) : R) * det (k+3) (lapW k) =
    T (k+2) * ((1+1+1) * T (k+2) + -(T (k+1) + 1 + (1 + T (k+1)))) := by
  let t : R := T (k+2)
  let h : Nat → R := seq (T (k+1)) (T k)
  let X : Nat → R := fun p => h p + T p
  have hX : ∀ r, r < k+2 → sum (k+2) (fun p => X p * tri r p) =
      t * ((if r = 0 then 1 else 0) + (if r+1 = k+2 then 1 else 0)) := fun r hr => by
    show sum (k+2) (fun p => (h p + T p) * tri r p) = _
    rw [sum_congr (fun p _ => Dmul (h p) (T p) (tri r p)), sum_add,
      tri_act r (k+2) h (fun _ => rfl) hr, tri_act r (k+2) (fun p => T p) T_rec hr,
      show h (k+2) = 0 from (refl_end k).2, T_zero, T_one, mul1, addN,
      show (1+1+1) * h 0 + -(h 1) = t from (T_rec k).symm, mulD]
    congr 1
    · by_cases h0 : r = 0
      · rw [ifp h0, ifp h0, mul1]
        by_cases h1 : r+1 = k+2
        · rw [ifp h1, add0]
        · rw [ifn h1, add0]
      · rw [ifn h0, ifn h0, mul0]
        by_cases h1 : r+1 = k+2
        · rw [ifp h1, add0]
        · rw [ifn h1, add0]
    · have z : (if r = 0 then (0:R) else 0) = 0 := by
        by_cases h0 : r = 0
        · rw [ifp h0]
        · rw [ifn h0]
      rw [z, zadd]
      by_cases h1 : r+1 = k+2
      · rw [ifp h1, ifp h1, mul1]
      · rw [ifn h1, ifn h1, mul0]
  have hin : ∀ r c, r < k+2 → c < k+2 → (lapW k r c : R) = tri r c := fun r c hr hc =>
    ifn (fun e => e.elim (fun e => Nat.lt_irrefl _ (by rw [e.2] at hc; exact hc))
      (fun e => Nat.lt_irrefl _ (by rw [e.1] at hr; exact hr)))
  let M : Nat → Nat → R := upd (lapW k) (k+2) (fun r => 0 + t * lapW k r (k+2))
  have ne : ∀ c, c < k+2 → c ≠ k+2 := fun c hc e => Nat.lt_irrefl _ (by rw [e] at hc; exact hc)
  have hdet : det (k+3) M = t * det (k+3) (lapW k) := by
    show det (k+3) (upd _ _ _) = _
    rw [det_upd_lin (k+3) (k+2) t (lapW k) (fun _ => 0) (fun r => lapW k r (k+2)) (Nat.lt_succ_self _)]
    have z : det (k+3) (upd (lapW k) (k+2) (fun _ => (0:R))) = 0 := by
      have h2 := (det_congr (n := k+3) (M := upd (lapW k) (k+2) (fun _ => (0:R)))
        (fun r c _ _ => by rw [mul0, add0])).trans
        (det_upd_lin (k+3) (k+2) (-1) (lapW k) (fun _ => (0:R)) (fun _ => 0) (Nat.lt_succ_self _))
      exact h2.trans (by rw [negMul, omul, addN])
    have z2 : det (k+3) (upd (lapW k) (k+2) (fun r => lapW k r (k+2))) = det (k+3) (lapW k : Nat → Nat → R) :=
      det_congr (fun r c _ _ => by
        by_cases e : c = k+2
        · rw [e, upd_eq]
        · rw [upd_ne _ _ _ _ _ e])
    rw [z, z2, zadd]
  show t * _ = t * _
  rw [← hdet, show k+3 = (k+2)+1 from rfl, schur_witness (k+2) 1 M (fun p _ => X p)]
  · rw [det_congr (n := k+2) (N := tri) (fun r c hr hc => by
      show upd _ _ _ r c = _; rw [upd_ne _ _ _ _ _ (ne c hc), hin r c hr hc])]
    apply congrArg
    show 0 + 1 * (upd _ _ _ (k+2) (k+2) + sum (k+2) (fun p => X p * upd _ _ _ (k+2) p)) * 1 = _
    rw [zadd, omul, mul1, upd_eq, zadd]
    have d : (lapW k (k+2) (k+2) : R) = 1+1+1 := by
      unfold lapW; rw [ifn (fun e => e.elim (fun e => snz _ e.1) (fun e => snz _ e.2))]
      exact (show ∀ n : Nat, (tri n n : R) = 1+1+1 from fun n => by
        induction n with
        | zero => rfl
        | succ n ih => exact ih) (k+2)
    rw [d, mulC]; apply congrArg
    rw [sum_congr (g := fun p => X p * -((if p = 0 then 1 else 0) + (if p+1 = k+2 then 1 else 0)))
      (fun p hp => by rw [upd_ne _ _ _ _ _ (ne p hp), lapW_row k p hp])]
    rw [sum_first, ifp rfl, ifn (fun e => snz k (Nat.succ.inj e).symm), add0]
    show _ + (sum k _ + X (k+1) * -((if k+1 = 0 then 1 else 0) + (if k+1+1 = k+2 then 1 else 0))) = _
    rw [ifn (snz k), ifp rfl, zadd, sum_zero (fun i hi => by
      rw [ifn (snz i), ifn (fun e => Nat.lt_irrefl k (by
        rw [Nat.succ.inj (Nat.succ.inj e)] at hi; exact hi)), add0, neg0, mul0]), zadd,
      mulN, mulN, mul1, mul1, ← negA]
    show -(h 0 + T 0 + (h (k+1) + T (k+1))) = _
    rw [show h (k+1) = 1 from (refl_end k).1]; rfl
  · intro r c hr hc
    have hc0 : c = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hc) (Nat.zero_le c)
    show upd _ _ _ r (k+2+c) + sum (k+2) (fun p => X p * upd _ _ _ r p) = 0
    rw [hc0, show k+2+0 = k+2 from rfl, upd_eq, zadd, lapW_col k r hr, mulN,
      sum_congr (g := fun p => X p * tri r p) (fun p hp => by
        rw [upd_ne _ _ _ _ _ (ne p hp), hin r p hr hp]), hX r hr, nadd]
end Wheel

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n
def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n
theorem fib_pos : ∀ n, ∃ m, fib (n+1) = m+1
  | 0 => ⟨0, rfl⟩
  | n+1 => match fib_pos n with
    | ⟨m, h⟩ => ⟨m + fib n, by show fib (n+1) + fib n = _; rw [h, Nat.succ_add]⟩
theorem step4 (a b : Nat) : (a+b+a+(a+b)) + b = 3*(a+b) := by
  rw [show 3 = 1+1+1 from rfl]; nr
/-- A `Nat` sequence with `u(n+2) + u(n) = 3 u(n+1)` satisfies the `Int` recurrence. -/
theorem nat_rec (u : Nat → Nat) (h : ∀ n, u (n+2) + u n = 3 * u (n+1)) (n : Nat) :
    Int.ofNat (u (n+2)) = (1+1+1) * Int.ofNat (u (n+1)) + -(Int.ofNat (u n)) := by
  apply addCancel (c := Int.ofNat (u n))
  rw [addA, nadd, add0]
  exact congrArg Int.ofNat (h n)
theorem T_fib (n : Nat) : (T n : Int) = Int.ofNat (fib (2*n+2)) := by
  rw [(seq_uniq (fun n => (T n : Int)) T_rec n).1,
    (seq_uniq (fun n => Int.ofNat (fib (2*n+2))) (nat_rec (fun n => fib (2*n+2)) (fun n => step4 (fib (2*n+3)) (fib (2*n+2)))) n).1]
  rfl
/-- **Wheel theorem for every rim length `n = k+3`**: `det L'(W_n) = L_{2n} - 2`. -/
theorem wheel (k : Nat) : det (k+3) (lapW k : Nat → Nat → Int) = Int.ofNat (lucas (2*(k+3))) - 2 := by
  have ⟨m, hm⟩ := fib_pos (2*(k+2)+1)
  have h := wheel_schur (R := Int) k
  rw [T_fib (k+2), show fib (2*(k+2)+2) = m+1 from hm] at h
  have h2 := int_cancel m _ _ h
  rw [h2, ← show fib (2*(k+2)+2) = m+1 from hm, ← T_fib (k+2)]
  have e : ∀ n, (1+1+1) * (T (n+1) : Int) + -(T n + T n) = Int.ofNat (lucas (2*(n+2))) := fun n => by
    rw [(seq_uniq (fun n => (1+1+1) * (T (n+1) : Int) + -(T n + T n)) (fun n => by
        show (1+1+1) * T (n+3) + -(T (n+2) + T (n+2)) = _
        rw [T_rec (n+1), T_rec n]
        generalize (T (n+1) : Int) = x
        generalize (T n : Int) = y
        generalize (1+1+1 : Int) = c
        cr) n).1,
      (seq_uniq (fun n => Int.ofNat (lucas (2*(n+2)))) (nat_rec (fun n => lucas (2*(n+2))) (fun n =>
        step4 (lucas (2*n+5)) (lucas (2*n+4)))) n).1]
    rfl
  rw [← e (k+1)]
  show _ = _ + -(1+1 : Int)
  refine Eq.trans ?_ (addA _ _ _).symm
  apply congrArg; rw [← negA]; apply congrArg
  generalize (T (k+1) : Int) = x
  rw [addA x 1 (1+x), ← addA 1 1 x, addC (1+1) x, addA x x]

/-! ## 7. Fully cleared Schur identity and the explicit `2+2` block -/
section Cleared
variable {R : Type} [CR R]
theorem det_scalecol (n q : Nat) (t : R) (M : Nat → Nat → R) (hq : q < n) :
    det n (upd M q (fun r => t * M r q)) = t * det n M := by
  have z : det n (upd M q (fun _ => (0:R))) = 0 := by
    have h2 := (det_congr (n := n) (M := upd M q (fun _ => (0:R)))
      (fun r c _ _ => by rw [mul0, add0])).trans
      (det_upd_lin n q (-1) M (fun _ => (0:R)) (fun _ => 0) hq)
    exact h2.trans (by rw [negMul, omul, addN])
  have z2 : det n (upd M q (fun r => M r q)) = det n M := det_congr (fun r c _ _ => by
    by_cases e : c = q
    · rw [e, upd_eq]
    · rw [upd_ne _ _ _ _ _ e])
  have h := det_upd_lin n q t M (fun _ => 0) (fun r => M r q) hq
  rw [z, z2, zadd] at h; rw [← h]
  exact det_congr (fun r c _ _ => by
    by_cases e : c = q
    · rw [e, upd_eq, upd_eq, zadd]
    · rw [upd_ne _ _ _ _ _ e, upd_ne _ _ _ _ _ e])
theorem det_scale (n k : Nat) (t : R) (M : Nat → Nat → R) : ∀ m, k + m ≤ n →
    det n (fun r c => if k ≤ c ∧ c < k+m then t * M r c else M r c) = pw t m * det n M
  | 0, _ => by
    show _ = 1 * _; rw [omul]
    exact det_congr (fun r c _ _ => ifn (fun h => Nat.lt_irrefl k (Nat.lt_of_le_of_lt h.1 h.2)))
  | m+1, hm => by
    show _ = pw t m * t * _
    rw [mulC (pw t m), mulA, ← det_scale n k t M m (Nat.le_of_succ_le hm), ← det_scalecol n (k+m) t _ hm]
    apply det_congr; intro r c _ _
    by_cases e : c = k+m
    · rw [e, upd_eq, ifp ⟨Nat.le_add_right k m, Nat.lt_succ_self _⟩, ifn (fun h => Nat.lt_irrefl _ h.2)]
    · rw [upd_ne _ _ _ _ _ e]
      by_cases h : k ≤ c ∧ c < k+m
      · rw [ifp h, ifp ⟨h.1, Nat.lt_succ_of_lt h.2⟩]
      · rw [ifn h, ifn (fun h2 => h ⟨h2.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2.2) e⟩)]
/-- **Cleared Schur identity**: `A G = t I` gives `t^m det M = det A * det (t D - C G B)`. -/
theorem schur_cleared (t : R) (k m : Nat) (M G : Nat → Nat → R) (h : InvS t k M G) :
    pw t m * det (k+m) M = det k M * det m (schurC t k M G) := by
  have lo : ∀ c, c < k → ¬ (k ≤ c ∧ c < k+m) := fun c hc h2 => Nat.lt_irrefl k (Nat.lt_of_le_of_lt h2.1 hc)
  have hi : ∀ c, c < m → (k ≤ k+c ∧ k+c < k+m) := fun c hc => ⟨Nat.le_add_right k c, Nat.add_lt_add_left hc k⟩
  have key : ∀ r c, sum k (fun p => -(mv k G (fun q => M q (k+c)) p) *
        (if k ≤ p ∧ p < k+m then t * M r p else M r p))
      = -(sum k (fun p => M r p * mv k G (fun q => M q (k+c)) p)) := fun r c => by
    rw [sum_neg]; exact sum_congr (fun p hp => by rw [ifn (lo p hp), negMul, mulC])
  rw [← det_scale (k+m) k t M m (Nat.le_refl _),
    schur_witness k m _ (fun p c => -(mv k G (fun q => M q (k+c)) p))]
  · congr 1
    · exact det_congr (fun r c _ hc => ifn (lo c hc))
    · apply det_congr; intro r c _ hc
      show (if _ then _ else _) + _ = _
      rw [ifp (hi c hc), key]; rfl
  · intro r c hr hc
    show (if _ then _ else _) + _ = _
    rw [ifp (hi c hc), key,
      show sum k (fun p => M r p * mv k G (fun q => M q (k+c)) p) = _ from
        inv_apply t k M G h (fun q => M q (k+c)) r hr, addN]
theorem det_two_by_two (M : Nat → Nat → R) : det 2 M = M 0 0 * M 1 1 + -(M 1 0 * M 0 1) := by
  show 0 + 1 * M 0 0 * (0 + 1 * M 1 1 * 1) + -1 * M 1 0 * (0 + 1 * M 0 1 * 1) = _
  rw [zadd, zadd, zadd, omul, omul, omul, mul1, mul1, negMul, omul, negMul]
def adj2 (M : Nat → Nat → R) : Nat → Nat → R
  | 0, 0 => M 1 1
  | 0, _+1 => -(M 0 1)
  | _+1, 0 => -(M 1 0)
  | _+1, _+1 => M 0 0
theorem adj2_inv (M : Nat → Nat → R) : InvS (det 2 M) 2 M (adj2 M) := by
  intro r c hr hc
  rw [det_two_by_two]
  match r, c, hr, hc with
  | 0, 0, _, _ =>
    rw [ifp rfl]; show 0 + M 0 0 * M 1 1 + M 0 1 * -(M 1 0) = _; rw [zadd, mulN, mulC (M 0 1)]
  | 0, 1, _, _ =>
    rw [ifn (fun h => snz 0 h.symm)]; show 0 + M 0 0 * -(M 0 1) + M 0 1 * M 0 0 = _
    rw [zadd, mulN, mulC (M 0 1), nadd]
  | 1, 0, _, _ =>
    rw [ifn (snz 0)]; show 0 + M 1 0 * M 1 1 + M 1 1 * -(M 1 0) = _
    rw [zadd, mulN, mulC (M 1 1), addN]
  | 1, 1, _, _ =>
    rw [ifp rfl]; show 0 + M 1 0 * -(M 0 1) + M 1 1 * M 0 0 = _; rw [zadd, mulN, addC, mulC (M 1 1)]
  | _+2, _, h, _ => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero _)
  | _, _+2, _, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero _)
theorem piv_inv (M : Nat → Nat → R) : InvS (M 0 0) 1 M (fun _ _ => 1) := by
  intro r c hr hc
  rw [Nat.le_antisymm (Nat.le_of_lt_succ hr) (Nat.zero_le r), Nat.le_antisymm (Nat.le_of_lt_succ hc) (Nat.zero_le c)]
  rw [ifp rfl]; show 0 + M 0 0 * 1 = _; rw [zadd, mul1]
/-- `2x2 = 1+1`, `3x3 = 1+2`, `3x3 = 2+1` and `4x4 = 2+2` blocks, no invertibility needed. -/
theorem schur_1_1 (M : Nat → Nat → R) :
    pw (M 0 0) 1 * det 2 M = det 1 M * det 1 (schurC (M 0 0) 1 M (fun _ _ => 1)) :=
  schur_cleared _ 1 1 M _ (piv_inv M)
theorem schur_1_2 (M : Nat → Nat → R) :
    pw (M 0 0) 2 * det 3 M = det 1 M * det 2 (schurC (M 0 0) 1 M (fun _ _ => 1)) :=
  schur_cleared _ 1 2 M _ (piv_inv M)
theorem schur_2_1 (M : Nat → Nat → R) :
    pw (det 2 M) 1 * det 3 M = det 2 M * det 1 (schurC (det 2 M) 2 M (adj2 M)) :=
  schur_cleared _ 2 1 M _ (adj2_inv M)
theorem schur_2_2 (M : Nat → Nat → R) :
    pw (det 2 M) 2 * det 4 M = det 2 M * det 2 (schurC (det 2 M) 2 M (adj2 M)) :=
  schur_cleared _ 2 2 M _ (adj2_inv M)
end Cleared

/-! ## 8. The explicit matrices are graph Laplacians; `Int` headlines -/
section Graphs
variable {R : Type} [CR R]
/-- Laplacian `D - A` of an `n`-vertex graph with adjacency `A`. -/
def lapAdj (n : Nat) (A : Nat → Nat → R) : Nat → Nat → R :=
  fun i j => if i = j then sum n (fun k => A i k) else -(A i j)
theorem lapK_is_laplacian (n i j : Nat) (hi : i < n) :
    (lapK n i j : R) = lapAdj n (fun i j => if i = j then 0 else 1) i j := by
  unfold lapK lapAdj
  by_cases h : i = j
  · rw [ifp h, ifp h]
    have e : ∀ k, (if i = k then (0:R) else 1) = 1 + -(if i = k then 1 else 0) := fun k => by
      by_cases h2 : i = k
      · rw [ifp h2, ifp h2, addN]
      · rw [ifn h2, ifn h2, neg0, add0]
    rw [sum_congr (fun k _ => e k), sum_add, sum_const, omul, ← sum_neg, sum_delta _ n i hi]
  · rw [ifn h, ifn h]; show -1 = -(if i = j then 0 else 1); rw [ifn h]
theorem lapB_is_laplacian (a b i j : Nat) : (lapB a b i j : R) = lapAdj (a+b) (adjB a) i j := by
  unfold lapB lapAdj
  by_cases h : i = j
  · rw [ifp h, ifp h, sum_split]
    have hlo : ∀ k, ¬ (a+k < a) := fun k h =>
      Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right a k) h)
    unfold adjB
    by_cases h1 : i < a
    · rw [ifp h1, sum_zero (fun c hc => by rw [ifp h1, ifp hc]), zadd,
        sum_congr (g := fun _ => 1) (fun c _ => by rw [ifp h1, ifn (hlo c)]), sum_const, omul]
    · rw [ifn h1, sum_zero (n := b) (fun c _ => by rw [ifn h1, ifn (hlo c)]), add0,
        sum_congr (g := fun _ => 1) (fun c hc => by rw [ifn h1, ifp hc]), sum_const, omul]
  · rw [ifn h, ifn h]
end Graphs
theorem nc_int : ∀ n, (nc n : Int) = Int.ofNat n
  | 0 => rfl
  | n+1 => by show nc n + 1 = _; rw [nc_int n]; rfl
theorem pw_int (a : Nat) : ∀ n, pw (Int.ofNat a) n = Int.ofNat (a^n)
  | 0 => rfl
  | n+1 => by show pw _ n * _ = _; rw [pw_int a n]; rfl
/-- `det L'(K_n) = n^(n-2)` in `Int`, all `n = k+2`. -/
theorem cayley_int (k : Nat) : det (k+1) (lapK (k+2) : Nat → Nat → Int) = Int.ofNat ((k+2)^k) := by
  rw [cayley, nc_int, pw_int]
/-- `det L'(K_{a,b}) = b^(a-1) a^(b-1)` in `Int`, all `a = p+1`, `b = q+1`. -/
theorem bipartite_int (p q : Nat) : det (p+1+q) (lapB (p+1) (q+1) : Nat → Nat → Int) =
    Int.ofNat ((q+1)^p * (p+1)^q) := by
  rw [bipartite, nc_int, nc_int, pw_int, pw_int]; rfl

/-! ## 9. Kernel certificates -/
def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x::_, 0 => x
  | _::l, n+1 => nth d l n
def tab (l : List (List Int)) : Nat → Nat → Int := fun i j => nth 0 (nth [] l i) j
/-- Oriented incidence matrix of an edge list. -/
def inc (E : List (Nat × Nat)) : Nat → Nat → Int := fun e a =>
  (if (nth (0,0) E e).1 = a then 1 else 0) + -(if (nth (0,0) E e).2 = a then 1 else 0)
/-- Unweighted Laplacian `Bᵀ B`; its leading `(n-1)` block is the reduced Laplacian. -/
def lapE (E : List (Nat × Nat)) : Nat → Nat → Int := wlap E.length (fun _ => 1) (inc E)
def rows (n : Nat) (M : Nat → Nat → Int) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => M i j))
/-- Structural binary long division (core `Nat.div` is not axiom-free); quotients below `2^b`. -/
def ndiv (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | b+1, r => if d * 2^b ≤ r then 2^b + ndiv d b (r - d * 2^b) else ndiv d b r
def zdiv (x y : Int) : Int := match x with
  | Int.ofNat a => Int.ofNat (ndiv y.toNat 32 a)
  | Int.negSucc a => -(Int.ofNat (ndiv y.toNat 32 (a+1)))
/-- One Bareiss row update: `(x p - h y) / prev`, an exact division. -/
def brow (p prev h : Int) : List Int → List Int → List Int
  | x::t, y::tk => zdiv (x*p + -(h*y)) prev :: brow p prev h t tk
  | [], _ => []
  | _::_, [] => []
def bstep (p prev : Int) (tk : List Int) : List Int → List Int
  | [] => []
  | h::t => brow p prev h t tk
/-- Fraction-free Bareiss elimination without pivoting (nonzero leading minors). -/
def bareiss : Nat → Int → List (List Int) → Int
  | 0, prev, _ => prev
  | n+1, prev, m => match m with
    | (p::tk)::rs => if p = 0 then 0 else bareiss n p (rs.map (bstep p prev tk))
    | [] => prev
    | []::_ => prev
def bdet (n : Nat) (M : Nat → Nat → Int) : Int := bareiss n 1 (rows n M)
def ico : List (Nat × Nat) := [(10,0), (11,5), (0,1), (5,6), (0,5), (0,6), (10,1), (11,6),
  (1,2), (6,7), (1,6), (1,7), (10,2), (11,7), (2,3), (7,8), (2,7), (2,8), (10,3), (11,8), (3,4),
  (8,9), (3,8), (3,9), (10,4), (11,9), (4,0), (9,5), (4,9), (4,5)]
def dod : List (Nat × Nat) := [(0,1), (0,5), (5,10), (6,10), (10,15), (15,16), (1,2), (1,6),
  (6,11), (7,11), (11,16), (16,17), (2,3), (2,7), (7,12), (8,12), (12,17), (17,18), (3,4),
  (3,8), (8,13), (9,13), (13,18), (18,19), (4,0), (4,9), (9,14), (5,14), (14,19), (19,15)]
def tetraE : List (Nat × Nat) := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
def tetraG : Nat → Nat → Int := tab [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
def cubeE : List (Nat × Nat) := [(0,1), (0,2), (0,4), (1,3), (1,5), (2,3), (2,6), (3,7), (4,5),
  (4,6), (5,7), (6,7)]
def cubeG : Nat → Nat → Int := tab [[20, 12, 12, 8, 12, 8, 8], [12, 18, 9, 9, 9, 9, 6], [12, 9,
  18, 9, 9, 6, 9], [8, 9, 9, 14, 6, 5, 5], [12, 9, 9, 6, 18, 9, 9], [8, 9, 6, 5, 9, 14, 5], [8,
  6, 9, 5, 9, 5, 14]]
def octaE : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,5),
  (3,4), (3,5), (4,5)]
def octaG : Nat → Nat → Int := tab [[12, 6, 6, 6, 6], [6, 10, 5, 5, 4], [6, 5, 10, 4, 5], [6, 5,
  4, 10, 5], [6, 4, 5, 5, 10]]

def tetraL : Nat → Nat → Int := tab (rows 3 (lapE tetraE))
theorem tetra_tab : ∀ r, r < 3 → ∀ c, c < 3 → lapE tetraE r c = tetraL r c := by decide +kernel
/-- Tetrahedron: `16` spanning trees. -/
theorem tetra_trees : det 3 (lapE tetraE) = 16 := by
  rw [det_congr (fun r c hr hc => tetra_tab r hr c hc)]; decide +kernel
theorem tetra_inv : InvS 4 3 (lapE tetraE) tetraG := fun r c hr hc =>
  (show ∀ r, r < 3 → ∀ c, c < 3 → sum 3 (fun p => lapE tetraE r p * tetraG p c) = if r = c then 4 else 0
    by decide +kernel) r hr c hc
/-- Every edge has `R_eff = 2/4`. -/
theorem tetra_reff : ∀ e, e < 6 → reff 3 tetraG (inc tetraE e) = 2 := by decide +kernel
/-- Foster sum `6 * 2/4 = 3`, from the general theorem. -/
theorem tetra_foster : sum 6 (fun e => 1 * reff 3 tetraG (inc tetraE e)) = 4 * nc 3 :=
  foster 4 6 3 (fun _ => 1) (inc tetraE) tetraG tetra_inv

def cubeL : Nat → Nat → Int := tab (rows 7 (lapE cubeE))
theorem cube_tab : ∀ r, r < 7 → ∀ c, c < 7 → lapE cubeE r c = cubeL r c := by decide +kernel
/-- Cube: `384` spanning trees. -/
theorem cube_trees : det 7 (lapE cubeE) = 384 := by
  rw [det_congr (fun r c hr hc => cube_tab r hr c hc)]; decide +kernel
theorem cube_inv : InvS 24 7 (lapE cubeE) cubeG := fun r c hr hc =>
  (show ∀ r, r < 7 → ∀ c, c < 7 → sum 7 (fun p => lapE cubeE r p * cubeG p c) = if r = c then 24 else 0
    by decide +kernel) r hr c hc
/-- Every edge has `R_eff = 14/24`. -/
theorem cube_reff : ∀ e, e < 12 → reff 7 cubeG (inc cubeE e) = 14 := by decide +kernel
/-- Foster sum `12 * 14/24 = 7`, from the general theorem. -/
theorem cube_foster : sum 12 (fun e => 1 * reff 7 cubeG (inc cubeE e)) = 24 * nc 7 :=
  foster 24 12 7 (fun _ => 1) (inc cubeE) cubeG cube_inv

def octaL : Nat → Nat → Int := tab (rows 5 (lapE octaE))
theorem octa_tab : ∀ r, r < 5 → ∀ c, c < 5 → lapE octaE r c = octaL r c := by decide +kernel
/-- Octahedron: `384` spanning trees. -/
theorem octa_trees : det 5 (lapE octaE) = 384 := by
  rw [det_congr (fun r c hr hc => octa_tab r hr c hc)]; decide +kernel
theorem octa_inv : InvS 24 5 (lapE octaE) octaG := fun r c hr hc =>
  (show ∀ r, r < 5 → ∀ c, c < 5 → sum 5 (fun p => lapE octaE r p * octaG p c) = if r = c then 24 else 0
    by decide +kernel) r hr c hc
/-- Every edge has `R_eff = 10/24`. -/
theorem octa_reff : ∀ e, e < 12 → reff 5 octaG (inc octaE e) = 10 := by decide +kernel
/-- Foster sum `12 * 10/24 = 5`, from the general theorem. -/
theorem octa_foster : sum 12 (fun e => 1 * reff 5 octaG (inc octaE e)) = 24 * nc 5 :=
  foster 24 12 5 (fun _ => 1) (inc octaE) octaG octa_inv

/-- Bareiss agrees with the Laplace determinant on `K_2..K_6` and the small Platonic solids. -/
theorem bareiss_agrees :
    bdet 1 (lapK 2) = 1 ∧ bdet 2 (lapK 3) = 3 ∧ bdet 3 (lapK 4) = 16 ∧ bdet 4 (lapK 5) = 125 ∧
    bdet 5 (lapK 6) = 1296 ∧ bdet 3 (lapE tetraE) = 16 ∧ bdet 7 (lapE cubeE) = 384 ∧
    bdet 5 (lapE octaE) = 384 := by decide +kernel
/-- Bareiss values (evaluation of `bdet`, not of `det`) for the two large solids. -/
theorem bareiss_large : bdet 11 (lapE ico) = 5184000 ∧ bdet 19 (lapE dod) = 5184000 := by decide +kernel
theorem complete_small : det 1 (lapK 2) = (1:Int) ∧ det 2 (lapK 3) = (3:Int) ∧ det 3 (lapK 4) = (16:Int) ∧
    det 4 (lapK 5) = (125:Int) ∧ det 5 (lapK 6) = (1296:Int) :=
  ⟨cayley_int 0, cayley_int 1, cayley_int 2, cayley_int 3, cayley_int 4⟩
theorem wheel_small : det 3 (lapW 0) = (16:Int) ∧ det 4 (lapW 1) = (45:Int) ∧ det 5 (lapW 2) = (121:Int) ∧
    det 6 (lapW 3) = (320:Int) := ⟨wheel 0, wheel 1, wheel 2, wheel 3⟩
/-- `R_eff(e) = 2/n` on `K_n`: `G = I + J` satisfies `L' G = n I`, for every `n = k+2`. -/
theorem complete_inv {R : Type} [CR R] (k : Nat) :
    InvS (nc (k+2) : R) (k+1) (lapK (k+2)) (fun i j => (if i = j then 1 else 0) + 1) := by
  intro r c hr hc
  have hM : ∀ p, (lapK (k+2) r p : R) = (if r = p then nc (k+2) else 0) + -1 := fun p => by
    unfold lapK
    by_cases h : r = p
    · rw [ifp h, ifp h]
    · rw [ifn h, ifn h, zadd]
  have e : ∀ p, (lapK (k+2) r p : R) * ((if p = c then 1 else 0) + 1) =
      (if r = p then nc (k+2) else 0) * ((if p = c then 1 else 0) + 1) +
      (-(if c = p then 1 else 0) + -1) := fun p => by
    rw [hM, Dmul]; apply congrArg; rw [negMul, omul, negA]
    by_cases h : p = c
    · rw [ifp h, ifp h.symm]
    · rw [ifn h, ifn (fun e => h e.symm)]
  rw [sum_congr (fun p _ => e p), sum_add, sum_pickt (nc (k+2)) (fun p => (if p = c then 1 else 0) + 1) _ r hr,
    sum_add, ← sum_neg, sum_delta _ _ c hc, sum_const, negMul, omul, ← negA, mulD, mul1]
  show _ + nc (k+2) + -(1 + nc (k+1)) = _
  rw [addC 1 (nc (k+1))]; show _ + nc (k+2) + -(nc (k+2)) = _
  rw [addA, addN, add0]
  by_cases h : r = c
  · rw [ifp h, ifp h, mul1]
  · rw [ifn h, ifn h, mul0]

end KSF

/-! ## 10. Axiom audit -/
/-- info: 'KSF.schur_witness' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.schur_witness
/-- info: 'KSF.schur_det' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.schur_det
/-- info: 'KSF.schur_cleared' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.schur_cleared
/-- info: 'KSF.schur_1_1' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.schur_1_1
/-- info: 'KSF.schur_1_2' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.schur_1_2
/-- info: 'KSF.schur_2_1' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.schur_2_1
/-- info: 'KSF.schur_2_2' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.schur_2_2
/-- info: 'KSF.haynsworth_congruence' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.haynsworth_congruence
/-- info: 'KSF.kron_symm' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.kron_symm
/-- info: 'KSF.kron_row_sum' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.kron_row_sum
/-- info: 'KSF.kron_psd' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.kron_psd
/-- info: 'KSF.det_eqcol' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.det_eqcol
/-- info: 'KSF.det_lin' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.det_lin
/-- info: 'KSF.det_rank_one' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.det_rank_one
/-- info: 'KSF.cayley' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.cayley
/-- info: 'KSF.cayley_int' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.cayley_int
/-- info: 'KSF.lapK_is_laplacian' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.lapK_is_laplacian
/-- info: 'KSF.complete_small' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.complete_small
/-- info: 'KSF.complete_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.complete_inv
/-- info: 'KSF.bipartite' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.bipartite
/-- info: 'KSF.bipartite_int' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.bipartite_int
/-- info: 'KSF.lapB_is_laplacian' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.lapB_is_laplacian
/-- info: 'KSF.tri_rec' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.tri_rec
/-- info: 'KSF.T_fib' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.T_fib
/-- info: 'KSF.wheel_schur' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.wheel_schur
/-- info: 'KSF.wheel' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.wheel
/-- info: 'KSF.wheel_small' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.wheel_small
/-- info: 'KSF.trace_cyclic' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.trace_cyclic
/-- info: 'KSF.foster' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.foster
/-- info: 'KSF.foster_unit' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.foster_unit
/-- info: 'KSF.sherman_morrison' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.sherman_morrison
/-- info: 'KSF.reff_update' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.reff_update
/-- info: 'KSF.rayleigh' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.rayleigh
/-- info: 'KSF.rayleigh_denominator' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.rayleigh_denominator
/-- info: 'KSF.wlap_psd' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.wlap_psd
/-- info: 'KSF.reff_nn' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.reff_nn
/-- info: 'KSF.tetra_trees' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.tetra_trees
/-- info: 'KSF.tetra_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.tetra_inv
/-- info: 'KSF.tetra_reff' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.tetra_reff
/-- info: 'KSF.tetra_foster' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.tetra_foster
/-- info: 'KSF.cube_trees' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.cube_trees
/-- info: 'KSF.cube_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.cube_inv
/-- info: 'KSF.cube_reff' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.cube_reff
/-- info: 'KSF.cube_foster' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.cube_foster
/-- info: 'KSF.octa_trees' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.octa_trees
/-- info: 'KSF.octa_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.octa_inv
/-- info: 'KSF.octa_reff' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.octa_reff
/-- info: 'KSF.octa_foster' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.octa_foster
/-- info: 'KSF.bareiss_agrees' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.bareiss_agrees
/-- info: 'KSF.bareiss_large' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.bareiss_large
/-- info: 'KSF.instOCRInt' does not depend on any axioms -/
#guard_msgs in #print axioms KSF.instOCRInt
