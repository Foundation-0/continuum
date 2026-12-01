/-
SchurSteklov/PolyIdentity.lean
Part A1: Universal all-even-N algebraic identities for the odd-harmonic ring A_{2M}
and its bipartite Schur complement S_{2M} = A_{2M} / Odd.

Pure Init Lean 4.36.0 ([propext, Quot.sound] only — zero Mathlib, zero Classical.choice).
-/

namespace SchurSteklov.PolyIdentity

/-- Minimal commutative ring bundle (no typeclasses/instances). -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

def rsub {R : Type} (C : CRing R) (a b : R) : R := C.add a (C.neg b)

def ofNat {R : Type} (C : CRing R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (ofNat C n) C.one

def ofInt {R : Type} (C : CRing R) : Int → R
  | Int.ofNat n => ofNat C n
  | Int.negSucc n => C.neg (ofNat C (n + 1))

def rpow {R : Type} (C : CRing R) (x : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul (rpow C x n) x

def rsum {R : Type} (C : CRing R) : Nat → (Nat → R) → R
  | 0, _ => C.zero
  | n + 1, f => C.add (rsum C n f) (f n)

/-! ### Basic CRing lemmas -/

theorem add_zero {R : Type} (C : CRing R) (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

theorem mul_one {R : Type} (C : CRing R) (a : R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

theorem right_distrib {R : Type} (C : CRing R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

theorem neg_add {R : Type} (C : CRing R) (a : R) : C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg]

theorem add_left_cancel {R : Type} (C : CRing R) (a b c : R)
    (h : C.add a b = C.add a c) : b = c := by
  have h1 : C.add (C.neg a) (C.add a b) = C.add (C.neg a) (C.add a c) :=
    congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, neg_add, C.zero_add, C.zero_add] at h1
  exact h1

theorem add_four {R : Type} (C : CRing R) (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc, ← C.add_assoc]

theorem mul_zero {R : Type} (C : CRing R) (a : R) : C.mul a C.zero = C.zero := by
  have h : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
    rw [← C.left_distrib, C.zero_add, add_zero]
  exact add_left_cancel C (C.mul a C.zero) (C.mul a C.zero) C.zero h

theorem zero_mul {R : Type} (C : CRing R) (a : R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, mul_zero]

theorem neg_unique {R : Type} (C : CRing R) (a b : R) (h : C.add a b = C.zero) :
    b = C.neg a := by
  have h1 : C.add a b = C.add a (C.neg a) := by rw [h, C.add_neg]
  exact add_left_cancel C a b (C.neg a) h1

theorem neg_zero {R : Type} (C : CRing R) : C.neg C.zero = C.zero :=
  (neg_unique C C.zero C.zero (C.zero_add C.zero)).symm

theorem neg_neg {R : Type} (C : CRing R) (a : R) : C.neg (C.neg a) = a :=
  (neg_unique C (C.neg a) a (neg_add C a)).symm

theorem neg_add_distrib {R : Type} (C : CRing R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm
  apply neg_unique
  rw [C.add_assoc, ← C.add_assoc b (C.neg a) (C.neg b), C.add_comm b (C.neg a),
      C.add_assoc, C.add_neg, add_zero, C.add_neg]

theorem mul_neg {R : Type} (C : CRing R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply neg_unique
  rw [← C.left_distrib, C.add_neg, mul_zero]

theorem neg_mul {R : Type} (C : CRing R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, mul_neg, C.mul_comm]

theorem mul_rsub {R : Type} (C : CRing R) (a b c : R) :
    C.mul a (rsub C b c) = rsub C (C.mul a b) (C.mul a c) := by
  simp only [rsub]
  rw [C.left_distrib, mul_neg]

theorem rsub_mul {R : Type} (C : CRing R) (a b c : R) :
    C.mul (rsub C a b) c = rsub C (C.mul a c) (C.mul b c) := by
  simp only [rsub]
  rw [right_distrib, neg_mul]

theorem ofNat_add {R : Type} (C : CRing R) (m n : Nat) :
    ofNat C (m + n) = C.add (ofNat C m) (ofNat C n) := by
  induction n with
  | zero => rw [Nat.add_zero]; simp only [ofNat, add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, C.add_assoc]

theorem ofNat_mul {R : Type} (C : CRing R) (m n : Nat) :
    ofNat C (m * n) = C.mul (ofNat C m) (ofNat C n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; simp only [ofNat, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat, C.left_distrib, mul_one]

theorem ofInt_zero {R : Type} (C : CRing R) : ofInt C 0 = C.zero := rfl

theorem ofInt_one {R : Type} (C : CRing R) : ofInt C 1 = C.one := by
  show C.add C.zero C.one = C.one
  exact C.zero_add C.one

theorem ofInt_add {R : Type} (C : CRing R) (a b : Int) :
    ofInt C (a + b) = C.add (ofInt C a) (ofInt C b) := by
  have hsub : ∀ p q : Nat,
      ofInt C (Int.subNatNat p q) = C.add (ofNat C p) (C.neg (ofNat C q)) := by
    intro p q
    unfold Int.subNatNat
    cases hq : q - p with
    | zero =>
      have hle : q ≤ p := Nat.le_of_sub_eq_zero hq
      have hp : p = (p - q) + q := (Nat.sub_add_cancel hle).symm
      simp only [ofInt]
      conv => rhs; rw [hp, ofNat_add, C.add_assoc, C.add_neg, add_zero]
    | succ k =>
      have hqeq : q = (k + 1) + p := by omega
      simp only [ofInt]
      conv => rhs; rw [hqeq, ofNat_add, neg_add_distrib, C.add_comm (C.neg (ofNat C (k + 1))),
                       ← C.add_assoc, C.add_neg, C.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show ofInt C (Int.ofNat (m + n)) = C.add (ofNat C m) (ofNat C n)
      simp only [ofInt, ofNat_add]
    | negSucc n =>
      exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hcomm : Int.negSucc m + Int.ofNat n = Int.ofNat n + Int.negSucc m := Int.add_comm _ _
      rw [hcomm, C.add_comm]
      exact hsub n (m + 1)
    | negSucc n =>
      have hsum : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [hsum]
      simp only [ofInt]
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hnat, ofNat_add, neg_add_distrib]

theorem ofInt_neg {R : Type} (C : CRing R) (a : Int) :
    ofInt C (-a) = C.neg (ofInt C a) := by
  apply neg_unique
  rw [← ofInt_add, Int.add_right_neg]
  rfl

theorem ofInt_sub {R : Type} (C : CRing R) (a b : Int) :
    ofInt C (a - b) = rsub C (ofInt C a) (ofInt C b) := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg]
  rfl

theorem ofInt_mul {R : Type} (C : CRing R) (a b : Int) :
    ofInt C (a * b) = C.mul (ofInt C a) (ofInt C b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show ofNat C (m * n) = C.mul (ofNat C m) (ofNat C n)
      exact ofNat_mul C m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.ofNat m * (-(Int.ofNat (n + 1))) = -(Int.ofNat (m * (n + 1)))
        rw [Int.mul_neg]
        rfl
      rw [h, ofInt_neg]
      simp only [ofInt, ofNat_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show (-(Int.ofNat (m + 1))) * Int.ofNat n = -(Int.ofNat ((m + 1) * n))
        rw [Int.neg_mul]
        rfl
      rw [h, ofInt_neg]
      simp only [ofInt, ofNat_mul, neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        show (-(Int.ofNat (m + 1))) * (-(Int.ofNat (n + 1))) = Int.ofNat ((m + 1) * (n + 1))
        rw [Int.neg_mul_neg]
        rfl
      rw [h]
      simp only [ofInt, ofNat_mul, neg_mul, mul_neg, neg_neg]

theorem rpow_add {R : Type} (C : CRing R) (x : R) (a b : Nat) :
    rpow C x (a + b) = C.mul (rpow C x a) (rpow C x b) := by
  induction b with
  | zero => rw [Nat.add_zero]; simp only [rpow, mul_one]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [rpow]
    rw [ih, C.mul_assoc]

theorem rpow_mul {R : Type} (C : CRing R) (x : R) (a b : Nat) :
    rpow C x (a * b) = rpow C (rpow C x a) b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow]

theorem mul_rpow {R : Type} (C : CRing R) (x y : R) (n : Nat) :
    rpow C (C.mul x y) n = C.mul (rpow C x n) (rpow C y n) := by
  induction n with
  | zero => simp only [rpow, C.one_mul]
  | succ n ih =>
    simp only [rpow]
    rw [ih, C.mul_assoc, ← C.mul_assoc (rpow C y n) x y, C.mul_comm (rpow C y n) x,
        C.mul_assoc, ← C.mul_assoc (rpow C x n) x _]

theorem rpow_one_base {R : Type} (C : CRing R) (n : Nat) : rpow C C.one n = C.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rpow, ih, C.one_mul]

theorem rsum_add {R : Type} (C : CRing R) (n : Nat) (f g : Nat → R) :
    rsum C n (fun i => C.add (f i) (g i)) = C.add (rsum C n f) (rsum C n g) := by
  induction n with
  | zero => simp only [rsum, C.zero_add]
  | succ n ih =>
    simp only [rsum]
    rw [ih, add_four]

theorem rsum_mul_left {R : Type} (C : CRing R) (n : Nat) (c : R) (f : Nat → R) :
    C.mul c (rsum C n f) = rsum C n (fun i => C.mul c (f i)) := by
  induction n with
  | zero => simp only [rsum, mul_zero]
  | succ n ih =>
    simp only [rsum]
    rw [C.left_distrib, ih]

theorem rsum_mul_right {R : Type} (C : CRing R) (n : Nat) (f : Nat → R) (c : R) :
    C.mul (rsum C n f) c = rsum C n (fun i => C.mul (f i) c) := by
  induction n with
  | zero => simp only [rsum, zero_mul]
  | succ n ih =>
    simp only [rsum]
    rw [right_distrib, ih]

theorem rsum_zero {R : Type} (C : CRing R) (n : Nat) (f : Nat → R)
    (hf : ∀ i, i < n → f i = C.zero) : rsum C n f = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rsum]
    rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf n (Nat.lt_succ_self n), C.zero_add]

theorem rsum_const {R : Type} (C : CRing R) (n : Nat) (c : R) :
    rsum C n (fun _ => c) = C.mul (ofNat C n) c := by
  induction n with
  | zero => simp only [rsum, ofNat, zero_mul]
  | succ n ih =>
    simp only [rsum, ofNat]
    rw [ih, right_distrib, C.one_mul]

theorem rsum_congr {R : Type} (C : CRing R) (n : Nat) (f g : Nat → R)
    (h : ∀ i, i < n → f i = g i) : rsum C n f = rsum C n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rsum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem rsum_swap {R : Type} (C : CRing R) (m n : Nat) (f : Nat → Nat → R) :
    rsum C m (fun i => rsum C n (fun j => f i j)) =
    rsum C n (fun j => rsum C m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [rsum]
    symm
    exact rsum_zero C n _ (fun _ _ => rfl)
  | succ m ih =>
    simp only [rsum]
    rw [ih, ← rsum_add]

/-! ### Geometric and weighted geometric sums in any CRing -/

/-- Geometric sum G(M, x) = sum_{m=0}^{M-1} x^m. -/
def geomSum {R : Type} (C : CRing R) (M : Nat) (x : R) : R :=
  rsum C M (fun m => rpow C x m)

/-- Odd-ring residual polynomial H(M, x) = sum_{m=0}^{M-1} (M - 2m) x^m. -/
def oddRingPoly {R : Type} (C : CRing R) (M : Nat) (x : R) : R :=
  rsum C M (fun m => C.mul (ofInt C ((M : Int) - 2 * (m : Int))) (rpow C x m))

/-- Linear-weighted sum J(M, x) = sum_{m=0}^{M-1} m x^m. -/
def linGeomSum {R : Type} (C : CRing R) (M : Nat) (x : R) : R :=
  rsum C M (fun m => C.mul (ofNat C m) (rpow C x m))

/-- Quadratic Schur spectral polynomial K(M, x) = sum_{m=0}^{M-1} m (M - m) x^m. -/
def schurPoly {R : Type} (C : CRing R) (M : Nat) (x : R) : R :=
  rsum C M (fun m => C.mul (ofNat C (m * (M - m))) (rpow C x m))

/-- Universal geometric telescoping identity: (1 - x) * G(M, x) = 1 - x^M. -/
theorem geom_sum_mul {R : Type} (C : CRing R) (M : Nat) (x : R) :
    C.mul (rsub C C.one x) (geomSum C M x) = rsub C C.one (rpow C x M) := by
  induction M with
  | zero =>
    simp only [geomSum, rsum, rpow, rsub, mul_zero, C.add_neg]
  | succ M ih =>
    simp only [geomSum, rsum] at ih ⊢
    rw [C.left_distrib, ih]
    simp only [rsub, rpow]
    rw [right_distrib, C.one_mul, neg_mul, C.mul_comm x (rpow C x M)]
    rw [C.add_assoc, ← C.add_assoc (C.neg (rpow C x M)) (rpow C x M) _,
        neg_add, C.zero_add]

/-- Universal linear-weighted geometric identity:
    (1 - x) * J(M, x) = x * G(M, x) - M * x^M. -/
theorem lin_geom_sum_mul {R : Type} (C : CRing R) (M : Nat) (x : R) :
    C.mul (rsub C C.one x) (linGeomSum C M x) =
      rsub C (C.mul x (geomSum C M x)) (C.mul (ofNat C M) (rpow C x M)) := by
  induction M with
  | zero =>
    simp only [linGeomSum, geomSum, rsum, ofNat, rsub, mul_zero, zero_mul, neg_zero, C.zero_add]
  | succ M ih =>
    simp only [linGeomSum, geomSum, rsum] at ih ⊢
    rw [C.left_distrib, ih, C.left_distrib]
    simp only [rsub, ofNat, rpow]
    rw [right_distrib C C.one (C.neg x), C.one_mul, neg_mul]
    rw [right_distrib C (ofNat C M) C.one, C.one_mul, neg_add_distrib]
    have hmul : C.mul x (C.mul (ofNat C M) (rpow C x M)) =
        C.mul (ofNat C M) (C.mul (rpow C x M) x) := by
      rw [← C.mul_assoc, C.mul_comm x (ofNat C M), C.mul_assoc, C.mul_comm x (rpow C x M)]
    rw [hmul]
    have hL : C.add (C.add (C.mul x (rsum C M (fun m => rpow C x m)))
                           (C.neg (C.mul (ofNat C M) (rpow C x M))))
                    (C.add (C.mul (ofNat C M) (rpow C x M))
                           (C.neg (C.mul (ofNat C M) (C.mul (rpow C x M) x)))) =
              C.add (C.mul x (rsum C M (fun m => rpow C x m)))
                    (C.neg (C.mul (ofNat C M) (C.mul (rpow C x M) x))) := by
      rw [C.add_assoc, ← C.add_assoc (C.neg (C.mul (ofNat C M) (rpow C x M))),
          neg_add, C.zero_add]
    have hR : C.add (C.add (C.mul x (rsum C M (fun m => rpow C x m))) (C.mul x (rpow C x M)))
                    (C.add (C.neg (C.mul (ofNat C M) (C.mul (rpow C x M) x)))
                           (C.neg (C.mul (rpow C x M) x))) =
              C.add (C.mul x (rsum C M (fun m => rpow C x m)))
                    (C.neg (C.mul (ofNat C M) (C.mul (rpow C x M) x))) := by
      rw [C.mul_comm x (rpow C x M)]
      rw [C.add_assoc, C.add_comm (C.neg (C.mul (ofNat C M) (C.mul (rpow C x M) x)))
                                  (C.neg (C.mul (rpow C x M) x)),
          ← C.add_assoc (C.mul (rpow C x M) x), C.add_neg, C.zero_add]
    rw [hL, hR]

/-! ### Exact 5-monomial basis normalizer in any CRing -/

/-- Int forms a CRing. -/
def intCRing : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Evaluate a0 + a1*x + xM*(b0 + b1*x + b2*x^2) in any CRing. -/
def evalPoly5 {R : Type} (C : CRing R) (x xM : R)
    (a0 a1 b0 b1 b2 : Int) : R :=
  C.add (C.add (ofInt C a0) (C.mul (ofInt C a1) x))
        (C.mul xM (C.add (C.add (ofInt C b0) (C.mul (ofInt C b1) x))
                         (C.mul (ofInt C b2) (C.mul x x))))

theorem evalPoly5_add {R : Type} (C : CRing R) (x xM : R)
    (a0 a1 b0 b1 b2 c0 c1 d0 d1 d2 : Int) :
    C.add (evalPoly5 C x xM a0 a1 b0 b1 b2) (evalPoly5 C x xM c0 c1 d0 d1 d2) =
    evalPoly5 C x xM (a0 + c0) (a1 + c1) (b0 + d0) (b1 + d1) (b2 + d2) := by
  simp only [evalPoly5, ofInt_add]
  rw [add_four]
  have hL : C.add (C.add (ofInt C a0) (C.mul (ofInt C a1) x))
                  (C.add (ofInt C c0) (C.mul (ofInt C c1) x)) =
            C.add (C.add (ofInt C a0) (ofInt C c0))
                  (C.mul (C.add (ofInt C a1) (ofInt C c1)) x) := by
    rw [add_four, right_distrib]
  have hR : C.add (C.mul xM (C.add (C.add (ofInt C b0) (C.mul (ofInt C b1) x))
                                   (C.mul (ofInt C b2) (C.mul x x))))
                  (C.mul xM (C.add (C.add (ofInt C d0) (C.mul (ofInt C d1) x))
                                   (C.mul (ofInt C d2) (C.mul x x)))) =
            C.mul xM (C.add (C.add (C.add (ofInt C b0) (ofInt C d0))
                                   (C.mul (C.add (ofInt C b1) (ofInt C d1)) x))
                            (C.mul (C.add (ofInt C b2) (ofInt C d2)) (C.mul x x))) := by
    rw [← C.left_distrib xM]
    apply congrArg (C.mul xM)
    rw [add_four]
    have hR1 : C.add (C.add (ofInt C b0) (C.mul (ofInt C b1) x))
                     (C.add (ofInt C d0) (C.mul (ofInt C d1) x)) =
               C.add (C.add (ofInt C b0) (ofInt C d0))
                     (C.mul (C.add (ofInt C b1) (ofInt C d1)) x) := by
      rw [add_four, right_distrib]
    rw [hR1, ← right_distrib]
  rw [hL, hR]

theorem evalPoly5_shift {R : Type} (C : CRing R) (x xM : R) (a0 a1 b1 b2 : Int) :
    evalPoly5 C x xM a0 a1 0 b1 b2 = evalPoly5 C x (C.mul xM x) a0 a1 b1 b2 0 := by
  simp only [evalPoly5]
  rw [ofInt_zero, C.zero_add, zero_mul, add_zero]
  apply congrArg (C.add _)
  rw [C.left_distrib xM, C.left_distrib (C.mul xM x)]
  have h1 : C.mul xM (C.mul (ofInt C b1) x) = C.mul (C.mul xM x) (ofInt C b1) := by
    rw [C.mul_comm (ofInt C b1) x, ← C.mul_assoc]
  have h2 : C.mul xM (C.mul (ofInt C b2) (C.mul x x)) =
      C.mul (C.mul xM x) (C.mul (ofInt C b2) x) := by
    calc C.mul xM (C.mul (ofInt C b2) (C.mul x x))
        = C.mul xM (C.mul (C.mul (ofInt C b2) x) x) := by rw [C.mul_assoc]
      _ = C.mul xM (C.mul x (C.mul (ofInt C b2) x)) := by rw [C.mul_comm (C.mul (ofInt C b2) x) x]
      _ = C.mul (C.mul xM x) (C.mul (ofInt C b2) x) := by rw [← C.mul_assoc]
  rw [h1, h2]

theorem one_sub_sq {R : Type} (C : CRing R) (x : R) :
    C.mul (rsub C C.one x) (rsub C C.one x) =
      C.add (C.add C.one (C.mul (ofInt C (-2)) x)) (C.mul x x) := by
  simp only [rsub]
  rw [C.left_distrib, right_distrib, right_distrib, C.one_mul, mul_neg, neg_mul,
      C.one_mul, mul_one, mul_neg, neg_mul, neg_neg]
  have h2x : C.add (C.neg x) (C.neg x) = C.mul (ofInt C (-2)) x := by
    have h2 : ofInt C (-2 : Int) = C.add (C.neg C.one) (C.neg C.one) := by
      rw [ofInt_neg]
      show C.neg (C.add (C.add C.zero C.one) C.one) = C.add (C.neg C.one) (C.neg C.one)
      rw [C.zero_add, neg_add_distrib]
    rw [h2, right_distrib, neg_mul, C.one_mul]
  rw [← C.add_assoc, C.add_assoc C.one (C.neg x) (C.neg x), h2x]

theorem one_sub_sq_mul_const_xM {R : Type} (C : CRing R) (x xM : R) (c : Int) :
    C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (C.mul (ofInt C c) xM) =
      evalPoly5 C x xM 0 0 c (-(2 * c)) c := by
  rw [one_sub_sq]
  simp only [evalPoly5]
  rw [ofInt_zero, zero_mul, C.zero_add, C.zero_add]
  rw [C.mul_comm (ofInt C c) xM, ← C.mul_assoc, C.mul_comm _ xM, C.mul_assoc]
  apply congrArg (C.mul xM)
  rw [right_distrib, right_distrib, C.one_mul]
  have hc2 : C.mul (C.mul (ofInt C (-2)) x) (ofInt C c) =
      C.mul (ofInt C (-(2 * c))) x := by
    rw [C.mul_assoc, C.mul_comm x (ofInt C c), ← C.mul_assoc, ← ofInt_mul]
    have heq : (-2 : Int) * c = -(2 * c) := by omega
    rw [heq]
  rw [hc2, C.mul_comm (C.mul x x) (ofInt C c)]

theorem one_sub_mul_one_sub_xM {R : Type} (C : CRing R) (x xM : R) :
    C.mul (rsub C C.one x) (rsub C C.one xM) =
      evalPoly5 C x xM 1 (-1) (-1) 1 0 := by
  simp only [evalPoly5, rsub]
  rw [ofInt_zero, ofInt_one, ofInt_neg, ofInt_one, zero_mul, add_zero, neg_mul, C.one_mul]
  rw [C.left_distrib, mul_one, mul_neg, right_distrib, C.one_mul, neg_mul]
  rw [C.left_distrib xM (C.neg C.one) x, mul_neg, mul_one, C.mul_comm xM x]
  rw [neg_add_distrib, neg_neg]

theorem odd_ring_step_aux {R : Type} (C : CRing R) (M : Nat) (x : R) :
    oddRingPoly C (M + 1) x =
      C.add (C.add (oddRingPoly C M x) (geomSum C M x))
            (C.mul (ofInt C (1 - (M : Int))) (rpow C x M)) := by
  simp only [oddRingPoly, geomSum, rsum]
  have hterm : ((M + 1 : Nat) : Int) - 2 * (M : Int) = 1 - (M : Int) := by omega
  rw [hterm]
  have hsum : rsum C M (fun m => C.mul (ofInt C (((M + 1 : Nat) : Int) - 2 * (m : Int))) (rpow C x m)) =
      C.add (rsum C M (fun m => C.mul (ofInt C ((M : Int) - 2 * (m : Int))) (rpow C x m)))
            (rsum C M (fun m => rpow C x m)) := by
    rw [← rsum_add]
    apply rsum_congr
    intro m _
    have hc : ((M + 1 : Nat) : Int) - 2 * (m : Int) = ((M : Int) - 2 * (m : Int)) + 1 := by omega
    rw [hc, ofInt_add, right_distrib, ofInt_one, C.one_mul]
  rw [hsum]

/-- Theorem A1.1 (Universal All-Even-N Odd-Harmonic Polynomial Identity):
    For ALL M >= 0 and ANY x in ANY commutative ring R,
      (1 - x)^2 * sum_{m=0}^{M-1} (M - 2m) x^m = (M + (2 - M) x)(1 + x^M) - 4 x.
-/
theorem odd_ring_poly_identity {R : Type} (C : CRing R) (M : Nat) (x : R) :
    C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (oddRingPoly C M x) =
      rsub C (C.mul (C.add (ofInt C (M : Int)) (C.mul (ofInt C (2 - (M : Int))) x))
                    (C.add C.one (rpow C x M)))
             (C.mul (ofInt C 4) x) := by
  have hnorm : ∀ k : Nat,
      C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (oddRingPoly C k x) =
      evalPoly5 C x (rpow C x k) (k : Int) (-2 - (k : Int)) (k : Int) (2 - (k : Int)) 0 := by
    intro k
    induction k with
    | zero =>
      simp only [oddRingPoly, rsum, evalPoly5, rpow, mul_zero]
      have hz0 : ((0 : Nat) : Int) = 0 := rfl
      have hzm2 : (-2 : Int) - 0 = -2 := rfl
      have hz2 : (2 : Int) - 0 = 2 := rfl
      rw [hz0, hzm2, hz2, ofInt_zero, zero_mul, add_zero, C.zero_add, C.zero_add,
          C.one_mul, ofInt_neg, neg_mul, C.add_comm (C.neg _), C.add_neg]
    | succ k ih =>
      rw [odd_ring_step_aux, C.left_distrib, C.left_distrib, ih]
      rw [C.mul_assoc (rsub C C.one x) (rsub C C.one x) (geomSum C k x), geom_sum_mul]
      rw [one_sub_mul_one_sub_xM, one_sub_sq_mul_const_xM]
      rw [evalPoly5_add, evalPoly5_add]
      have hc0 : (k : Int) + 1 + 0 = ((k + 1 : Nat) : Int) := by omega
      have hc1 : (-2 - (k : Int)) + (-1) + 0 = -2 - ((k + 1 : Nat) : Int) := by omega
      have hb0 : (k : Int) + (-1) + (1 - (k : Int)) = 0 := by omega
      have hb1 : (2 - (k : Int)) + 1 + -(2 * (1 - (k : Int))) = ((k + 1 : Nat) : Int) := by omega
      have hb2 : (0 : Int) + 0 + (1 - (k : Int)) = 2 - ((k + 1 : Nat) : Int) := by omega
      rw [hc0, hc1, hb0, hb1, hb2]
      exact evalPoly5_shift C x (rpow C x k) _ _ _ _
  rw [hnorm M]
  simp only [evalPoly5, rsub]
  rw [ofInt_zero, zero_mul, add_zero]
  rw [C.left_distrib _ C.one (rpow C x M), mul_one, C.mul_comm _ (rpow C x M)]
  rw [C.add_assoc (C.add (ofInt C (M : Int)) (C.mul (ofInt C (2 - (M : Int))) x)),
      C.add_comm (C.mul (rpow C x M) _) (C.neg (C.mul (ofInt C 4) x)),
      ← C.add_assoc (C.add (ofInt C (M : Int)) (C.mul (ofInt C (2 - (M : Int))) x))]
  apply congrArg (fun z => C.add z (C.mul (rpow C x M) _))
  rw [C.add_assoc]
  apply congrArg (C.add (ofInt C (M : Int)))
  have h4 : C.neg (C.mul (ofInt C 4) x) = C.mul (ofInt C (-4)) x := by
    rw [ofInt_neg, neg_mul]
  rw [h4, ← right_distrib, ← ofInt_add]
  have heq : (2 - (M : Int)) + (-4 : Int) = -2 - (M : Int) := by omega
  rw [heq]

/-- Corollary A1.2 (Odd-Root Evaluation):
    Whenever x^M + 1 = 0, (1 - x)^2 * sum_{m=0}^{M-1} (M - 2m) x^m = -4 x. -/
theorem odd_ring_root_eval {R : Type} (C : CRing R) (M : Nat) (x : R)
    (hroot : C.add C.one (rpow C x M) = C.zero) :
    C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (oddRingPoly C M x) =
      C.neg (C.mul (ofInt C 4) x) := by
  rw [odd_ring_poly_identity, hroot, mul_zero]
  simp only [rsub, C.zero_add]

/-! ### Part A1.3: Universal All-M Schur Polynomial Identity -/

theorem schur_step_aux {R : Type} (C : CRing R) (M : Nat) (x : R) :
    schurPoly C (M + 1) x =
      C.add (C.add (schurPoly C M x) (linGeomSum C M x))
            (C.mul (ofNat C M) (rpow C x M)) := by
  simp only [schurPoly, linGeomSum, rsum]
  have hlast : M * (M + 1 - M) = M := by
    have h1 : M + 1 - M = 1 := by omega
    rw [h1, Nat.mul_one]
  rw [hlast]
  have hsum : rsum C M (fun m => C.mul (ofNat C (m * (M + 1 - m))) (rpow C x m)) =
      C.add (rsum C M (fun m => C.mul (ofNat C (m * (M - m))) (rpow C x m)))
            (rsum C M (fun m => C.mul (ofNat C m) (rpow C x m))) := by
    rw [← rsum_add]
    apply rsum_congr
    intro m hm
    have hmul : m * (M + 1 - m) = m * (M - m) + m := by
      have hs : M + 1 - m = (M - m) + 1 := by omega
      rw [hs, Nat.mul_add, Nat.mul_one]
    rw [hmul, ofNat_add, right_distrib]
  rw [hsum]

/-- Theorem A1.3 (Universal All-M Schur Polynomial Identity):
    For ALL M >= 0 and ANY x in ANY commutative ring R,
      (1 - x)^2 * sum_{m=0}^{M-1} m(M - m) x^m
        = 2 M x - 2 G(M, x) + ((M - 1) x - 2) (x^M - 1).
-/
theorem schur_poly_identity {R : Type} (C : CRing R) (M : Nat) (x : R) :
    C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (schurPoly C M x) =
      C.add (rsub C (C.mul (ofInt C (2 * (M : Int))) x) (C.mul (ofInt C 2) (geomSum C M x)))
            (C.mul (rsub C (C.mul (ofInt C ((M : Int) - 1)) x) (ofInt C 2))
                   (rsub C (rpow C x M) C.one)) := by
  have hnorm : ∀ k : Nat,
      C.add (C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (schurPoly C k x))
            (C.mul (ofInt C 2) (geomSum C k x)) =
      evalPoly5 C x (rpow C x k) 2 ((k : Int) + 1) (-2) ((k : Int) - 1) 0 := by
    intro k
    induction k with
    | zero =>
      simp only [schurPoly, geomSum, rsum, evalPoly5, rpow, mul_zero, C.zero_add]
      have hz0 : ((0 : Nat) : Int) = 0 := rfl
      have hp1 : (0 : Int) + 1 = 1 := rfl
      have hm1 : (0 : Int) - 1 = -1 := rfl
      rw [hz0, hp1, hm1, ofInt_zero, ofInt_one, ofInt_neg, ofInt_neg, ofInt_one,
          zero_mul, add_zero, C.one_mul, C.one_mul, neg_mul, C.one_mul]
      rw [add_four, C.add_neg, C.add_neg, C.zero_add]
    | succ k ih =>
      rw [schur_step_aux, C.left_distrib, C.left_distrib]
      have hgeom : C.mul (ofInt C 2) (geomSum C (k + 1) x) =
          C.add (C.mul (ofInt C 2) (geomSum C k x)) (C.mul (ofInt C 2) (rpow C x k)) := by
        simp only [geomSum, rsum, C.left_distrib]
      rw [hgeom]
      have hgrp : ∀ a b c d e : R,
          C.add (C.add (C.add a b) c) (C.add d e) =
          C.add (C.add (C.add a d) b) (C.add c e) := by
        intro a b c d e
        rw [add_four C (C.add a b) c d e, C.add_assoc a b d, C.add_comm b d, ← C.add_assoc a d b]
      rw [hgrp, ih]
      -- Simplify term b = (1-x)^2 * J(k, x) = evalPoly5 0 1 (-k) (k-1) 0
      have hJ : C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (linGeomSum C k x) =
          evalPoly5 C x (rpow C x k) 0 1 (-(k : Int)) ((k : Int) - 1) 0 := by
        rw [C.mul_assoc, lin_geom_sum_mul, mul_rsub]
        have h1 : C.mul (rsub C C.one x) (C.mul x (geomSum C k x)) =
            C.mul x (rsub C C.one (rpow C x k)) := by
          rw [← C.mul_assoc, C.mul_comm (rsub C C.one x) x, C.mul_assoc, geom_sum_mul]
        rw [h1]
        have h2 : C.mul (rsub C C.one x) (C.mul (ofNat C k) (rpow C x k)) =
            C.mul (rpow C x k) (C.add (ofInt C (k : Int)) (C.mul (ofInt C (-(k : Int))) x)) := by
          rw [C.mul_comm (ofNat C k) (rpow C x k), ← C.mul_assoc,
              C.mul_comm (rsub C C.one x) (rpow C x k), C.mul_assoc]
          apply congrArg (C.mul (rpow C x k))
          simp only [rsub, right_distrib, C.one_mul, neg_mul]
          show C.add (ofInt C (k : Int)) (C.neg (C.mul x (ofInt C (k : Int)))) =
               C.add (ofInt C (k : Int)) (C.mul (ofInt C (-(k : Int))) x)
          rw [ofInt_neg, neg_mul, C.mul_comm x (ofInt C (k : Int))]
        rw [h2]
        simp only [evalPoly5, rsub]
        rw [ofInt_zero, ofInt_one, C.zero_add, zero_mul, add_zero, C.one_mul,
            C.left_distrib x C.one (C.neg (rpow C x k)), mul_one, C.add_assoc]
        apply congrArg (C.add x)
        have hnx : C.mul x (C.neg (rpow C x k)) = C.mul (rpow C x k) (C.mul (ofInt C (-1)) x) := by
          rw [mul_neg, C.mul_comm x (rpow C x k), ← mul_neg, ofInt_neg, ofInt_one, neg_mul, C.one_mul]
        rw [hnx, ← mul_neg, ← C.left_distrib (rpow C x k), neg_add_distrib, ← ofInt_neg,
            ← neg_mul, ← ofInt_neg, Int.neg_neg]
        apply congrArg (C.mul (rpow C x k))
        rw [C.add_comm (C.mul (ofInt C (-1)) x), C.add_assoc, ← right_distrib, ← ofInt_add]
        have hkm : (k : Int) + (-1 : Int) = (k : Int) - 1 := by omega
        rw [hkm]
      -- Simplify term (c + e) = (1-x)^2 * k * x^k + 2 * x^k
      have hce : C.add (C.mul (C.mul (rsub C C.one x) (rsub C C.one x))
                              (C.mul (ofNat C k) (rpow C x k)))
                       (C.mul (ofInt C 2) (rpow C x k)) =
          evalPoly5 C x (rpow C x k) 0 0 ((k : Int) + 2) (-(2 * (k : Int))) (k : Int) := by
        have h1 : C.mul (C.mul (rsub C C.one x) (rsub C C.one x))
                        (C.mul (ofInt C (k : Int)) (rpow C x k)) =
            evalPoly5 C x (rpow C x k) 0 0 (k : Int) (-(2 * (k : Int))) (k : Int) :=
          one_sub_sq_mul_const_xM C x (rpow C x k) (k : Int)
        have h2 : C.mul (ofInt C 2) (rpow C x k) =
            evalPoly5 C x (rpow C x k) 0 0 2 0 0 := by
          simp only [evalPoly5]
          rw [ofInt_zero, zero_mul, zero_mul, C.zero_add, C.zero_add, add_zero, add_zero, C.mul_comm]
        show C.add (C.mul (C.mul (rsub C C.one x) (rsub C C.one x))
                          (C.mul (ofInt C (k : Int)) (rpow C x k)))
                   (C.mul (ofInt C 2) (rpow C x k)) = _
        rw [h1, h2, evalPoly5_add]
        have ha : (0 : Int) + 0 = 0 := rfl
        have hb : -(2 * (k : Int)) + 0 = -(2 * (k : Int)) := by omega
        have hc : (k : Int) + 0 = (k : Int) := by omega
        rw [ha, hb, hc]
      rw [hJ, hce, evalPoly5_add, evalPoly5_add]
      have hc0 : (2 : Int) + 0 + 0 = 2 := by omega
      have hc1 : ((k : Int) + 1) + 1 + 0 = ((k + 1 : Nat) : Int) + 1 := by omega
      have hb0 : (-2 : Int) + -(k : Int) + ((k : Int) + 2) = 0 := by omega
      have hb1 : ((k : Int) - 1) + ((k : Int) - 1) + -(2 * (k : Int)) = -2 := by omega
      have hb2 : (0 : Int) + 0 + (k : Int) = ((k + 1 : Nat) : Int) - 1 := by omega
      rw [hc0, hc1, hb0, hb1, hb2]
      exact evalPoly5_shift C x (rpow C x k) _ _ _ _
  have h := hnorm M
  have hsub : C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (schurPoly C M x) =
      rsub C (evalPoly5 C x (rpow C x M) 2 ((M : Int) + 1) (-2) ((M : Int) - 1) 0)
             (C.mul (ofInt C 2) (geomSum C M x)) := by
    rw [← h]
    simp only [rsub]
    rw [C.add_assoc, C.add_neg, add_zero]
  rw [hsub]
  simp only [evalPoly5, rsub]
  rw [ofInt_zero, zero_mul, add_zero]
  have hprod : C.mul (C.add (C.mul (ofInt C ((M : Int) - 1)) x) (C.neg (ofInt C 2)))
                     (C.add (rpow C x M) (C.neg C.one)) =
      C.add (C.mul (rpow C x M) (C.add (ofInt C (-2)) (C.mul (ofInt C ((M : Int) - 1)) x)))
            (C.add (ofInt C 2) (C.mul (ofInt C (1 - (M : Int))) x)) := by
    rw [C.left_distrib, C.mul_comm _ (rpow C x M),
        C.add_comm (C.mul (ofInt C ((M : Int) - 1)) x) (C.neg (ofInt C 2)),
        ← ofInt_neg]
    apply congrArg (C.add _)
    rw [mul_neg, mul_one, neg_add_distrib, ← ofInt_neg, Int.neg_neg, ← neg_mul, ← ofInt_neg]
    have h1m : -((M : Int) - 1) = 1 - (M : Int) := by omega
    rw [h1m]
  rw [hprod]
  have hcomb : C.add (C.mul (ofInt C (2 * (M : Int))) x)
                     (C.add (ofInt C 2) (C.mul (ofInt C (1 - (M : Int))) x)) =
      C.add (ofInt C 2) (C.mul (ofInt C ((M : Int) + 1)) x) := by
    rw [C.add_comm (ofInt C 2), ← C.add_assoc, C.add_comm _ (ofInt C 2)]
    apply congrArg (C.add (ofInt C 2))
    rw [← right_distrib, ← ofInt_add]
    have hm : 2 * (M : Int) + (1 - (M : Int)) = (M : Int) + 1 := by omega
    rw [hm]
  have hrearr : ∀ a b c d : R,
      C.add (C.add a b) (C.add c d) =
      C.add (C.add (C.add a d) c) b := by
    intro a b c d
    rw [C.add_assoc a b, C.add_comm b (C.add c d), ← C.add_assoc a (C.add c d) b,
        C.add_comm c d, ← C.add_assoc a d c]
  rw [hrearr, hcomb]

/-- Corollary A1.4 (Non-trivial M-th Root Evaluation for S_{2M}):
    Whenever x^M = 1 and sum_{j=0}^{M-1} x^j = 0,
      (1 - x)^2 * sum_{m=0}^{M-1} m(M - m) x^m = 2 M x.
-/
theorem schur_root_eval {R : Type} (C : CRing R) (M : Nat) (x : R)
    (hpow : rpow C x M = C.one) (hgeom : geomSum C M x = C.zero) :
    C.mul (C.mul (rsub C C.one x) (rsub C C.one x)) (schurPoly C M x) =
      C.mul (ofInt C (2 * (M : Int))) x := by
  rw [schur_poly_identity, hpow, hgeom, mul_zero]
  simp only [rsub, C.add_neg, mul_zero, neg_zero, add_zero]

/-! ### Part A1.5: Universal Faulhaber Sum & Schur Eigenvalue Identity -/

/-- Exact integer sum helper: sum_{m=0}^{k-1} f(m) in Int. -/
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n f + f n

theorem isum_eq_rsum (n : Nat) (f : Nat → Int) : isum n f = rsum intCRing n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show isum n f + f n = rsum intCRing n f + f n
    rw [ih]

theorem isum_lin (k : Nat) : 2 * isum k (fun m => (m : Int)) = (k : Int) * ((k : Int) - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [isum]
    have hstep : 2 * (isum k (fun m => (m : Int)) + (k : Int)) =
        2 * isum k (fun m => (m : Int)) + 2 * (k : Int) := by omega
    rw [hstep, ih]
    have hnat : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hnat]
    have hsub : (k : Int) + 1 - 1 = (k : Int) := by omega
    rw [hsub]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.mul_one, Int.one_mul]
    omega

/-- Exact Faulhaber identity: 6 * sum_{m=0}^{M-1} m*(M - m) = M * (M^2 - 1) in Int. -/
theorem faulhaber_m_sub_m_sum (M : Nat) :
    6 * isum M (fun m => (m : Int) * ((M : Int) - (m : Int))) =
      (M : Int) * ((M : Int) * (M : Int) - 1) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [isum]
    have hsplit : ∀ k : Nat,
        isum k (fun m => (m : Int) * (((M + 1 : Nat) : Int) - (m : Int))) =
        isum k (fun m => (m : Int) * ((M : Int) - (m : Int))) +
        isum k (fun m => (m : Int)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [isum]
        rw [ihk]
        have hnat : ((M + 1 : Nat) : Int) = (M : Int) + 1 := by omega
        rw [hnat]
        have hterm : (k : Int) * ((M : Int) + 1 - (k : Int)) =
            (k : Int) * ((M : Int) - (k : Int)) + (k : Int) := by
          simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one]
          omega
        omega
    rw [hsplit M]
    have hlast : (M : Int) * (((M + 1 : Nat) : Int) - (M : Int)) = (M : Int) := by
      have h1 : ((M + 1 : Nat) : Int) - (M : Int) = 1 := by omega
      rw [h1, Int.mul_one]
    rw [hlast]
    have h6 : 6 * (isum M (fun m => (m : Int) * ((M : Int) - (m : Int))) +
                   isum M (fun m => (m : Int)) + (M : Int)) =
              6 * isum M (fun m => (m : Int) * ((M : Int) - (m : Int))) +
              3 * (2 * isum M (fun m => (m : Int))) + 6 * (M : Int) := by omega
    rw [h6, ih, isum_lin M]
    have hnat : ((M + 1 : Nat) : Int) = (M : Int) + 1 := by omega
    rw [hnat]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_add,
               Int.mul_one, Int.one_mul]
    omega

/-- Exact Schur eigenvalue factorization for all M and m:
    (M + 1)^2 - (M - 2m)^2 = (2m + 1)(2M + 1 - 2m) = (2M + 1) + 4 m (M - m). -/
theorem all_even_n_schur_eigenvalue_identity (M m : Int) :
    (M + 1) * (M + 1) - (M - 2 * m) * (M - 2 * m) = (2 * m + 1) * (2 * M + 1 - 2 * m) ∧
    (2 * m + 1) * (2 * M + 1 - 2 * m) = (2 * M + 1) + 4 * m * (M - m) := by
  have h1 : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]; omega
  have h2m2m : 2 * (m * (2 * m)) = 4 * (m * m) := by
    have h : m * (2 * m) = 2 * (m * m) := by
      rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
    rw [h]; omega
  have h2m2M : 2 * (m * (2 * M)) = 4 * (M * m) := by
    have h : m * (2 * M) = 2 * (M * m) := by
      rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc, Int.mul_comm m M]
    rw [h]; omega
  have h2 : (M - 2 * m) * (M - 2 * m) = M * M - 4 * (M * m) + 4 * (m * m) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
               Int.mul_assoc]
    have hcm : m * M = M * m := Int.mul_comm m M
    have hm1 : 2 * (m * M) = 2 * (M * m) := congrArg (2 * ·) hcm
    have hm2 : M * (2 * m) = 2 * (M * m) := by rw [← Int.mul_assoc, Int.mul_comm M 2, Int.mul_assoc]
    omega
  have h3 : (2 * m + 1) * (2 * M + 1 - 2 * m) = 2 * M + 1 + 4 * (M * m) - 4 * (m * m) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg,
               Int.mul_one, Int.one_mul, Int.mul_assoc]
    omega
  have h4 : 4 * m * (M - m) = 4 * (M * m) - 4 * (m * m) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_assoc]
    have hcm : m * M = M * m := Int.mul_comm m M
    rw [hcm]
  constructor <;> omega

/-- Exact Schur diagonal numerator formula:
    3 * (M + 1) * s_0 = 2 M^2 + 6 M + 1. -/
theorem all_even_n_schur_diag_formula (M : Int) :
    3 * (2 * M + 1) + 2 * (M * M - 1) = 2 * (M * M) + 6 * M + 1 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
  omega

/-! ### Part A1.6: Universal All-Even-N Sum Rule & Odd-Spectrum Theorem -/

/-- Root-of-unity geometric orthogonality in any CRing with non-zero-divisor (1 - y). -/
theorem root_geom_sum_zero {R : Type} (C : CRing R) (M : Nat) (y : R)
    (hpow : rpow C y M = C.one)
    (hcancel : ∀ z : R, C.mul (rsub C C.one y) z = C.zero → z = C.zero) :
    geomSum C M y = C.zero := by
  apply hcancel
  rw [geom_sum_mul, hpow]
  simp only [rsub, C.add_neg]

theorem coupling_eq_odd_ring_poly_c {R : Type} (C : CRing R) (M : Nat) (r c : R)
    (hroot : C.add C.one (rpow C r M) = C.zero)
    (hc : C.mul (C.mul (rsub C C.one r) (rsub C C.one r)) c =
          C.neg (C.mul (ofInt C 4) r))
    (hcancel : ∀ a b : R,
      C.mul (C.mul (rsub C C.one r) (rsub C C.one r)) a =
      C.mul (C.mul (rsub C C.one r) (rsub C C.one r)) b → a = b) :
    c = oddRingPoly C M r := by
  apply hcancel
  rw [hc, odd_ring_root_eval C M r hroot]

theorem coupling_eq_odd_ring_poly {R : Type} (C : CRing R) (M : Nat) (r g : R)
    (hroot : C.add C.one (rpow C r M) = C.zero)
    (hg : C.mul (C.mul (rsub C C.one r) (rsub C C.one r)) (C.mul (ofNat C M) g) =
          C.neg (C.mul (ofInt C 4) r))
    (hcancel : ∀ a b : R,
      C.mul (C.mul (rsub C C.one r) (rsub C C.one r)) a =
      C.mul (C.mul (rsub C C.one r) (rsub C C.one r)) b → a = b) :
    C.mul (ofNat C M) g = oddRingPoly C M r :=
  coupling_eq_odd_ring_poly_c C M r (C.mul (ofNat C M) g) hroot hg hcancel

theorem rsum_delta {R : Type} (C : CRing R) (n idx : Nat) (val : R) (hlt : idx < n) :
    rsum C n (fun m => if m = idx then val else C.zero) = val := by
  induction n with
  | zero => exact absurd hlt (Nat.not_lt_zero idx)
  | succ n ih =>
    simp only [rsum]
    cases Nat.decEq n idx with
    | isTrue heq =>
      have hz : rsum C n (fun m => if m = idx then val else C.zero) = C.zero := by
        apply rsum_zero
        intro m hm
        have hne : m ≠ idx := by omega
        simp only [hne, ↓reduceIte]
      rw [hz, C.zero_add]
      simp only [heq, ↓reduceIte]
    | isFalse heq =>
      simp only [heq, ↓reduceIte]
      rw [add_zero]
      exact ih (by omega)

theorem rsum_split {R : Type} (C : CRing R) (a b : Nat) (f : Nat → R) :
    rsum C (a + b) f = C.add (rsum C a f) (rsum C b (fun i => f (a + i))) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    simp only [rsum, add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [rsum]
    rw [ih, C.add_assoc]

theorem rsum_rev {R : Type} (C : CRing R) (n : Nat) (f : Nat → R) :
    rsum C n (fun i => f (n - 1 - i)) = rsum C n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hL : rsum C (n + 1) (fun i => f (n + 1 - 1 - i)) =
        C.add (rsum C n (fun i => f (n - i))) (f 0) := by
      simp only [rsum]
      have h0 : n + 1 - 1 - n = 0 := by omega
      rw [h0]
      apply congrArg (fun z => C.add z (f 0))
      apply rsum_congr
      intro i _
      have hi : n + 1 - 1 - i = n - i := by omega
      rw [hi]
    have hshift : rsum C n (fun i => f (n - i)) = rsum C n (fun i => f (i + 1)) := by
      have h1 := ih (fun i => f (i + 1))
      rw [← h1]
      apply rsum_congr
      intro i hi
      have hidx : n - i = n - 1 - i + 1 := by omega
      rw [hidx]
    have hR : rsum C (n + 1) f = C.add (f 0) (rsum C n (fun i => f (i + 1))) := by
      have h1 := rsum_split C 1 n f
      have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
      rw [h1n] at h1
      rw [h1]
      have hf0 : rsum C 1 f = f 0 := by simp only [rsum, C.zero_add]
      rw [hf0]
      apply congrArg (C.add (f 0))
      apply rsum_congr
      intro i _
      have hi : 1 + i = i + 1 := Nat.add_comm 1 i
      rw [hi]
    rw [hL, hshift, hR, C.add_comm]

theorem rsum_reindex_sub {R : Type} (C : CRing R) (M s : Nat) (hs : s < M) (f : Nat → R) :
    rsum C M (fun k => f ((s + M - k) % M)) = rsum C M f := by
  have hMsplit : M = (s + 1) + (M - (s + 1)) := by omega
  have hfirst : rsum C (s + 1) (fun k => f ((s + M - k) % M)) = rsum C (s + 1) f := by
    have hcongr : rsum C (s + 1) (fun k => f ((s + M - k) % M)) =
        rsum C (s + 1) (fun k => f (s + 1 - 1 - k)) := by
      apply rsum_congr
      intro k hk
      have hmod : (s + M - k) % M = s + 1 - 1 - k := by
        have h1 : s + M - k = (s - k) + M := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hmod]
    rw [hcongr, rsum_rev]
  have hsecond : rsum C (M - (s + 1)) (fun i => f ((s + M - (s + 1 + i)) % M)) =
      rsum C (M - (s + 1)) (fun i => f (s + 1 + i)) := by
    have hcongr : rsum C (M - (s + 1)) (fun i => f ((s + M - (s + 1 + i)) % M)) =
        rsum C (M - (s + 1)) (fun i => f (s + 1 + (M - (s + 1) - 1 - i))) := by
      apply rsum_congr
      intro i hi
      have hmod : (s + M - (s + 1 + i)) % M = s + 1 + (M - (s + 1) - 1 - i) := by
        have hlt : s + M - (s + 1 + i) < M := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      rw [hmod]
    rw [hcongr]
    exact rsum_rev C (M - (s + 1)) (fun i => f (s + 1 + i))
  calc rsum C M (fun k => f ((s + M - k) % M))
      = rsum C ((s + 1) + (M - (s + 1))) (fun k => f ((s + M - k) % M)) :=
          congrArg (fun n => rsum C n (fun k => f ((s + M - k) % M))) hMsplit
    _ = C.add (rsum C (s + 1) (fun k => f ((s + M - k) % M)))
              (rsum C (M - (s + 1)) (fun i => f ((s + M - (s + 1 + i)) % M))) :=
          rsum_split C (s + 1) (M - (s + 1)) _
    _ = C.add (rsum C (s + 1) f) (rsum C (M - (s + 1)) (fun i => f (s + 1 + i))) := by
          rw [hfirst, hsecond]
    _ = rsum C ((s + 1) + (M - (s + 1))) f := (rsum_split C (s + 1) (M - (s + 1)) f).symm
    _ = rsum C M f := congrArg (fun n => rsum C n f) hMsplit.symm

/-- Theorem A1.6a (Universal All-Even-N Cleared-Coupling Sum Rule & Odd-Spectrum DFT):
    For ALL M >= 1 and ANY commutative ring R with primitive (2M)-th root zeta (zeta^M = -1),
    xi = zeta^2, and scaled odd couplings c_j (representing M * g_j = csc^2(pi*(2j+1)/(2M)))
    satisfying (1 - r_j)^2 * c_j = -4 * r_j (where r_j = zeta * xi^j):
    (1) Exact Sum Rule: sum_{j=0}^{M-1} c_j = M^2,
    (2) Exact Odd Eigenvalue DFT: for all 0 <= k < M,
        sum_{j=0}^{M-1} c_j * r_j^{-k} = M * (M - 2k). -/
theorem all_even_n_csc_sum_rule_and_dft {R : Type} (C : CRing R) (M : Nat) (hM : 1 ≤ M)
    (zeta xi : R) (c : Nat → R) (rinv : Nat → R)
    (hxi : xi = C.mul zeta zeta)
    (hzetaM : rpow C zeta M = C.neg C.one)
    (hxi_cancel : ∀ d : Nat, 0 < d → d < M →
      ∀ z : R, C.mul (rsub C C.one (rpow C xi d)) z = C.zero → z = C.zero)
    (hr_cancel : ∀ j : Nat, j < M →
      ∀ a b : R,
        let rj := C.mul zeta (rpow C xi j)
        C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) a =
        C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) b → a = b)
    (hc : ∀ j : Nat, j < M →
      let rj := C.mul zeta (rpow C xi j)
      C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) (c j) =
      C.neg (C.mul (ofInt C 4) rj))
    (hrinv : ∀ j : Nat, j < M → C.mul (C.mul zeta (rpow C xi j)) (rinv j) = C.one) :
    (rsum C M c = ofNat C (M * M)) ∧
    (∀ k : Nat, k < M →
      rsum C M (fun j => C.mul (c j) (rpow C (rinv j) k)) =
        C.mul (ofNat C M) (ofInt C ((M : Int) - 2 * (k : Int)))) := by
  have hxiM : rpow C xi M = C.one := by
    rw [hxi, mul_rpow, hzetaM, neg_mul, mul_neg, C.one_mul, neg_neg]
  have hrroot : ∀ j : Nat, C.add C.one (rpow C (C.mul zeta (rpow C xi j)) M) = C.zero := by
    intro j
    rw [mul_rpow, hzetaM, ← rpow_mul, Nat.mul_comm j M, rpow_mul, hxiM, rpow_one_base, mul_one,
        C.add_neg]
  have hxi_sum0 : ∀ d : Nat, 0 < d → d < M →
      rsum C M (fun j => rpow C xi (d * j)) = C.zero := by
    intro d hd0 hdM
    have hcongr : rsum C M (fun j => rpow C xi (d * j)) = geomSum C M (rpow C xi d) := by
      apply rsum_congr
      intro j _
      exact rpow_mul C xi d j
    rw [hcongr]
    apply root_geom_sum_zero C M (rpow C xi d)
    · rw [← rpow_mul, Nat.mul_comm d M, rpow_mul, hxiM, rpow_one_base]
    · exact hxi_cancel d hd0 hdM
  have horth : ∀ m k : Nat, m < M → k < M → m ≠ k →
      rsum C M (fun j => C.mul (rpow C (C.mul zeta (rpow C xi j)) m) (rpow C (rinv j) k)) =
      C.zero := by
    intro m k hm hk hne
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt =>
      have hd0 : 0 < M - (k - m) := by omega
      have hdM : M - (k - m) < M := by omega
      let e := M - (k - m)
      have hterm : ∀ j : Nat, j < M →
          C.mul (rpow C (C.mul zeta (rpow C xi j)) m) (rpow C (rinv j) k) =
          C.mul (C.neg (rpow C zeta e)) (rpow C xi (e * j)) := by
        intro j hj
        let rj := C.mul zeta (rpow C xi j)
        have hk_eq : k = m + (k - m) := by omega
        rw [hk_eq, rpow_add, ← C.mul_assoc, ← mul_rpow, hrinv j hj, rpow_one_base, C.one_mul]
        have hpe : rpow C rj (k - m + e) = C.neg C.one := by
          have hsumM : k - m + e = M := by omega
          rw [hsumM]
          exact neg_unique C C.one (rpow C rj M) (hrroot j)
        have hprod : C.mul (rpow C rj (k - m)) (rpow C (rinv j) (k - m)) = C.one := by
          rw [← mul_rpow, hrinv j hj, rpow_one_base]
        have hstep : rpow C (rinv j) (k - m) = C.neg (rpow C rj e) := by
          calc rpow C (rinv j) (k - m)
              = C.mul C.one (rpow C (rinv j) (k - m)) := (C.one_mul _).symm
            _ = C.mul (C.neg (C.neg C.one)) (rpow C (rinv j) (k - m)) := by rw [neg_neg]
            _ = C.mul (C.neg (rpow C rj (k - m + e))) (rpow C (rinv j) (k - m)) := by rw [hpe]
            _ = C.neg (C.mul (C.mul (rpow C rj (k - m)) (rpow C rj e)) (rpow C (rinv j) (k - m))) := by
                  rw [rpow_add, neg_mul]
            _ = C.neg (C.mul (C.mul (rpow C rj (k - m)) (rpow C (rinv j) (k - m))) (rpow C rj e)) := by
                  rw [C.mul_assoc (rpow C rj (k - m)), C.mul_comm (rpow C rj e), ← C.mul_assoc]
            _ = C.neg (rpow C rj e) := by rw [hprod, C.one_mul]
        rw [hstep, mul_rpow, ← rpow_mul, Nat.mul_comm j e, neg_mul]
      rw [rsum_congr C M _ _ hterm, ← rsum_mul_left, hxi_sum0 e hd0 hdM, mul_zero]
    | inr hgt =>
      let d := m - k
      have hd0 : 0 < d := by omega
      have hdM : d < M := by omega
      have hterm : ∀ j : Nat, j < M →
          C.mul (rpow C (C.mul zeta (rpow C xi j)) m) (rpow C (rinv j) k) =
          C.mul (rpow C zeta d) (rpow C xi (d * j)) := by
        intro j hj
        have hm_eq : m = d + k := by omega
        rw [hm_eq, rpow_add, C.mul_assoc, ← mul_rpow, hrinv j hj, rpow_one_base, mul_one,
            mul_rpow, ← rpow_mul, Nat.mul_comm j d]
      rw [rsum_congr C M _ _ hterm, ← rsum_mul_left, hxi_sum0 d hd0 hdM, mul_zero]
  have heig : ∀ k : Nat, k < M →
      rsum C M (fun j => C.mul (c j) (rpow C (rinv j) k)) =
      C.mul (ofNat C M) (ofInt C ((M : Int) - 2 * (k : Int))) := by
    intro k hk
    have hstep1 : rsum C M (fun j => C.mul (c j) (rpow C (rinv j) k)) =
        rsum C M (fun j => rsum C M (fun m =>
          C.mul (ofInt C ((M : Int) - 2 * (m : Int)))
                (C.mul (rpow C (C.mul zeta (rpow C xi j)) m) (rpow C (rinv j) k)))) := by
      apply rsum_congr
      intro j hj
      have hcj := coupling_eq_odd_ring_poly_c C M (C.mul zeta (rpow C xi j)) (c j)
        (hrroot j) (hc j hj) (hr_cancel j hj)
      rw [hcj]
      simp only [oddRingPoly]
      rw [rsum_mul_right]
      apply rsum_congr
      intro m _
      exact C.mul_assoc _ _ _
    rw [hstep1, rsum_swap]
    have hinner : ∀ m : Nat, m < M →
        rsum C M (fun j => C.mul (ofInt C ((M : Int) - 2 * (m : Int)))
                                 (C.mul (rpow C (C.mul zeta (rpow C xi j)) m) (rpow C (rinv j) k))) =
        (if m = k then C.mul (ofNat C M) (ofInt C ((M : Int) - 2 * (k : Int))) else C.zero) := by
      intro m hm
      rw [← rsum_mul_left]
      cases Nat.decEq m k with
      | isTrue hmk =>
        simp only [hmk, ↓reduceIte]
        have h1 : rsum C M (fun j => C.mul (rpow C (C.mul zeta (rpow C xi j)) k) (rpow C (rinv j) k)) =
            ofNat C M := by
          have hc1 : rsum C M (fun j => C.mul (rpow C (C.mul zeta (rpow C xi j)) k) (rpow C (rinv j) k)) =
              rsum C M (fun _ => C.one) := by
            apply rsum_congr
            intro j hj
            rw [← mul_rpow, hrinv j hj, rpow_one_base]
          rw [hc1, rsum_const, mul_one]
        rw [h1, C.mul_comm]
      | isFalse hmk =>
        simp only [hmk, ↓reduceIte]
        rw [horth m k hm hk hmk, mul_zero]
    rw [rsum_congr C M _ _ hinner]
    exact rsum_delta C M k _ hk
  constructor
  · have h0 := heig 0 (by omega)
    have hcongr : rsum C M c =
        rsum C M (fun j => C.mul (c j) (rpow C (rinv j) 0)) := by
      apply rsum_congr
      intro j _
      simp only [rpow, mul_one]
    rw [hcongr, h0]
    have hsub0 : (M : Int) - 2 * ((0 : Nat) : Int) = (M : Int) := by omega
    rw [hsub0]
    show C.mul (ofNat C M) (ofNat C M) = ofNat C (M * M)
    rw [ofNat_mul]
  · exact heig

/-- Theorem A1.6 (Universal All-Even-N Sum Rule & Odd-Harmonic Eigenvalue Theorem):
    For ALL M >= 1 and ANY commutative ring R with primitive (2M)-th root zeta (zeta^M = -1),
    xi = zeta^2, and couplings g_j satisfying M * (1 - r_j)^2 * g_j = -4 * r_j (r_j = zeta * xi^j):
    (1) Exact Sum Rule: sum_{j=0}^{M-1} (M * g_j) = M^2  (i.e. sum_{d odd} 1/sin^2(pi d / N) = N^2 / 4),
    (2) Exact Odd Eigenvalue DFT: for all 0 <= k < M,
        sum_{j=0}^{M-1} (M * g_j) * r_j^{-k} = M * (M - 2k). -/
theorem all_even_n_sum_rule_and_eigenvalues {R : Type} (C : CRing R) (M : Nat) (hM : 1 ≤ M)
    (zeta xi : R) (g : Nat → R) (rinv : Nat → R)
    (hxi : xi = C.mul zeta zeta)
    (hzetaM : rpow C zeta M = C.neg C.one)
    (hxi_cancel : ∀ d : Nat, 0 < d → d < M →
      ∀ z : R, C.mul (rsub C C.one (rpow C xi d)) z = C.zero → z = C.zero)
    (hr_cancel : ∀ j : Nat, j < M →
      ∀ a b : R,
        let rj := C.mul zeta (rpow C xi j)
        C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) a =
        C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) b → a = b)
    (hg : ∀ j : Nat, j < M →
      let rj := C.mul zeta (rpow C xi j)
      C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) (C.mul (ofNat C M) (g j)) =
      C.neg (C.mul (ofInt C 4) rj))
    (hrinv : ∀ j : Nat, j < M → C.mul (C.mul zeta (rpow C xi j)) (rinv j) = C.one) :
    (rsum C M (fun j => C.mul (ofNat C M) (g j)) = ofNat C (M * M)) ∧
    (∀ k : Nat, k < M →
      rsum C M (fun j => C.mul (C.mul (ofNat C M) (g j)) (rpow C (rinv j) k)) =
        C.mul (ofNat C M) (ofInt C ((M : Int) - 2 * (k : Int)))) :=
  all_even_n_csc_sum_rule_and_dft C M hM zeta xi (fun j => C.mul (ofNat C M) (g j)) rinv
    hxi hzetaM hxi_cancel hr_cancel hg hrinv

/-! ### Part A1.7: Exact M x M Block Schur Complement Matrix & All-Even-N Entry Closed Form -/

/-- Exact M x M matrix product over any CRing R. -/
def matMul {R : Type} (C : CRing R) (M : Nat) (P Q : Nat → Nat → R) (i j : Nat) : R :=
  rsum C M (fun s => C.mul (P i s) (Q s j))

/-- Cleared even-even / odd-odd diagonal block M * (M + 1) * I_M. -/
def blockDiagA {R : Type} (C : CRing R) (M : Nat) (i j : Nat) : R :=
  if i = j then ofNat C (M * (M + 1)) else C.zero

/-- Cleared even-odd off-diagonal block A_EO(i, j) = -c_{(j + M - i) % M}. -/
def blockAEO {R : Type} (C : CRing R) (M : Nat) (c : Nat → R) (i j : Nat) : R :=
  C.neg (c ((j + M - i) % M))

/-- Cleared odd-even off-diagonal block A_OE(i, j) = -c_{(i + M - j) % M} (= A_EO^T). -/
def blockAOE {R : Type} (C : CRing R) (M : Nat) (c : Nat → R) (i j : Nat) : R :=
  C.neg (c ((i + M - j) % M))

/-- Cleared M x M Schur complement matrix:
    M^2 * (M + 1) * S_{2M} = M * (M + 1) * A_EE - A_EO * X where A_OO * X = M * (M + 1) * A_OE. -/
def clearedSchurMat {R : Type} (C : CRing R) (M : Nat) (c : Nat → R) (i j : Nat) : R :=
  rsub C (C.mul (ofNat C (M * (M + 1))) (blockDiagA C M i j))
         (matMul C M (blockAEO C M c) (blockAOE C M c) i j)

/-- First-row entry of the cleared M x M Schur complement matrix:
    clearedSchurRowC(k) = M^2*(M+1)^2 * delta_{k,0} - sum_{s=0}^{M-1} c_s * c_{(s + M - k) % M}. -/
def clearedSchurRowC {R : Type} (C : CRing R) (M : Nat) (c : Nat → R) (k : Nat) : R :=
  rsub C (if k = 0 then ofNat C (M * (M + 1) * (M * (M + 1))) else C.zero)
         (rsum C M (fun s => C.mul (c s) (c ((s + M - k) % M))))

/-- Block-solve consistency check: since the cleared odd-odd block is the scalar matrix
    A_OO = M*(M+1) * I, the cleared solve A_OO * X = M*(M+1) * A_OE holds with X = A_OE
    (equivalently A_OO * (X / (M*(M+1))) = A_OE for all M >= 1). This is a scalar-identity
    check, not a general linear solver; the substantive content is in the Schur entries below. -/
theorem schur_block_solve {R : Type} (C : CRing R) (M : Nat) (c : Nat → R)
    (i j : Nat) (hi : i < M) :
    matMul C M (blockDiagA C M) (blockAOE C M c) i j =
      C.mul (ofNat C (M * (M + 1))) (blockAOE C M c i j) := by
  simp only [matMul, blockDiagA]
  have hcongr : rsum C M (fun s => C.mul (if i = s then ofNat C (M * (M + 1)) else C.zero) (blockAOE C M c s j)) =
      rsum C M (fun s => if s = i then C.mul (ofNat C (M * (M + 1))) (blockAOE C M c i j) else C.zero) := by
    apply rsum_congr
    intro s _
    cases Nat.decEq s i with
    | isTrue hsi =>
      subst hsi
      simp only [↓reduceIte]
    | isFalse hsi =>
      have his : i ≠ s := fun h => hsi h.symm
      rw [ite_eq_right (fun h => absurd h his), ite_eq_right (fun h => absurd h hsi), zero_mul]
  rw [hcongr]
  exact rsum_delta C M i _ hi

/-- Circulant invariance of the exact M x M Schur complement matrix:
    clearedSchurMat(i, j) = clearedSchurRowC((j + M - i) % M) for all 0 <= i, j < M. -/
theorem clearedSchurMat_eq_circulant {R : Type} (C : CRing R) (M : Nat) (c : Nat → R)
    (i j : Nat) (hi : i < M) (hj : j < M) :
    clearedSchurMat C M c i j = clearedSchurRowC C M c ((j + M - i) % M) := by
  simp only [clearedSchurMat, clearedSchurRowC, blockDiagA, matMul, blockAEO, blockAOE]
  have hdiag : C.mul (ofNat C (M * (M + 1))) (if i = j then ofNat C (M * (M + 1)) else C.zero) =
      (if (j + M - i) % M = 0 then ofNat C (M * (M + 1) * (M * (M + 1))) else C.zero) := by
    cases Nat.decEq i j with
    | isTrue hij =>
      subst hij
      have hmod0 : (i + M - i) % M = 0 := by
        have h1 : i + M - i = M := by omega
        rw [h1, Nat.mod_self]
      simp only [hmod0, ↓reduceIte, ofNat_mul]
    | isFalse hij =>
      have hmodne : (j + M - i) % M ≠ 0 := by
        cases Nat.lt_or_gt_of_ne hij with
        | inl hlt =>
          have h1 : j + M - i = (j - i) + M := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        | inr hgt =>
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      simp only [hij, hmodne, ↓reduceIte, mul_zero]
  rw [hdiag]
  apply congrArg (rsub C _)
  -- Reindex s -> t = (s + M - i) % M via bijection on 0..M-1!
  have hneg : rsum C M (fun s => C.mul (C.neg (c ((s + M - i) % M))) (C.neg (c ((s + M - j) % M)))) =
      rsum C M (fun s => C.mul (c ((s + M - i) % M)) (c ((s + M - j) % M))) := by
    apply rsum_congr
    intro s _
    rw [neg_mul, mul_neg, neg_neg]
  rw [hneg]
  -- Split sum at i: s in 0..i-1 and s in i..M-1, matching (s + M - i) % M
  let k := (j + M - i) % M
  have hklt : k < M := Nat.mod_lt _ (by omega)
  have hMsplit : M = i + (M - i) := by omega
  have hMsplit2 : M = (M - i) + i := by omega
  have hjk : (j + M) % M = (k + i) % M := by
    show (j + M) % M = ((j + M - i) % M + i) % M
    rw [Nat.mod_add_mod]
    have heq : j + M - i + i = j + M := by omega
    rw [heq]
  have hcancel_j : ∀ a b : Nat, (a + j) % M = (b + j) % M → a % M = b % M := by
    intro a b hab
    have h3 : (a + j + (M - j)) % M = (b + j + (M - j)) % M := by
      rw [Nat.add_mod (a + j), hab, ← Nat.add_mod (b + j)]
    have ha : a + j + (M - j) = a + M := by omega
    have hb : b + j + (M - j) = b + M := by omega
    rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right] at h3
    exact h3
  have hA : rsum C (M - i) (fun t => C.mul (c ((i + t + M - i) % M)) (c ((i + t + M - j) % M))) =
      rsum C (M - i) (fun t => C.mul (c t) (c ((t + M - k) % M))) := by
    apply rsum_congr
    intro t ht
    have h1 : (i + t + M - i) % M = t := by
      have ha : i + t + M - i = t + M := by omega
      rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i + t + M - j) % M = (t + M - k) % M := by
      apply hcancel_j
      have hL : i + t + M - j + j = t + i + M := by omega
      rw [hL, Nat.add_mod_right]
      have hR : (t + M - k + j) % M = (t + M - k + (k + i)) % M := by
        calc (t + M - k + j) % M
            = ((t + M - k) + (j + M)) % M := by
                have ha : t + M - k + (j + M) = (t + M - k + j) + M := by omega
                rw [ha, Nat.add_mod_right]
          _ = (((t + M - k) % M) + ((j + M) % M)) % M := Nat.add_mod _ _ _
          _ = (((t + M - k) % M) + ((k + i) % M)) % M := by rw [hjk]
          _ = (t + M - k + (k + i)) % M := (Nat.add_mod _ _ _).symm
      rw [hR]
      have ha : t + M - k + (k + i) = (t + i) + M := by omega
      rw [ha, Nat.add_mod_right]
    rw [h1, h2]
  have hB : rsum C i (fun t => C.mul (c ((t + M - i) % M)) (c ((t + M - j) % M))) =
      rsum C i (fun t => C.mul (c (M - i + t)) (c ((M - i + t + M - k) % M))) := by
    apply rsum_congr
    intro t ht
    have h1 : (t + M - i) % M = M - i + t := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 : (t + M - j) % M = (M - i + t + M - k) % M := by
      apply hcancel_j
      have hL : t + M - j + j = t + M := by omega
      rw [hL, Nat.add_mod_right]
      have hR : (M - i + t + M - k + j) % M = (M - i + t + M - k + (k + i)) % M := by
        calc (M - i + t + M - k + j) % M
            = ((M - i + t + M - k) + (j + M)) % M := by
                have ha : M - i + t + M - k + (j + M) = (M - i + t + M - k + j) + M := by omega
                rw [ha, Nat.add_mod_right]
          _ = (((M - i + t + M - k) % M) + ((j + M) % M)) % M := Nat.add_mod _ _ _
          _ = (((M - i + t + M - k) % M) + ((k + i) % M)) % M := by rw [hjk]
          _ = (M - i + t + M - k + (k + i)) % M := (Nat.add_mod _ _ _).symm
      rw [hR]
      have ha : M - i + t + M - k + (k + i) = (t + M) + M := by omega
      rw [ha, Nat.add_mod_right, Nat.add_mod_right]
    rw [h1, h2]
  calc rsum C M (fun s => C.mul (c ((s + M - i) % M)) (c ((s + M - j) % M)))
      = rsum C (i + (M - i)) (fun s => C.mul (c ((s + M - i) % M)) (c ((s + M - j) % M))) :=
          congrArg (fun n => rsum C n _) hMsplit
    _ = C.add (rsum C i (fun s => C.mul (c ((s + M - i) % M)) (c ((s + M - j) % M))))
              (rsum C (M - i) (fun t => C.mul (c ((i + t + M - i) % M)) (c ((i + t + M - j) % M)))) :=
          rsum_split C i (M - i) _
    _ = C.add (rsum C (M - i) (fun t => C.mul (c ((i + t + M - i) % M)) (c ((i + t + M - j) % M))))
              (rsum C i (fun s => C.mul (c ((s + M - i) % M)) (c ((s + M - j) % M)))) :=
          C.add_comm _ _
    _ = C.add (rsum C (M - i) (fun t => C.mul (c t) (c ((t + M - k) % M))))
              (rsum C i (fun t => C.mul (c (M - i + t)) (c ((M - i + t + M - k) % M)))) := by
          rw [hA, hB]
    _ = rsum C ((M - i) + i) (fun s => C.mul (c s) (c ((s + M - k) % M))) :=
          (rsum_split C (M - i) i _).symm
    _ = rsum C M (fun s => C.mul (c s) (c ((s + M - k) % M))) :=
          congrArg (fun n => rsum C n _) hMsplit2.symm

/-- Theorem A1.7 (Universal All-Even-N Schur Complement Entry Closed Form):
    In ANY commutative ring R with primitive (2M)-th root zeta (M >= 1, M cancellative),
    xi = zeta^2, zetaInv = rinv 0, xiInv = zetaInv^2, and couplings c_j satisfying
    (1 - r_j)^2 * c_j = -4 * r_j, the exact M x M matrix Schur complement entries
    tildeS_k = clearedSchurRowC C M c k (= M^2 * (M + 1) * S_{2M}(0, k)) satisfy:
      (1) Diagonal entry k = 0:  3 * tildeS_0 = M^2 * (2*M^2 + 6*M + 1),
      (2) Off-diagonal 1 <= k < M: (2 - (xi^k + xiInv^k)) * tildeS_k = -8 * M^2,
      (3) Odd-ring couplings 0 <= j < M: (2 - (r_j + rinv_j)) * c_j = 4. -/
theorem all_even_n_schur_entry_closed_form {R : Type} (C : CRing R) (M : Nat) (hM : 1 ≤ M)
    (zeta xi : R) (c : Nat → R) (rinv : Nat → R)
    (hxi : xi = C.mul zeta zeta)
    (hzetaM : rpow C zeta M = C.neg C.one)
    (hxi_cancel : ∀ d : Nat, 0 < d → d < M →
      ∀ z : R, C.mul (rsub C C.one (rpow C xi d)) z = C.zero → z = C.zero)
    (hr_cancel : ∀ j : Nat, j < M →
      ∀ a b : R,
        let rj := C.mul zeta (rpow C xi j)
        C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) a =
        C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) b → a = b)
    (hc : ∀ j : Nat, j < M →
      let rj := C.mul zeta (rpow C xi j)
      C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) (c j) =
      C.neg (C.mul (ofInt C 4) rj))
    (hrinv : ∀ j : Nat, j < M → C.mul (C.mul zeta (rpow C xi j)) (rinv j) = C.one)
    (hM_cancel : ∀ z : R, C.mul (ofNat C M) z = C.zero → z = C.zero) :
    let zetaInv := rinv 0
    let xiInv := C.mul zetaInv zetaInv
    (C.mul (ofNat C 3) (clearedSchurRowC C M c 0) =
      ofNat C (M * M * (2 * M * M + 6 * M + 1))) ∧
    (∀ k : Nat, 1 ≤ k → k < M →
      C.mul (rsub C (ofInt C 2) (C.add (rpow C xi k) (rpow C xiInv k)))
            (clearedSchurRowC C M c k) =
      ofInt C (-(8 * ((M * M : Nat) : Int)))) ∧
    (∀ j : Nat, j < M →
      let rj := C.mul zeta (rpow C xi j)
      C.mul (rsub C (ofInt C 2) (C.add rj (rinv j))) (c j) = ofInt C 4) := by
  intro zetaInv xiInv
  have hzeta_inv : C.mul zeta zetaInv = C.one := by
    have h0 := hrinv 0 (by omega)
    simp only [rpow, mul_one] at h0
    exact h0
  have hxi_inv : C.mul xi xiInv = C.one := by
    show C.mul xi (C.mul zetaInv zetaInv) = C.one
    rw [hxi]
    calc C.mul (C.mul zeta zeta) (C.mul zetaInv zetaInv)
        = C.mul (C.mul zeta zetaInv) (C.mul zeta zetaInv) := by
            rw [C.mul_assoc, ← C.mul_assoc zeta zetaInv zetaInv, C.mul_comm zeta zetaInv,
                C.mul_assoc zetaInv zeta zetaInv, ← C.mul_assoc, C.mul_comm zeta zetaInv,
                C.mul_assoc]
      _ = C.one := by rw [hzeta_inv, C.one_mul]
  have hxiM : rpow C xi M = C.one := by
    rw [hxi, mul_rpow, hzetaM, neg_mul, mul_neg, C.one_mul, neg_neg]
  have hrroot : ∀ j : Nat, rpow C (C.mul zeta (rpow C xi j)) M = C.neg C.one := by
    intro j
    rw [mul_rpow, hzetaM, ← rpow_mul, Nat.mul_comm j M, rpow_mul, hxiM, rpow_one_base, mul_one]
  have hrinv_eq : ∀ j : Nat, j < M → rinv j = C.mul zetaInv (rpow C xiInv j) := by
    intro j hj
    have hprod : C.mul (C.mul zeta (rpow C xi j)) (C.mul zetaInv (rpow C xiInv j)) = C.one := by
      calc C.mul (C.mul zeta (rpow C xi j)) (C.mul zetaInv (rpow C xiInv j))
          = C.mul (C.mul zeta zetaInv) (C.mul (rpow C xi j) (rpow C xiInv j)) := by
              rw [C.mul_assoc, ← C.mul_assoc (rpow C xi j) zetaInv, C.mul_comm (rpow C xi j) zetaInv,
                  C.mul_assoc zetaInv, ← C.mul_assoc]
        _ = C.mul C.one (rpow C (C.mul xi xiInv) j) := by rw [hzeta_inv, ← mul_rpow C xi xiInv j]
        _ = C.one := by rw [hxi_inv, rpow_one_base, C.one_mul]
    calc rinv j
        = C.mul C.one (rinv j) := (C.one_mul _).symm
      _ = C.mul (C.mul (C.mul zetaInv (rpow C xiInv j)) (C.mul zeta (rpow C xi j))) (rinv j) := by
            rw [C.mul_comm (C.mul zetaInv (rpow C xiInv j)), hprod]
      _ = C.mul (C.mul zetaInv (rpow C xiInv j)) (C.mul (C.mul zeta (rpow C xi j)) (rinv j)) :=
            C.mul_assoc _ _ _
      _ = C.mul zetaInv (rpow C xiInv j) := by rw [hrinv j hj, mul_one]
  have ⟨hsum_c, hdft_neg⟩ :=
    all_even_n_csc_sum_rule_and_dft C M hM zeta xi c rinv hxi hzetaM hxi_cancel hr_cancel hc hrinv
  -- Step 1: Positive-power DFT equals negative-power DFT: sum c_j * r_j^m = M * (M - 2m)
  have hdft_pos : ∀ m : Nat, m < M →
      rsum C M (fun j => C.mul (c j) (rpow C (C.mul zeta (rpow C xi j)) m)) =
      C.mul (ofNat C M) (ofInt C ((M : Int) - 2 * (m : Int))) := by
    intro m hm
    cases m with
    | zero =>
      have hc0 : rsum C M (fun j => C.mul (c j) (rpow C (C.mul zeta (rpow C xi j)) 0)) = rsum C M c := by
        apply rsum_congr; intro j _; simp only [rpow, mul_one]
      rw [hc0, hsum_c]
      have hsub0 : (M : Int) - 2 * ((0 : Nat) : Int) = (M : Int) := by omega
      rw [hsub0]
      show ofNat C (M * M) = C.mul (ofNat C M) (ofNat C M)
      rw [ofNat_mul]
    | succ m' =>
      let e := M - (m' + 1)
      have he_lt : e < M := by omega
      have hterm : ∀ j : Nat, j < M →
          rpow C (C.mul zeta (rpow C xi j)) (m' + 1) = C.neg (rpow C (rinv j) e) := by
        intro j hj
        let rj := C.mul zeta (rpow C xi j)
        have hsumM : (m' + 1) + e = M := by omega
        have hmul1 : C.mul (rpow C rj (m' + 1)) (rpow C rj e) = C.neg C.one := by
          rw [← rpow_add, hsumM, hrroot j]
        have hinv_e : C.mul (rpow C rj e) (rpow C (rinv j) e) = C.one := by
          rw [← mul_rpow, hrinv j hj, rpow_one_base]
        calc rpow C rj (m' + 1)
            = C.mul (rpow C rj (m' + 1)) C.one := (mul_one C _).symm
          _ = C.mul (rpow C rj (m' + 1)) (C.mul (rpow C rj e) (rpow C (rinv j) e)) := by rw [hinv_e]
          _ = C.mul (C.mul (rpow C rj (m' + 1)) (rpow C rj e)) (rpow C (rinv j) e) := (C.mul_assoc _ _ _).symm
          _ = C.mul (C.neg C.one) (rpow C (rinv j) e) := by rw [hmul1]
          _ = C.neg (rpow C (rinv j) e) := by rw [neg_mul, C.one_mul]
      have hcongr : rsum C M (fun j => C.mul (c j) (rpow C (C.mul zeta (rpow C xi j)) (m' + 1))) =
          C.neg (rsum C M (fun j => C.mul (c j) (rpow C (rinv j) e))) := by
        have h1 : C.neg (rsum C M (fun j => C.mul (c j) (rpow C (rinv j) e))) =
            rsum C M (fun j => C.mul (C.neg C.one) (C.mul (c j) (rpow C (rinv j) e))) := by
          rw [← rsum_mul_left, neg_mul, C.one_mul]
        rw [h1]
        apply rsum_congr
        intro j hj
        rw [hterm j hj, mul_neg, neg_mul, C.one_mul]
      rw [hcongr, hdft_neg e he_lt, ← mul_neg, ← ofInt_neg]
      have hint : -((M : Int) - 2 * (e : Int)) = (M : Int) - 2 * ((m' + 1 : Nat) : Int) := by omega
      rw [hint]
  -- Step 2: DFT of B_k = sum_s c_s * c_{(s+M-k)%M} is M^2 * (M - 2m)^2
  let B : Nat → R := fun k => rsum C M (fun s => C.mul (c s) (c ((s + M - k) % M)))
  have hB_dft : ∀ m : Nat, m < M →
      rsum C M (fun k => C.mul (B k) (rpow C xiInv (k * m))) =
      C.mul (ofNat C (M * M)) (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)))) := by
    intro m hm
    have hprod_eq :
        C.mul (rsum C M (fun s => C.mul (c s) (rpow C (rinv s) m)))
              (rsum C M (fun t => C.mul (c t) (rpow C (C.mul zeta (rpow C xi t)) m))) =
        C.mul (ofNat C (M * M)) (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)))) := by
      rw [hdft_neg m hm, hdft_pos m hm, ofNat_mul, ofInt_mul]
      rw [C.mul_assoc, ← C.mul_assoc (ofInt C ((M : Int) - 2 * (m : Int))) (ofNat C M),
          C.mul_comm (ofInt C ((M : Int) - 2 * (m : Int))) (ofNat C M),
          C.mul_assoc (ofNat C M), ← C.mul_assoc]
    rw [← hprod_eq]
    rw [rsum_mul_right]
    have hexpand : rsum C M (fun s => C.mul (C.mul (c s) (rpow C (rinv s) m))
                                            (rsum C M (fun t => C.mul (c t) (rpow C (C.mul zeta (rpow C xi t)) m)))) =
        rsum C M (fun s => rsum C M (fun k =>
          C.mul (C.mul (c s) (c ((s + M - k) % M))) (rpow C xiInv (k * m)))) := by
      apply rsum_congr
      intro s hs
      rw [rsum_mul_left]
      rw [← rsum_reindex_sub C M s hs]
      apply rsum_congr
      intro k hk
      let t := (s + M - k) % M
      have ht : t < M := Nat.mod_lt _ (by omega)
      have hpair : C.mul (rinv s) (C.mul zeta (rpow C xi t)) = rpow C xiInv k := by
        rw [hrinv_eq s hs]
        have hzz : C.mul (C.mul zetaInv (rpow C xiInv s)) (C.mul zeta (rpow C xi t)) =
            C.mul (rpow C xiInv s) (rpow C xi t) := by
          calc C.mul (C.mul zetaInv (rpow C xiInv s)) (C.mul zeta (rpow C xi t))
              = C.mul (C.mul zetaInv zeta) (C.mul (rpow C xiInv s) (rpow C xi t)) := by
                  rw [C.mul_assoc, ← C.mul_assoc (rpow C xiInv s) zeta, C.mul_comm (rpow C xiInv s) zeta,
                      C.mul_assoc zeta, ← C.mul_assoc]
            _ = C.mul (rpow C xiInv s) (rpow C xi t) := by rw [C.mul_comm zetaInv zeta, hzeta_inv, C.one_mul]
        rw [hzz]
        cases Nat.decLe k s with
        | isTrue hks =>
          have ht_eq : t = s - k := by
            show (s + M - k) % M = s - k
            have h1 : s + M - k = (s - k) + M := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hs_eq : s = k + t := by omega
          rw [hs_eq, rpow_add, C.mul_assoc, ← mul_rpow, C.mul_comm xiInv xi, hxi_inv, rpow_one_base, mul_one]
        | isFalse hks =>
          have ht_eq : t = s + M - k := by
            show (s + M - k) % M = s + M - k
            exact Nat.mod_eq_of_lt (by omega)
          have hsum : t + k = s + M := by omega
          calc C.mul (rpow C xiInv s) (rpow C xi t)
              = C.mul (C.mul (rpow C xiInv s) (rpow C xi t)) C.one := (mul_one C _).symm
            _ = C.mul (C.mul (rpow C xiInv s) (rpow C xi t)) (C.mul (rpow C xi k) (rpow C xiInv k)) := by
                  rw [← mul_rpow, hxi_inv, rpow_one_base]
            _ = C.mul (C.mul (rpow C xiInv s) (rpow C xi (t + k))) (rpow C xiInv k) := by
                  rw [rpow_add, ← C.mul_assoc (rpow C xiInv s), C.mul_assoc (C.mul (rpow C xiInv s) (rpow C xi t))]
            _ = C.mul (C.mul (rpow C xiInv s) (C.mul (rpow C xi s) (rpow C xi M))) (rpow C xiInv k) := by
                  rw [hsum, rpow_add]
            _ = C.mul (C.mul (rpow C xiInv s) (rpow C xi s)) (rpow C xiInv k) := by rw [hxiM, mul_one]
            _ = rpow C xiInv k := by rw [← mul_rpow, C.mul_comm xiInv xi, hxi_inv, rpow_one_base, C.one_mul]
      calc C.mul (C.mul (c s) (rpow C (rinv s) m)) (C.mul (c t) (rpow C (C.mul zeta (rpow C xi t)) m))
          = C.mul (C.mul (c s) (c t)) (C.mul (rpow C (rinv s) m) (rpow C (C.mul zeta (rpow C xi t)) m)) := by
              rw [C.mul_assoc, ← C.mul_assoc (rpow C (rinv s) m) (c t), C.mul_comm (rpow C (rinv s) m) (c t),
                  C.mul_assoc (c t), ← C.mul_assoc]
        _ = C.mul (C.mul (c s) (c t)) (rpow C (C.mul (rinv s) (C.mul zeta (rpow C xi t))) m) := by
              rw [← mul_rpow C (rinv s) (C.mul zeta (rpow C xi t)) m]
        _ = C.mul (C.mul (c s) (c t)) (rpow C xiInv (k * m)) := by
              rw [hpair, ← rpow_mul]
    rw [hexpand, rsum_swap]
    apply rsum_congr
    intro k _
    rw [rsum_mul_right]
  -- Step 3: Invert the DFT to get B_{k0} = M * sum_m (M - 2m)^2 * xi^{k0 * m}
  have hB_eq : ∀ k0 : Nat, k0 < M →
      B k0 = C.mul (ofNat C M) (rsum C M (fun m =>
        C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
              (rpow C xi (k0 * m)))) := by
    intro k0 hk0
    have hinv_sum :
        C.mul (ofNat C M) (B k0) =
        C.mul (ofNat C (M * M)) (rsum C M (fun m =>
          C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                (rpow C xi (k0 * m)))) := by
      have hR : C.mul (ofNat C (M * M)) (rsum C M (fun m =>
            C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                  (rpow C xi (k0 * m)))) =
          rsum C M (fun m => C.mul (rsum C M (fun k => C.mul (B k) (rpow C xiInv (k * m))))
                                   (rpow C xi (k0 * m))) := by
        rw [rsum_mul_left]
        apply rsum_congr
        intro m hm
        rw [hB_dft m hm, C.mul_assoc]
      rw [hR]
      have hswap : rsum C M (fun m => C.mul (rsum C M (fun k => C.mul (B k) (rpow C xiInv (k * m))))
                                            (rpow C xi (k0 * m))) =
          rsum C M (fun k => C.mul (B k) (rsum C M (fun m =>
            C.mul (rpow C xiInv (k * m)) (rpow C xi (k0 * m))))) := by
        have h1 : rsum C M (fun m => C.mul (rsum C M (fun k => C.mul (B k) (rpow C xiInv (k * m))))
                                           (rpow C xi (k0 * m))) =
            rsum C M (fun m => rsum C M (fun k =>
              C.mul (B k) (C.mul (rpow C xiInv (k * m)) (rpow C xi (k0 * m))))) := by
          apply rsum_congr
          intro m _
          rw [rsum_mul_right]
          apply rsum_congr
          intro k _
          exact C.mul_assoc _ _ _
        rw [h1, rsum_swap]
        apply rsum_congr
        intro k _
        rw [rsum_mul_left]
      rw [hswap]
      have horth_k : ∀ k : Nat, k < M →
          C.mul (B k) (rsum C M (fun m => C.mul (rpow C xiInv (k * m)) (rpow C xi (k0 * m)))) =
          (if k = k0 then C.mul (ofNat C M) (B k0) else C.zero) := by
        intro k hk
        cases Nat.decEq k k0 with
        | isTrue heq =>
          subst heq
          simp only [↓reduceIte]
          have h1 : rsum C M (fun m => C.mul (rpow C xiInv (k * m)) (rpow C xi (k * m))) = ofNat C M := by
            have hc1 : rsum C M (fun m => C.mul (rpow C xiInv (k * m)) (rpow C xi (k * m))) =
                rsum C M (fun _ => C.one) := by
              apply rsum_congr
              intro m _
              rw [← mul_rpow, C.mul_comm xiInv xi, hxi_inv, rpow_one_base]
            rw [hc1, rsum_const, mul_one]
          rw [h1, C.mul_comm]
        | isFalse hne =>
          simp only [hne, ↓reduceIte]
          let d := (k0 + M - k) % M
          have hd0 : 0 < d := by
            cases Nat.lt_or_gt_of_ne hne with
            | inl hlt =>
              have h1 : k0 + M - k = (k0 - k) + M := by omega
              show 0 < (k0 + M - k) % M
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            | inr hgt =>
              show 0 < (k0 + M - k) % M
              rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hdM : d < M := Nat.mod_lt _ (by omega)
          have hstep_base : C.mul (rpow C xiInv k) (rpow C xi k0) = rpow C xi d := by
            cases Nat.decLe k k0 with
            | isTrue hle =>
              have hd_eq : d = k0 - k := by
                show (k0 + M - k) % M = k0 - k
                have h1 : k0 + M - k = (k0 - k) + M := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hk0_eq : k0 = k + d := by omega
              rw [hk0_eq, rpow_add, ← C.mul_assoc, ← mul_rpow, C.mul_comm xiInv xi, hxi_inv,
                  rpow_one_base, C.one_mul]
            | isFalse hle =>
              have hd_eq : d = k0 + M - k := by
                show (k0 + M - k) % M = k0 + M - k
                exact Nat.mod_eq_of_lt (by omega)
              have hk0_eq : k0 + M = k + d := by omega
              calc C.mul (rpow C xiInv k) (rpow C xi k0)
                  = C.mul (rpow C xiInv k) (C.mul (rpow C xi k0) (rpow C xi M)) := by rw [hxiM, mul_one]
                _ = C.mul (rpow C xiInv k) (rpow C xi (k + d)) := by rw [← rpow_add, hk0_eq]
                _ = rpow C xi d := by
                      rw [rpow_add, ← C.mul_assoc, ← mul_rpow, C.mul_comm xiInv xi, hxi_inv,
                          rpow_one_base, C.one_mul]
          have hgeom0 : rsum C M (fun m => C.mul (rpow C xiInv (k * m)) (rpow C xi (k0 * m))) = C.zero := by
            have hcongr : rsum C M (fun m => C.mul (rpow C xiInv (k * m)) (rpow C xi (k0 * m))) =
                geomSum C M (rpow C xi d) := by
              apply rsum_congr
              intro m _
              rw [rpow_mul, rpow_mul, ← mul_rpow, hstep_base]
            rw [hcongr]
            apply root_geom_sum_zero C M (rpow C xi d)
            · rw [← rpow_mul, Nat.mul_comm d M, rpow_mul, hxiM, rpow_one_base]
            · exact hxi_cancel d hd0 hdM
          rw [hgeom0, mul_zero]
      rw [rsum_congr C M _ _ horth_k, rsum_delta C M k0 _ hk0]
    -- Cancel M using hM_cancel!
    have hdiff0 : C.mul (ofNat C M)
        (rsub C (B k0) (C.mul (ofNat C M) (rsum C M (fun m =>
          C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                (rpow C xi (k0 * m)))))) = C.zero := by
      rw [mul_rsub, ← C.mul_assoc, ← ofNat_mul, hinv_sum]
      simp only [rsub, C.add_neg]
    have hsub0 := hM_cancel _ hdiff0
    have hadd := congrArg (fun z => C.add z (C.mul (ofNat C M) (rsum C M (fun m =>
          C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                (rpow C xi (k0 * m)))))) hsub0
    simp only [rsub, C.zero_add] at hadd
    rw [C.add_assoc, neg_add, add_zero] at hadd
    exact hadd
  -- Step 4: Express clearedSchurRowC C M c k0 = M * ((2M + 1)*G(M, xi^k0) + 4*K(M, xi^k0))
  have hS_decomp : ∀ k0 : Nat, k0 < M →
      clearedSchurRowC C M c k0 =
      C.mul (ofNat C M) (C.add (C.mul (ofInt C (2 * (M : Int) + 1)) (geomSum C M (rpow C xi k0)))
                               (C.mul (ofInt C 4) (schurPoly C M (rpow C xi k0)))) := by
    intro k0 hk0
    have hdelta_geom : (if k0 = 0 then ofNat C (M * (M + 1) * (M * (M + 1))) else C.zero) =
        C.mul (ofNat C M) (rsum C M (fun m =>
          C.mul (ofInt C (((M : Int) + 1) * ((M : Int) + 1))) (rpow C xi (k0 * m)))) := by
      cases Nat.decEq k0 0 with
      | isTrue hk00 =>
        subst hk00
        simp only [↓reduceIte, Nat.zero_mul, rpow]
        have hcongr : rsum C M (fun _ => C.mul (ofInt C (((M : Int) + 1) * ((M : Int) + 1))) C.one) =
            C.mul (ofNat C M) (ofInt C (((M : Int) + 1) * ((M : Int) + 1))) := by
          rw [rsum_congr C M _ (fun _ => ofInt C (((M : Int) + 1) * ((M : Int) + 1))) (fun _ _ => mul_one C _)]
          rw [rsum_const]
        rw [hcongr]
        have hnat : ofInt C (((M : Int) + 1) * ((M : Int) + 1)) = ofNat C ((M + 1) * (M + 1)) := by
          show ofInt C (Int.ofNat ((M + 1) * (M + 1))) = ofNat C ((M + 1) * (M + 1))
          rfl
        rw [hnat, ← ofNat_mul, ← ofNat_mul]
        have heq : M * (M + 1) * (M * (M + 1)) = M * (M * ((M + 1) * (M + 1))) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
        rw [heq]
      | isFalse hk0ne =>
        simp only [hk0ne, ↓reduceIte]
        rw [← rsum_mul_left]
        have hgeom0 : rsum C M (fun m => rpow C xi (k0 * m)) = C.zero := by
          have hc1 : rsum C M (fun m => rpow C xi (k0 * m)) = geomSum C M (rpow C xi k0) := by
            apply rsum_congr; intro m _; exact rpow_mul C xi k0 m
          rw [hc1]
          apply root_geom_sum_zero C M (rpow C xi k0)
          · rw [← rpow_mul, Nat.mul_comm k0 M, rpow_mul, hxiM, rpow_one_base]
          · exact hxi_cancel k0 (by omega) hk0
        rw [hgeom0, mul_zero, mul_zero]
    show rsub C (if k0 = 0 then ofNat C (M * (M + 1) * (M * (M + 1))) else C.zero) (B k0) = _
    rw [hdelta_geom, hB_eq k0 hk0, ← mul_rsub]
    apply congrArg (C.mul (ofNat C M))
    have hdiff_sum :
        rsub C (rsum C M (fun m => C.mul (ofInt C (((M : Int) + 1) * ((M : Int) + 1))) (rpow C xi (k0 * m))))
               (rsum C M (fun m => C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                                         (rpow C xi (k0 * m)))) =
        rsum C M (fun m => C.mul (ofInt C ((2 * (M : Int) + 1) + 4 * (m : Int) * ((M : Int) - (m : Int))))
                                 (rpow C xi (k0 * m))) := by
      have hneg_sum : C.neg (rsum C M (fun m => C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                                                       (rpow C xi (k0 * m)))) =
          rsum C M (fun m => C.neg (C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                                          (rpow C xi (k0 * m)))) := by
        have h1 : C.neg (rsum C M (fun m => C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                                                   (rpow C xi (k0 * m)))) =
            rsum C M (fun m => C.mul (C.neg C.one) (C.mul (ofInt C (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))))
                                                          (rpow C xi (k0 * m)))) := by
          rw [← rsum_mul_left, neg_mul, C.one_mul]
        rw [h1]
        apply rsum_congr
        intro m _
        rw [neg_mul, C.one_mul]
      simp only [rsub]
      rw [hneg_sum, ← rsum_add]
      apply rsum_congr
      intro m _
      rw [← neg_mul, ← right_distrib, ← ofInt_neg, ← ofInt_add]
      have ⟨he1, he2⟩ := all_even_n_schur_eigenvalue_identity (M : Int) (m : Int)
      have hint : ((M : Int) + 1) * ((M : Int) + 1) + -(((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))) =
          (2 * (M : Int) + 1) + 4 * (m : Int) * ((M : Int) - (m : Int)) := by omega
      rw [hint]
    rw [hdiff_sum]
    simp only [geomSum, schurPoly]
    rw [rsum_mul_left, rsum_mul_left, ← rsum_add]
    apply rsum_congr
    intro m hm
    rw [ofInt_add, right_distrib, rpow_mul]
    apply congrArg (C.add _)
    have hnat_m : ofInt C (4 * (m : Int) * ((M : Int) - (m : Int))) =
        C.mul (ofInt C 4) (ofNat C (m * (M - m))) := by
      have hcast : ((m * (M - m) : Nat) : Int) = (m : Int) * ((M : Int) - (m : Int)) := by
        rw [Int.natCast_mul, Int.ofNat_sub (by omega)]
      rw [Int.mul_assoc, ← hcast, ofInt_mul]
      rfl
    rw [hnat_m, C.mul_assoc]
  -- Now prove all 3 conclusions!
  refine ⟨?_, ?_, ?_⟩
  · -- Conclusion 1: k = 0 -> 3 * tildeS_0 = M^2 * (2*M^2 + 6*M + 1)
    rw [hS_decomp 0 (by omega)]
    simp only [rpow]
    have hG1 : geomSum C M C.one = ofNat C M := by
      simp only [geomSum]
      rw [rsum_congr C M _ (fun _ => C.one) (fun m _ => rpow_one_base C m), rsum_const, mul_one]
    have hK1 : C.mul (ofNat C 6) (schurPoly C M C.one) =
        ofInt C ((M : Int) * ((M : Int) * (M : Int) - 1)) := by
      have hKsum : schurPoly C M C.one = ofInt C (isum M (fun m => (m : Int) * ((M : Int) - (m : Int)))) := by
        simp only [schurPoly]
        have hc1 : rsum C M (fun m => C.mul (ofNat C (m * (M - m))) (rpow C C.one m)) =
            rsum C M (fun m => ofInt C ((m : Int) * ((M : Int) - (m : Int)))) := by
          apply rsum_congr
          intro m hm
          rw [rpow_one_base, mul_one]
          have hcast : ((m * (M - m) : Nat) : Int) = (m : Int) * ((M : Int) - (m : Int)) := by
            rw [Int.natCast_mul, Int.ofNat_sub (by omega)]
          rw [← hcast]
          rfl
        rw [hc1]
        have hlift : ∀ n : Nat, ∀ f : Nat → Int,
            rsum C n (fun m => ofInt C (f m)) = ofInt C (isum n f) := by
          intro n f
          induction n with
          | zero => rfl
          | succ n ih =>
            simp only [rsum, isum]
            rw [ih, ofInt_add]
        exact hlift M _
      rw [hKsum]
      show C.mul (ofInt C 6) (ofInt C _) = _
      rw [← ofInt_mul, faulhaber_m_sub_m_sum M]
    rw [hG1]
    rw [← C.mul_assoc, C.mul_comm (ofNat C 3) (ofNat C M), C.mul_assoc, C.left_distrib]
    have hterm1 : C.mul (ofNat C 3) (C.mul (ofInt C (2 * (M : Int) + 1)) (ofNat C M)) =
        C.mul (ofNat C M) (ofInt C (3 * (2 * (M : Int) + 1))) := by
      rw [C.mul_comm (ofInt C (2 * (M : Int) + 1)) (ofNat C M), ← C.mul_assoc,
          C.mul_comm (ofNat C 3) (ofNat C M), C.mul_assoc]
      apply congrArg (C.mul (ofNat C M))
      show C.mul (ofInt C 3) (ofInt C (2 * (M : Int) + 1)) = _
      rw [← ofInt_mul]
    have hterm2 : C.mul (ofNat C 3) (C.mul (ofInt C 4) (schurPoly C M C.one)) =
        C.mul (ofNat C M) (ofInt C (2 * ((M : Int) * (M : Int) - 1))) := by
      have h12 : C.mul (ofNat C 3) (ofInt C 4) = C.mul (ofInt C 2) (ofNat C 6) := by
        show C.mul (ofInt C 3) (ofInt C 4) = C.mul (ofInt C 2) (ofInt C 6)
        rw [← ofInt_mul, ← ofInt_mul]
        rfl
      rw [← C.mul_assoc, h12, C.mul_assoc, hK1]
      rw [← ofInt_mul]
      have heq : (2 : Int) * ((M : Int) * ((M : Int) * (M : Int) - 1)) =
          (M : Int) * (2 * ((M : Int) * (M : Int) - 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm 2 (M : Int), Int.mul_assoc]
      rw [heq, ofInt_mul]
      rfl
    rw [hterm1, hterm2, ← C.left_distrib (ofNat C M), ← ofInt_add,
        all_even_n_schur_diag_formula (M : Int), ← C.mul_assoc, ← ofNat_mul]
    have hnat2 : ofInt C (2 * ((M : Int) * (M : Int)) + 6 * (M : Int) + 1) =
        ofNat C (2 * M * M + 6 * M + 1) := by
      have hc : (2 * ((M : Int) * (M : Int)) + 6 * (M : Int) + 1) =
          ((2 * M * M + 6 * M + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]
        simp only [Int.mul_assoc]
        rfl
      rw [hc]; rfl
    rw [hnat2, ← ofNat_mul]
  · -- Conclusion 2: 1 <= k < M -> (2 - (xi^k + xiInv^k)) * tildeS_k = -8 * M^2
    intro k hk1 hkM
    rw [hS_decomp k hkM]
    have hG0 : geomSum C M (rpow C xi k) = C.zero := by
      apply root_geom_sum_zero C M (rpow C xi k)
      · rw [← rpow_mul, Nat.mul_comm k M, rpow_mul, hxiM, rpow_one_base]
      · exact hxi_cancel k hk1 hkM
    rw [hG0, mul_zero, C.zero_add]
    have hsq_rel : rsub C (ofInt C 2) (C.add (rpow C xi k) (rpow C xiInv k)) =
        C.neg (C.mul (rpow C xiInv k) (C.mul (rsub C C.one (rpow C xi k)) (rsub C C.one (rpow C xi k)))) := by
      rw [one_sub_sq, C.left_distrib, C.left_distrib, mul_one]
      have h1 : C.mul (rpow C xiInv k) (C.mul (ofInt C (-2)) (rpow C xi k)) = ofInt C (-2) := by
        rw [C.mul_comm (ofInt C (-2)), ← C.mul_assoc, ← mul_rpow, C.mul_comm xiInv xi, hxi_inv,
            rpow_one_base, C.one_mul]
      have h2 : C.mul (rpow C xiInv k) (C.mul (rpow C xi k) (rpow C xi k)) = rpow C xi k := by
        rw [← C.mul_assoc, ← mul_rpow, C.mul_comm xiInv xi, hxi_inv, rpow_one_base, C.one_mul]
      rw [h1, h2, neg_add_distrib, neg_add_distrib, ← ofInt_neg, Int.neg_neg]
      simp only [rsub]
      rw [neg_add_distrib, C.add_comm (C.neg (rpow C xiInv k)) (ofInt C 2),
          C.add_assoc (ofInt C 2), C.add_comm (C.neg (rpow C xiInv k))]
    rw [hsq_rel, neg_mul]
    have hrearr :
        C.mul (C.mul (rpow C xiInv k) (C.mul (rsub C C.one (rpow C xi k)) (rsub C C.one (rpow C xi k))))
              (C.mul (ofNat C M) (C.mul (ofInt C 4) (schurPoly C M (rpow C xi k)))) =
        C.mul (C.mul (rpow C xiInv k) (C.mul (ofNat C M) (ofInt C 4)))
              (C.mul (C.mul (rsub C C.one (rpow C xi k)) (rsub C C.one (rpow C xi k)))
                     (schurPoly C M (rpow C xi k))) := by
      rw [C.mul_assoc (rpow C xiInv k), ← C.mul_assoc (C.mul (rsub C C.one (rpow C xi k)) (rsub C C.one (rpow C xi k))) (ofNat C M),
          C.mul_comm (C.mul (rsub C C.one (rpow C xi k)) (rsub C C.one (rpow C xi k))) (ofNat C M),
          C.mul_assoc (ofNat C M), ← C.mul_assoc (C.mul (rsub C C.one (rpow C xi k)) (rsub C C.one (rpow C xi k))) (ofInt C 4),
          C.mul_comm (C.mul (rsub C C.one (rpow C xi k)) (rsub C C.one (rpow C xi k))) (ofInt C 4),
          C.mul_assoc (ofInt C 4), ← C.mul_assoc (ofNat C M), ← C.mul_assoc (rpow C xiInv k)]
    rw [hrearr]
    have hpow_k : rpow C (rpow C xi k) M = C.one := by
      rw [← rpow_mul, Nat.mul_comm k M, rpow_mul, hxiM, rpow_one_base]
    rw [schur_root_eval C M (rpow C xi k) hpow_k hG0]
    have hcancel_xi :
        C.mul (C.mul (rpow C xiInv k) (C.mul (ofNat C M) (ofInt C 4)))
              (C.mul (ofInt C (2 * (M : Int))) (rpow C xi k)) =
        ofInt C (8 * ((M * M : Nat) : Int)) := by
      calc C.mul (C.mul (rpow C xiInv k) (C.mul (ofNat C M) (ofInt C 4)))
                 (C.mul (ofInt C (2 * (M : Int))) (rpow C xi k))
          = C.mul (C.mul (rpow C xiInv k) (rpow C xi k))
                  (C.mul (C.mul (ofNat C M) (ofInt C 4)) (ofInt C (2 * (M : Int)))) := by
              rw [C.mul_comm (ofInt C (2 * (M : Int))) (rpow C xi k),
                  C.mul_assoc (rpow C xiInv k), ← C.mul_assoc (C.mul (ofNat C M) (ofInt C 4)),
                  C.mul_comm (C.mul (ofNat C M) (ofInt C 4)) (rpow C xi k),
                  C.mul_assoc (rpow C xi k), ← C.mul_assoc (rpow C xiInv k)]
        _ = C.mul C.one (C.mul (C.mul (ofInt C (M : Int)) (ofInt C 4)) (ofInt C (2 * (M : Int)))) := by
              rw [← mul_rpow, C.mul_comm xiInv xi, hxi_inv, rpow_one_base]; rfl
        _ = ofInt C (8 * ((M * M : Nat) : Int)) := by
              rw [C.one_mul, ← ofInt_mul, ← ofInt_mul]
              have hint : (M : Int) * 4 * (2 * (M : Int)) = 8 * ((M * M : Nat) : Int) := by
                rw [Int.natCast_mul]
                have h42 : (4 : Int) * 2 = 8 := rfl
                calc (M : Int) * 4 * (2 * (M : Int))
                    = ((4 : Int) * 2) * ((M : Int) * (M : Int)) := by
                        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
                  _ = 8 * ((M : Int) * (M : Int)) := by rw [h42]
              rw [hint]
    rw [hcancel_xi, ← ofInt_neg]
  · -- Conclusion 3: 0 <= j < M -> (2 - (r_j + rinv_j)) * c_j = 4
    intro j hj rj
    have hsq_rel : rsub C (ofInt C 2) (C.add rj (rinv j)) =
        C.neg (C.mul (rinv j) (C.mul (rsub C C.one rj) (rsub C C.one rj))) := by
      rw [one_sub_sq, C.left_distrib, C.left_distrib, mul_one]
      have h1 : C.mul (rinv j) (C.mul (ofInt C (-2)) rj) = ofInt C (-2) := by
        rw [C.mul_comm (ofInt C (-2)), ← C.mul_assoc, C.mul_comm (rinv j) rj, hrinv j hj, C.one_mul]
      have h2 : C.mul (rinv j) (C.mul rj rj) = rj := by
        rw [← C.mul_assoc, C.mul_comm (rinv j) rj, hrinv j hj, C.one_mul]
      rw [h1, h2, neg_add_distrib, neg_add_distrib, ← ofInt_neg, Int.neg_neg]
      simp only [rsub]
      rw [neg_add_distrib, C.add_comm (C.neg (rinv j)) (ofInt C 2),
          C.add_assoc (ofInt C 2), C.add_comm (C.neg (rinv j))]
    rw [hsq_rel, neg_mul, C.mul_assoc, hc j hj, mul_neg, neg_neg,
        C.mul_comm (ofInt C 4) rj, ← C.mul_assoc, C.mul_comm (rinv j) rj, hrinv j hj, C.one_mul]

/-- NonVacuity witness for Part A1 (evaluated directly in Int). -/
theorem nonvacuity_poly_identity :
    (oddRingPoly intCRing 6 2 = -138) ∧
    (schurPoly intCRing 6 2 = 402) ∧
    (6 * isum 6 (fun m => (m : Int) * (6 - (m : Int))) = 210) ∧
    ((6 + 1 : Int) * (6 + 1) - (6 - 2 * 2) * (6 - 2 * 2) = 45) :=
  ⟨rfl, rfl, rfl, rfl⟩

end SchurSteklov.PolyIdentity
