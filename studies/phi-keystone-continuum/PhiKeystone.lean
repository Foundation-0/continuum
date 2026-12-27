import Init

/- Integer coordinates in the ordered basis (1, φ).
   The statements use no choice of decimal approximation. -/
namespace PhiKeystone

abbrev Pair := Int × Int
def one : Pair := (1, 0)
def phi : Pair := (0, 1)
def invPhi : Pair := (-1, 1)
def add (x y : Pair) : Pair := (x.1+y.1, x.2+y.2)
def mul (x y : Pair) : Pair :=
  (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1+x.2*y.2)
def norm (x : Pair) : Int := x.1*x.1+x.1*x.2-x.2*x.2
def conj (x : Pair) : Pair := (x.1+x.2, -x.2)

theorem golden : mul phi phi = add phi one := by decide
theorem unit : mul phi invPhi = one ∧ mul invPhi phi = one := by decide
theorem norm_mul (x y : Pair) : norm (mul x y) = norm x * norm y := by
  unfold norm mul
  simp only
  grind
theorem invStep (a b : Int) : mul (a,b) invPhi = (b-a,a) := by
  simp [mul, invPhi]; omega
theorem roundTrip (x : Pair) :
    mul (mul x phi) invPhi = x ∧ mul (mul x invPhi) phi = x := by
  obtain ⟨a,b⟩ := x
  simp [mul, phi, invPhi]; omega

/-- Both trades preserve the value at any Laurent scale w. -/
theorem carry (w : Pair) :
    add w (mul w phi) = mul (mul w phi) phi ∧
    add w w = add (mul w phi) (mul (mul w invPhi) invPhi) := by
  simp [mul, add, phi, invPhi]; omega

/-- A carry after an arbitrary prefix also survives an arbitrary digit suffix. -/
def push (z : Pair) (d : Int) : Pair := (z.2+d,z.1+z.2)
def scan (z : Pair) (ds : List Int) := ds.foldl push z

theorem bergman (z : Pair) (ds : List Int) :
    scan z (0::1::1::ds) = scan z (1::0::0::ds) ∧
    scan z (0::2::0::0::ds) = scan z (1::0::0::1::ds) := by
  have h : push (push (push z 0) 1) 1 = push (push (push z 1) 0) 0 := by
    simp [push]; omega
  have k : push (push (push (push z 0) 2) 0) 0 =
      push (push (push (push z 1) 0) 0) 1 := by
    simp [push]; omega
  simp only [scan, List.foldl_cons, h, k, and_self]

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

theorem fib_step (n : Nat) : fib (n+2) = fib (n+1) + fib n := by
  rw [fib]

def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n

theorem lucas_fib (n : Nat) : lucas (n+1) = fib (n+2) + fib n := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    have h : lucas (n+3) = lucas (n+2) + lucas (n+1) := by rw [lucas]
    rw [h, lucas_fib n, lucas_fib (n+1), fib_step (n+2)]
    have := fib_step n
    simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega

/-- Matrix action, now in basis (φ,1). -/
def F (v : Pair) : Pair := (v.1+v.2,v.1)
def power : Nat → Pair → Pair
  | 0, v => v
  | n+1, v => F (power n v)

theorem swapF (a b : Int) : mul (a,b) phi = ((F (b,a)).2,(F (b,a)).1) := by
  simp [mul,phi,F]; omega

theorem fib_matrix (n : Nat) (x y : Int) :
    power (n+1) (x,y) =
      ((fib (n+2) : Int)*x + fib (n+1)*y, (fib (n+1) : Int)*x + fib n*y) := by
  induction n with
  | zero => simp [power, F, fib]
  | succ n ih =>
    rw [power, ih, fib_step (n+1), fib_step n]
    simp only [F, Int.natCast_add, Prod.mk.injEq]
    constructor <;> grind

theorem trace_matrix (n : Nat) :
    (power (n+1) (1,0)).1 + (power (n+1) (0,1)).2 = (lucas (n+1) : Int) := by
  simp [fib_matrix, lucas_fib]

def phiPow : Nat → Pair
  | 0 => one
  | n+1 => mul (phiPow n) phi

theorem pow_coeff (n : Nat) :
    phiPow (n+1) = ((fib n : Int), (fib (n+1) : Int)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [phiPow, ih, fib_step]
    simp [mul, phi]; omega

theorem trace_power (n : Nat) :
    add (phiPow n) (conj (phiPow n)) = ((lucas n : Int),0) := by
  cases n with
  | zero => decide
  | succ n =>
    rw [pow_coeff, lucas_fib, fib_step]
    simp [add, conj]; omega

/-- The convergents [1;1,...,1], starting with 1/1. -/
def cf : Nat → Pair
  | 0 => (1,1)
  | n+1 => F (cf n)

theorem convergents (n : Nat) :
    cf n = ((fib (n+2) : Int), (fib (n+1) : Int)) := by
  induction n with
  | zero => decide
  | succ n ih => rw [cf, ih, fib_step (n+1)]; simp [F]

theorem cassini (n : Nat) :
    (fib (n+2) : Int)*fib n - (fib (n+1) : Int)*fib (n+1) = (-1 : Int)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fib_step (n+1), Int.pow_succ _ (n+1)]
    simp only [Int.natCast_add]
    have h : (fib (n+2) : Int) = fib (n+1) + (fib n : Int) := by
      rw [fib_step, Int.natCast_add]
    grind

/-- Signed error qφ−p as a power of its small conjugate multiplier. -/
def err (n : Nat) : Pair := (-(cf n).1, (cf n).2)
theorem error_step (n : Nat) : err (n+1) = mul (err n) (conj phi) := by
  simp [err, cf, F, mul, conj, phi]; omega

theorem hurwitz_identity (n : Nat) :
    mul (err n) (phiPow (n+1)) = ((-1 : Int)^n,0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [error_step, phiPow, Int.pow_succ]
    simp only [mul, conj, phi, Prod.mk.injEq] at *
    constructor <;> grind

/-- Big-endian words of width n. The constructors parse 0, 10, or a final 1.
    The last argument is the sum with weights F_(n+1) down to F_2. -/
inductive Code : Nat → List Bool → Nat → Prop where
  | nil : Code 0 [] 0
  | low : Code 1 [true] 1
  | skip {n ds x} : Code n ds x → Code (n+1) (false::ds) x
  | take {n ds x} : Code n ds x → Code (n+2) (true::false::ds) (fib (n+3)+x)

theorem range {n ds x} (h : Code n ds x) : x < fib (n+2) := by
  induction h with
  | nil => decide
  | low => decide
  | @skip n ds x _ ih =>
    rw [fib_step (n+1)]
    simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
  | @take n ds x _ ih =>
    rw [fib_step (n+2)]
    simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega

theorem zeck_unique {n ds x} (h : Code n ds x) :
    ∀ {es y}, Code n es y → x = y → ds = es := by
  induction h with
  | nil => intro es y h _; cases h; rfl
  | low =>
    intro es y h he
    cases h with
    | low => rfl
    | skip k => cases k; omega
  | @skip n ds x hx ih =>
    intro es y h he
    cases h with
    | low => cases hx; omega
    | skip k => rw [ih k he]
    | take k => have := range hx; simp only [Nat.add_assoc, Nat.reduceAdd] at this; omega
  | @take n ds x hx ih =>
    intro es y h he
    cases h with
    | skip k => have := range k; simp only [Nat.add_assoc, Nat.reduceAdd] at this; omega
    | take k => rw [ih k (by omega)]

theorem zeck_exists (n x : Nat) (h : x < fib (n+2)) : ∃ ds, Code n ds x := by
  match n with
  | 0 =>
    have : x = 0 := by simp [fib] at h; omega
    subst x; exact ⟨[], Code.nil⟩
  | 1 =>
    have he : x = 0 ∨ x = 1 := by simp [fib] at h; omega
    rcases he with h0 | h1
    · subst x; exact ⟨_, Code.skip Code.nil⟩
    · subst x; exact ⟨_, Code.low⟩
  | n+2 =>
    by_cases k : x < fib (n+3)
    · obtain ⟨ds,hd⟩ := zeck_exists (n+1) x k
      exact ⟨_,Code.skip hd⟩
    · rw [fib_step (n+2)] at h
      simp only [Nat.add_assoc, Nat.reduceAdd] at h
      obtain ⟨ds,hd⟩ := zeck_exists n (x-fib (n+3)) (by omega)
      have hr := Code.take hd
      rw [Nat.add_sub_of_le (by omega : fib (n+3) ≤ x)] at hr
      exact ⟨_,hr⟩
termination_by n

theorem pad {n ds x} (h : Code n ds x) (k : Nat) :
    Code (n+k) (List.replicate k false ++ ds) x := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [List.replicate_succ, Nat.add_assoc] using Code.skip ih

theorem zeck_up_to_zeros {n m ds es x} (h : Code n ds x) (k : Code m es x) :
    List.replicate m false ++ ds = List.replicate n false ++ es := by
  have hp := pad k n
  rw [Nat.add_comm m n] at hp
  exact zeck_unique (pad h m) hp rfl

/-- Appending a low 1 to a legal prefix can turn an alternating chain
    into one high digit. Entries here are scanned most significant first. -/
def chain : Nat → List Int
  | 0 => []
  | 1 => [1]
  | k+2 => 1::0::chain (k+1)

def zeros (k : Nat) : List Int := List.replicate k 0
theorem chain_length (k : Nat) : (chain (k+1)).length = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chain, List.length_cons, List.length_cons, ih]; omega

theorem cascade (k : Nat) (z : Pair) :
    scan z (0 :: (chain (k+1) ++ [1])) = scan z (1 :: zeros (2*k+2)) := by
  induction k generalizing z with
  | zero => exact (bergman z []).1
  | succ k ih =>
    rw [chain, show 2*(k+1)+2 = 2*k+2+1+1 by omega]
    change scan (push (push z 0) 1) (0 :: (chain (k+1) ++ [1])) = _
    rw [ih]
    simpa only [scan,zeros,List.replicate_succ,List.foldl_cons] using
      (bergman z (zeros (2*k+2))).1

/- An evaluation in an arbitrary target, with polynomials in ascending
   powers. The coordinate uniqueness property is precisely injectivity
   modulo high zero padding. We do not assume any facts about reals. -/
def coeff (p : List Int) (i : Nat) : Int := (p[i]?).getD 0
def FreeAt {A : Type} (ev : List Int → A) : Prop :=
  ∀ p q, ev p = ev q → ∀ i, coeff p i = coeff q i

theorem no_inverse {A : Type} (ev : List Int → A) (ht : FreeAt ev) (p : List Int) :
    ev (0 :: p) ≠ ev [1] := by
  intro he
  have := ht _ _ he 0
  change (0 : Int) = 1 at this
  omega

theorem no_carry {A : Type} (ev : List Int → A) (ht : FreeAt ev)
    (p q : List Int) (i : Nat) (h : coeff p i ≠ coeff q i) :
    ev p ≠ ev q := fun he => h (ht _ _ he i)

/-- Horner evaluation at π, for any realization with transcendental π.
    No quotient ring or real-number axioms are introduced here. -/
def evalAt {A : Type} [Add A] [Mul A] (ofZ : Int → A) (t : A) : List Int → A
  | [] => ofZ 0
  | a::p => ofZ a + t * evalAt ofZ t p

theorem transcendental_pi {A : Type} [Add A] [Mul A] (ofZ : Int → A) (π : A)
    (ht : FreeAt (evalAt ofZ π)) :
    (∀ p, evalAt ofZ π (0::p) ≠ evalAt ofZ π [1]) ∧
    evalAt ofZ π [0,0,1] ≠ evalAt ofZ π [1,1] ∧
    evalAt ofZ π [0,0,2] ≠ evalAt ofZ π [1,0,0,1] ∧
    mul phi invPhi = one ∧ mul phi phi = add phi one := by
  exact ⟨no_inverse _ ht, no_carry _ ht _ _ 0 (by decide),
    no_carry _ ht _ _ 0 (by decide), unit.1, golden⟩

/-- A nondecreasing score cannot rise strictly on a return. -/
theorem cycle_constant (score : Pair → Int) (h : ∀ x, score x ≤ score (F x))
    (x : Pair) (n : Nat) (hr : score (power (n+1) x) = score x) :
    score (F x) = score x := by
  have hb : ∀ k, score (F x) ≤ score (power (k+1) x) := by
    intro k
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih => exact Int.le_trans ih (h _)
  have := hb n
  have := h x
  omega

theorem fib_positive (n : Nat) : 0 < fib (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fib_step]
    omega

theorem zeck_all (x : Nat) : ∃ ds, Code x ds x := by
  apply zeck_exists
  induction x with
  | zero => decide
  | succ n ih =>
    have hp := fib_positive n
    rw [fib_step (n+1)]
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

/-- A zero norm would force both entries even at every scale. -/
theorem norm_faithful (a b : Int) (h : norm (a,b) = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 2*(a/2) ∨ a = 2*(a/2)+1 := by omega
  have hb : b = 2*(b/2) ∨ b = 2*(b/2)+1 := by omega
  simp only [norm] at h
  generalize hA : a/2 = A at *
  generalize hB : b/2 = B at *
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · by_cases z : a = 0 ∧ b = 0
    · exact z
    · have h' : norm (A,B) = 0 := by
        simp only [norm]
        subst a; subst b
        grind
      have := norm_faithful A B h'
      omega
  · have : 4*(A*A+A*B-B*B)+2*A-4*B-1 = 0 := by
      subst a; subst b; grind
    omega
  · have : 4*(A*A+A*B-B*B)+4*A+2*B+1 = 0 := by
      subst a; subst b; grind
    omega
  · have : 4*(A*A+A*B-B*B)+6*A-2*B+1 = 0 := by
      subst a; subst b; grind
    omega
termination_by a.natAbs + b.natAbs
decreasing_by omega

theorem integral_domain (x y : Pair) (h : mul x y = (0,0)) :
    x = (0,0) ∨ y = (0,0) := by
  have hn : norm x * norm y = 0 := by rw [← norm_mul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with hx|hy
  · exact Or.inl (Prod.ext (norm_faithful _ _ hx).1 (norm_faithful _ _ hx).2)
  · exact Or.inr (Prod.ext (norm_faithful _ _ hy).1 (norm_faithful _ _ hy).2)

/-- Explicit scalar-product form of the obstruction. -/
theorem not_polynomial_reciprocal {A : Type} [Add A] [Mul A]
    (ofZ : Int → A) (π : A) (ht : FreeAt (evalAt ofZ π))
    (hz : ∀ z, ofZ 0 + z = z) (hu : ofZ 1 + π * ofZ 0 = ofZ 1)
    (p : List Int) : π * evalAt ofZ π p ≠ ofZ 1 := by
  have h := no_inverse _ ht p
  simpa only [evalAt, hz, hu] using h
end PhiKeystone
#print axioms PhiKeystone.golden
#print axioms PhiKeystone.unit
#print axioms PhiKeystone.norm_mul
#print axioms PhiKeystone.invStep
#print axioms PhiKeystone.roundTrip
#print axioms PhiKeystone.carry
#print axioms PhiKeystone.bergman
#print axioms PhiKeystone.fib_step
#print axioms PhiKeystone.lucas_fib
#print axioms PhiKeystone.swapF
#print axioms PhiKeystone.fib_matrix
#print axioms PhiKeystone.trace_matrix
#print axioms PhiKeystone.pow_coeff
#print axioms PhiKeystone.trace_power
#print axioms PhiKeystone.convergents
#print axioms PhiKeystone.cassini
#print axioms PhiKeystone.error_step
#print axioms PhiKeystone.hurwitz_identity
#print axioms PhiKeystone.range
#print axioms PhiKeystone.zeck_unique
#print axioms PhiKeystone.zeck_exists
#print axioms PhiKeystone.pad
#print axioms PhiKeystone.zeck_up_to_zeros
#print axioms PhiKeystone.chain_length
#print axioms PhiKeystone.cascade
#print axioms PhiKeystone.no_inverse
#print axioms PhiKeystone.no_carry
#print axioms PhiKeystone.transcendental_pi
#print axioms PhiKeystone.cycle_constant
#print axioms PhiKeystone.fib_positive
#print axioms PhiKeystone.zeck_all
#print axioms PhiKeystone.norm_faithful
#print axioms PhiKeystone.integral_domain
#print axioms PhiKeystone.not_polynomial_reciprocal
