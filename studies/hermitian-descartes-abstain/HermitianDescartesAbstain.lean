import Init

namespace Spectral

inductive Sign where
  | neg | zero | pos
open Sign

def sign : Int → Sign
  | .negSucc _ => neg
  | .ofNat 0 => zero
  | .ofNat (_+1) => pos

def flip : Sign → Sign
  | neg => pos
  | pos => neg
  | zero => zero

def countStep (t : Sign) (rest : Sign → Nat) (s : Sign) : Nat :=
  match t with
  | zero => rest s
  | neg => match s with
    | pos => rest neg + 1
    | neg => rest neg
    | zero => rest neg
  | pos => match s with
    | neg => rest pos + 1
    | pos => rest pos
    | zero => rest pos

def changes (s : Sign) (xs : List Sign) : Nat :=
  xs.foldr countStep (fun _ => 0) s

inductive Verdict where
  | PD | ND | indefinite | ABSTAIN
  deriving DecidableEq
open Verdict

def classify (n k : Nat) : Verdict :=
  if k = 0 then PD else if k = n then ND else indefinite

def guardSigns (d t : Sign) (xs : List Sign) : Verdict :=
  let result := classify xs.length (changes pos xs)
  let checked := match t with
    | zero => ABSTAIN
    | pos => result
    | neg => result
  match d with
  | neg => ABSTAIN
  | zero => checked
  | pos => checked

def oracle2 (a b : Int) : Verdict :=
  guardSigns (sign (a*a-4*b)) (sign b) [sign a, sign b]

def disc (a b c : Int) : Int :=
  18*a*b*c - 4*a*a*a*c + a*a*b*b - 4*b*b*b - 27*c*c

def oracle3 (a b c : Int) : Verdict :=
  guardSigns (sign (disc a b c)) (sign c) [sign a, sign b, sign c]

theorem singular (d : Sign) (xs : List Sign) : guardSigns d zero xs = ABSTAIN := by
  cases d <;> rfl

theorem nonreal (t : Sign) (xs : List Sign) : guardSigns neg t xs = ABSTAIN := by
  rfl

theorem regular (d : Sign) (t : Int) (xs : List Sign)
    (hd : d ≠ neg) (ht : t ≠ 0) :
    guardSigns d (sign t) xs = classify xs.length (changes pos xs) := by
  cases d with
  | neg => exact False.elim (hd rfl)
  | _ =>
    cases t with
    | negSucc _ => rfl
    | ofNat n => cases n with
      | zero => exact False.elim (ht rfl)
      | succ _ => rfl

-- The two variation bounds together cannot exceed the degree.
theorem bounds2 (a b : Sign) :
    changes pos [a,b] + changes pos [flip a,b] ≤ 2 := by
  cases a <;> cases b <;> decide

theorem bounds3 (a b c : Sign) :
    changes pos [a,b,c] + changes pos [flip a,b,flip c] ≤ 3 := by
  cases a <;> cases b <;> cases c <;> decide

theorem cancelLeft (k m n : Nat) (h : k + m ≤ k + n) : m ≤ n := by
  rw [Nat.add_comm k m, Nat.add_comm k n] at h
  induction k with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

-- Given real, nonzero roots and the two Descartes upper bounds, both are tight.
theorem tight (m p u v n : Nat) (total : m+p = n) (hm : m ≤ u) (hp : p ≤ v)
    (cap : u+v ≤ n) : u = m := by
  subst n
  have h := Nat.le_trans (Nat.add_le_add (Nat.le_refl u) hp) cap
  rw [Nat.add_comm u p, Nat.add_comm m p] at h
  exact Nat.le_antisymm (cancelLeft p u m h) hm

theorem HermitianDescartesAbstain (a b c : Int) (m p : Nat)
    (hd : sign (disc a b c) ≠ neg) (ht : c ≠ 0)
    (total : m+p = 3) (hm : m ≤ changes pos [sign a,sign b,sign c])
    (hp : p ≤ changes pos [flip (sign a),sign b,flip (sign c)]) :
    oracle3 a b c = classify 3 m := by
  unfold oracle3
  rw [regular _ _ _ hd ht, tight _ _ _ _ _ total hm hp (bounds3 _ _ _)]
  rfl

theorem quadratic (a b : Int) (m p : Nat)
    (hd : sign (a*a-4*b) ≠ neg) (ht : b ≠ 0)
    (total : m+p = 2) (hm : m ≤ changes pos [sign a,sign b])
    (hp : p ≤ changes pos [flip (sign a),sign b]) :
    oracle2 a b = classify 2 m := by
  unfold oracle2
  rw [regular _ _ _ hd ht, tight _ _ _ _ _ total hm hp (bounds2 _ _)]
  rfl

abbrev G := Int × Int
def re (x : Int) : G := (x,0)
def conj (x : G) : G := (x.1,-x.2)
def add (x y : G) : G := (x.1+y.1,x.2+y.2)
def sub (x y : G) : G := (x.1-y.1,x.2-y.2)
def mul (x y : G) : G := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def divG (x : G) (k : Int) : G := (x.1/k,x.2/k)

structure M2 where
  a : G
  b : G
  c : G
  d : G
  deriving DecidableEq
namespace M2

def product (x y : M2) : M2 :=
  ⟨(add (mul x.a y.a) (mul x.b y.c)), (add (mul x.a y.b) (mul x.b y.d)),
   (add (mul x.c y.a) (mul x.d y.c)), (add (mul x.c y.b) (mul x.d y.d))⟩
def shift (x : M2) (t : G) : M2 :=
  ⟨sub t x.a, sub (re 0) x.b,
   sub (re 0) x.c, sub t x.d⟩
def tr (x : M2) : G := (add x.a x.d)
def hermitian (a b : Int) (u : G) : M2 :=
  ⟨re a, u, conj u, re b⟩
def e1 (x : M2) := x.tr
def step (x : M2) := x.product (x.shift x.e1)
def e2 (x : M2) := divG x.step.tr 2
def coeffs (x : M2) := [re 1, sub (re 0) x.e1, x.e2]
def verdict (x : M2) := oracle2 x.e1.1 x.e2.1
end M2

structure M3 where
  a : G
  b : G
  c : G
  d : G
  e : G
  f : G
  g : G
  h : G
  i : G
  deriving DecidableEq
namespace M3

def product (x y : M3) : M3 :=
  ⟨(add (mul x.a y.a) (add (mul x.b y.d) (mul x.c y.g))), (add (mul x.a y.b) (add (mul x.b y.e) (mul x.c y.h))), (add (mul x.a y.c) (add (mul x.b y.f) (mul x.c y.i))),
   (add (mul x.d y.a) (add (mul x.e y.d) (mul x.f y.g))), (add (mul x.d y.b) (add (mul x.e y.e) (mul x.f y.h))), (add (mul x.d y.c) (add (mul x.e y.f) (mul x.f y.i))),
   (add (mul x.g y.a) (add (mul x.h y.d) (mul x.i y.g))), (add (mul x.g y.b) (add (mul x.h y.e) (mul x.i y.h))), (add (mul x.g y.c) (add (mul x.h y.f) (mul x.i y.i)))⟩
def shift (x : M3) (t : G) : M3 :=
  ⟨sub t x.a, sub (re 0) x.b, sub (re 0) x.c,
   sub (re 0) x.d, sub t x.e, sub (re 0) x.f,
   sub (re 0) x.g, sub (re 0) x.h, sub t x.i⟩
def tr (x : M3) : G := (add x.a (add x.e x.i))
def hermitian (a b c : Int) (u v w : G) : M3 :=
  ⟨re a, u, v, conj u, re b, w, conj v, conj w, re c⟩
def e1 (x : M3) := x.tr
def step (x : M3) := x.product (x.shift x.e1)
def e2 (x : M3) := divG x.step.tr 2
def e3 (x : M3) := divG (x.product (x.step.shift x.e2)).tr 3
def coeffs (x : M3) := [re 1, sub (re 0) x.e1, x.e2, sub (re 0) x.e3]
def verdict (x : M3) := oracle3 x.e1.1 x.e2.1 x.e3.1
end M3

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def q : Int := 2^51
def kScale := 65*q
def cycle (s : Int) := M3.hermitian (104*q) (104*q) (39*q-15*(q+s))
  (re (-kScale)) (re 0) (re (-39*q))

theorem kuramoto :
    (cycle 1).e3.1 * 56294995342131200 = -9*kScale^3 ∧
    (cycle 1).e3.1 * 25 * 29273397577908224 = -3*39*kScale^3 ∧
    (cycle 1).e3.1 < 0 ∧ (cycle 1).verdict = indefinite ∧
    (cycle (-1)).verdict = PD := by decide

def r : Int := 2^54
def orbit (s : Int) := M3.hermitian (100*(r+s)) (100*(r+s)) r
  (re (100*(r-s))) (re 0) (re 0)

theorem orbital :
    (orbit 1).e3.1 * 450359962737049600 = (100*r)^3 ∧
    (orbit 1).e3.1 > 0 ∧ (orbit 1).verdict = PD ∧
    (orbit 0).e3 = re 0 ∧ (orbit 0).verdict = ABSTAIN := by decide

def jordan : M2 := ⟨re 0,re 1,re 0,re 0⟩
def null2 := M2.hermitian 0 0 (re 0)

theorem exceptional :
    jordan.tr = re 0 ∧ jordan.e2 = re 0 ∧ jordan ≠ null2 ∧
    jordan.product jordan = null2 ∧ jordan.verdict = ABSTAIN := by decide

-- For J(x,y) = (y,0), every eigenvector has second coordinate zero.
theorem eigenline {K : Type} [Zero K] [Mul K]
    (domain : ∀ a b : K, a*b = 0 → a = 0 ∨ b = 0)
    (left : ∀ x : K, 0*x = 0) (x y l : K)
    (h : y = l*x) (g : l*y = 0) : y = 0 := by
  cases domain l y g with
  | inl e => exact h.trans (e ▸ left x : l*x = 0)
  | inr e => exact e

theorem noEigenbasis {K : Type} [Zero K] [Mul K]
    (domain : ∀ a b : K, a*b = 0 → a = 0 ∨ b = 0)
    (left : ∀ x : K, 0*x = 0) (right : ∀ x : K, x*0 = 0)
    (x y u v l t : K) (a : y = l*x) (b : l*y = 0)
    (c : v = t*u) (d : t*v = 0) : ¬ (x*v ≠ u*y) := by
  rw [eigenline domain left x y l a b, eigenline domain left u v t c d,
    right x, right u]
  exact fun h => h rfl

def trap : M2 := ⟨(1,2),re 1,re 1,(1,-2)⟩

-- Pairs in the basis 1, √(-3).
def evalTrap (x y : Int) : G := (x*x-3*y*y-2*x+4,2*x*y-2*y)

theorem broken :
    trap.coeffs = [re 1,re (-2),re 4] ∧
    trap.e1.1*trap.e1.1-4*trap.e2.1 = -12 ∧ (-12 : Int) < 0 ∧
    changes pos [sign trap.e1.1,sign trap.e2.1] = 0 ∧
    trap.verdict = ABSTAIN ∧ evalTrap 1 1 = re 0 ∧ evalTrap 1 (-1) = re 0 := by decide

def frame (s : Int) : M3 :=
  ⟨re 1,re 0,re 0,re 1,re 2,re 0,re 0,re 1,re s⟩
def transpose (x : M3) : M3 := ⟨x.a,x.d,x.g,x.b,x.e,x.h,x.c,x.f,x.i⟩
def gram (x : M3) := x.product (transpose x)

theorem chirality :
    gram (frame 3) = gram (frame (-3)) ∧
    (gram (frame 3)).coeffs = [re 1,re (-16),re 60,re (-36)] ∧
    (frame 3).e3 = re 6 ∧ (frame (-3)).e3 = re (-6) := by decide

theorem blind (f : M3 → Int) :
    ¬ (f (gram (frame 3)) = 6 ∧ f (gram (frame (-3))) = -6) := by
  rw [chirality.1]
  exact fun h => (by decide : (6 : Int) ≠ -6) (h.1.symm.trans h.2)

theorem gaussian :
    (M2.hermitian 3 4 (1,2)).coeffs = [re 1,re (-7),re 7] ∧
    (M3.hermitian 3 4 2 (1,2) (re 0) (re 0)).coeffs =
      [re 1,re (-9),re 21,re (-14)] := by decide

theorem charges :
    (M2.hermitian 1 1 (re 0)).verdict = PD ∧
    (M2.hermitian 1 0 (re 0)).verdict = ABSTAIN := by decide

theorem signStable (a b c x y z : Int)
    (ha : sign a = sign x) (hb : sign b = sign y) (hc : sign c = sign z)
    (d : sign (disc a b c) ≠ neg) (e : sign (disc x y z) ≠ neg)
    (h : c ≠ 0) (k : z ≠ 0) : oracle3 a b c = oracle3 x y z := by
  unfold oracle3
  rw [regular _ _ _ d h, regular _ _ _ e k, ha, hb, hc]

def minor (a b c d : G) := sub (mul a d) (mul b c)
def det3 (x : M3) :=
  add (sub (mul x.a (minor x.e x.f x.h x.i))
           (mul x.b (minor x.d x.f x.g x.i)))
      (mul x.c (minor x.d x.e x.g x.h))

def agrees (x : M3) : Prop :=
  x.e2 = add (minor x.a x.b x.d x.e)
    (add (minor x.a x.c x.g x.i) (minor x.e x.f x.h x.i)) ∧
  x.e3 = det3 x

theorem principalMinors :
    agrees (orbit 1) ∧ agrees (orbit 0) ∧ agrees (cycle 1) ∧
    agrees (cycle (-1)) ∧ agrees (frame 3) ∧ agrees (frame (-3)) ∧
    agrees (M3.hermitian 3 4 2 (1,2) (re 0) (re 0)) := by
  unfold agrees
  decide

#print axioms signStable
#print axioms principalMinors
#print axioms singular
#print axioms nonreal
#print axioms regular
#print axioms bounds2
#print axioms bounds3
#print axioms cancelLeft
#print axioms tight
#print axioms HermitianDescartesAbstain
#print axioms quadratic
#print axioms kuramoto
#print axioms orbital
#print axioms exceptional
#print axioms eigenline
#print axioms noEigenbasis
#print axioms broken
#print axioms chirality
#print axioms blind
#print axioms gaussian
#print axioms charges
end Spectral
