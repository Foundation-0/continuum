-- SPDX-License-Identifier: MIT
import Init

/- Scalar calculations are over Rat. Residues use canonical Nat
representatives. Init has no Nat.Prime, so use its divisor definition. -/
def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ n : Nat, n ∣ p → n = 1 ∨ n = p

namespace Industrial
variable {a b c x y : Rat}

theorem mulSwap (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

theorem subZero : a - b = 0 ↔ a = b :=
  ⟨fun h => Rat.add_right_cancel (-b) ((Rat.sub_eq_add_neg a b).symm.trans
    (h.trans (Rat.add_neg_cancel b).symm)), fun h => h ▸ Rat.sub_self⟩

theorem posChain (h : a < b) (k : b < c) : a < c :=
  Rat.not_le.mp fun e => Rat.not_le.mpr h (Rat.le_trans (Rat.le_of_lt k) e)

theorem addPos (h : 0 < a) (k : 0 < b) : 0 < a + b :=
  posChain h (by have e := (Rat.add_lt_add_left (c := a)).mpr k; rwa [Rat.add_zero] at e)

theorem square (x : Rat) : 0 ≤ x*x ∧ (x*x = 0 ↔ x = 0) := by
  refine ⟨?_, ⟨fun h => (Rat.mul_eq_zero.mp h).elim id id, fun h => by rw [h, Rat.zero_mul]⟩⟩
  cases Rat.nonneg_total x with
  | inl h => exact Rat.mul_nonneg h h
  | inr h =>
    have e := Rat.mul_nonneg h h
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at e
    exact e

theorem scaledSquare (h : 0 < a) (x : Rat) :
    0 ≤ a*(x*x) ∧ (a*(x*x) = 0 ↔ x = 0) :=
  ⟨Rat.mul_nonneg (Rat.le_of_lt h) (square x).1,
   ⟨fun e => (square x).2.mp ((Rat.mul_eq_zero.mp e).resolve_left (Rat.ne_of_gt h)),
    fun e => by rw [e, Rat.zero_mul, Rat.mul_zero]⟩⟩

theorem sumZero (h : 0 ≤ a) (k : 0 ≤ b) : a+b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro e
    have l := (Rat.add_le_add_left (c := a)).mpr k
    rw [Rat.add_zero, e] at l
    have t := Rat.le_antisymm l h
    rw [t, Rat.zero_add] at e
    exact ⟨t,e⟩
  · rintro ⟨rfl,rfl⟩
    exact Rat.zero_add _

theorem cancelMul (h : c ≠ 0) (e : a * c = b * c) : a = b :=
  (Rat.mul_div_cancel h).symm.trans ((congrArg (· / c) e).trans (Rat.mul_div_cancel h))

theorem subSwap (a b : Rat) : a - (a - b) = b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.add_comm, Rat.sub_add_cancel]

/- D1. Core elimination, leaving y fixed. -/
def schur (a b c : Rat) := c - b*b/a

theorem contraction (ha : 0 < a) (hd : b*b < a*c) :
    0 < schur a b c ∧ schur a b c ≤ c ∧ c - schur a b c = b*b/a ∧
    (0 < c - schur a b c ↔ b ≠ 0) ∧ (b = 0 ↔ schur a b c = c) := by
  have e : c - schur a b c = b*b/a := subSwap _ _
  have s := scaledSquare (Rat.inv_pos.mpr ha) b
  rw [Rat.mul_comm, ← Rat.div_def, ← e] at s
  refine ⟨(Rat.lt_iff_sub_pos ..).mp ((Rat.div_lt_iff' ha).mpr hd),
    (Rat.le_iff_sub_nonneg ..).mpr s.1, e, ⟨fun h z => Rat.ne_of_gt h (s.2.mpr z),
    fun h => Rat.lt_of_le_of_ne s.1 (fun t => h (s.2.mp t.symm))⟩,
    ⟨fun h => (subZero.mp (s.2.mpr h)).symm, fun h => s.2.mp (subZero.mpr h.symm)⟩⟩

theorem hinge : b = 0 ↔ ∀ u v : Rat, u*b*v = 0 := by
  constructor
  · intro h u v
    rw [h, Rat.mul_zero, Rat.zero_mul]
  · intro h
    have k := h 1 1
    rwa [Rat.one_mul, Rat.mul_one] at k

def energy (a b c x y : Rat) := x*x*a + 2*x*b*y + y*y*c

theorem twice (x : Rat) : 2*x = x+x := by
  rw [show (2 : Rat) = 1+1 by decide +kernel, Rat.add_mul, Rat.one_mul]

theorem completion (ha : 0 < a) (b c x y : Rat) :
    energy a b c x y = schur a b c*(y*y) + a*((x - (-(b/a)*y))*(x - (-(b/a)*y))) := by
  let t := b/a*y
  have at' : a*t = b*y := by
    unfold t
    rw [← Rat.mul_assoc, Rat.mul_comm a, Rat.div_mul_cancel (Rat.ne_of_gt ha)]
  have tt : a*(t*t) = b*b/a*(y*y) := by
    rw [← Rat.mul_assoc, at']
    unfold t
    simp only [Rat.div_def, Rat.mul_assoc, Rat.mul_comm, mulSwap]
  have xt : a*(x*t) = x*b*y := by rw [mulSwap, at', Rat.mul_assoc]
  rw [Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
  change energy a b c x y = schur a b c*(y*y) + a*((x+t)*(x+t))
  unfold energy schur
  rw [Rat.add_mul, Rat.mul_add x, Rat.mul_add t, Rat.mul_comm t x,
      Rat.mul_add a, Rat.mul_add a, Rat.mul_add a, xt, tt, twice,
      Rat.add_mul, Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
  rw [← Rat.add_assoc (a*(x*x) + _), Rat.add_comm _ (b*b/a*(y*y)),
      ← Rat.add_assoc, Rat.add_assoc (c*(y*y)), ← Rat.add_assoc (-_), Rat.neg_add_cancel, Rat.zero_add]
  simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm, Rat.mul_comm, mulSwap]

theorem minimum (ha : 0 < a) (hd : b*b < a*c) (x y : Rat) :
    energy a b c (-(b/a)*y) y = schur a b c*(y*y) ∧
    schur a b c*(y*y) ≤ c*(y*y) ∧ schur a b c*(y*y) ≤ energy a b c x y ∧
    (energy a b c x y = schur a b c*(y*y) ↔ x = -(b/a)*y) := by
  have h := scaledSquare ha (x - (-(b/a)*y))
  rw [completion ha, Rat.sub_self, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, completion ha]
  refine ⟨rfl, Rat.mul_le_mul_of_nonneg_right (contraction ha hd).2.1 (square y).1, ?_, ?_⟩
  · have e := (Rat.add_le_add_left (c := schur a b c*(y*y))).mpr h.1
    rwa [Rat.add_zero] at e
  · constructor
    · intro e
      exact subZero.mp (h.2.mp (Rat.add_left_cancel _ (e.trans (Rat.add_zero _).symm)))
    · intro e
      rw [h.2.mpr (subZero.mpr e), Rat.add_zero]

-- Modal coordinates: K_E = diag(g*r,h*s), K_G = diag(g,h).
def detP (g h r s p : Rat) := (g*r-p*g)*(h*s-p*h)

theorem firstRoot {g h r s : Rat} (hg : 0 < g) (hh : 0 < h) (hrs : r < s) :
    (∀ p, p < r → 0 < detP g h r s p) ∧ detP g h r s r = 0 ∧
    (∀ p, r < p → p < s → detP g h r s p < 0) := by
  have fac (p : Rat) : detP g h r s p = (g*(r-p))*(h*(s-p)) := by
    simp only [detP, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.mul_comm p]
  refine ⟨?_, by rw [fac, Rat.sub_self, Rat.mul_zero, Rat.zero_mul], ?_⟩
  · intro p e
    rw [fac]
    exact Rat.mul_pos (Rat.mul_pos hg ((Rat.lt_iff_sub_pos ..).mp e))
      (Rat.mul_pos hh ((Rat.lt_iff_sub_pos ..).mp (posChain e hrs)))
  · intro p e f
    rw [fac, Rat.mul_neg_iff_of_pos_right (Rat.mul_pos hh ((Rat.lt_iff_sub_pos ..).mp f)),
      Rat.mul_neg_iff_of_pos_left hg]
    have k := (Rat.neg_lt_neg ((Rat.lt_iff_sub_pos ..).mp e))
    rwa [Rat.neg_sub, Rat.neg_zero] at k

-- Block form evaluated on each perimeter vector. A is the symmetric
-- core bilinear form. The solve gives A(x,t) = xᵀ B y for fixed y.
theorem blockMinimum {V : Type} [Sub V] [Zero V] (base : ∀ u : V, u-0 = u) (A : V → V → Rat) (t : V) (f : V → Rat)
    (q : Rat) (sym : ∀ u v, A u v = A v u)
    (lin : ∀ u v w, A (u-v) w = A u w - A v w)
    (pd : ∀ u v, 0 ≤ A (u-v) (u-v) ∧ (A (u-v) (u-v) = 0 ↔ u = v))
    (solve : ∀ u, A u t = -f u)
    (spd : ∀ u, 0 < A u u + 2*f u + q) (x : V) :
    0 < q - A t t ∧ q - A t t ≤ q ∧
    q - A t t ≤ A x x + 2*f x + q ∧
    (A x x + 2*f x + q = q - A t t ↔ x = t) := by
  have iden (u : V) : A u u + 2*f u + q = q - A t t + A (u-t) (u-t) := by
    rw [lin, sym u (u-t), sym t (u-t), lin, lin, sym t u, solve u, twice]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_neg, Rat.neg_neg]
    rw [Rat.add_assoc q, Rat.add_comm (- (A t t)), Rat.add_assoc _ _ (- (A t t)),
        Rat.add_assoc _ _ (- (A t t)), Rat.add_neg_cancel, Rat.add_zero]
    simp only [Rat.add_comm, Rat.add_left_comm]
  have l := spd t
  rw [iden, (pd t t).2.mpr rfl, Rat.add_zero] at l
  rw [iden]
  have h := (pd t 0).1
  rw [base] at h
  refine ⟨l, (Rat.le_iff_sub_nonneg ..).mpr (by rwa [subSwap]), ?_, ?_⟩
  · have e := (Rat.add_le_add_left (c := q - A t t)).mpr (pd x t).1
    rwa [Rat.add_zero] at e
  · exact ⟨fun e => (pd x t).2.mp (Rat.add_left_cancel _ (e.trans (Rat.add_zero _).symm)),
      fun e => by rw [(pd x t).2.mpr e, Rat.add_zero]⟩

theorem blockHinge {V : Type} [Zero V] (A : V → V → Rat) (t : V) (f : V → Rat)
    (base : ∀ u, A u 0 = 0) (pd : ∀ u, A u u = 0 → u = 0)
    (solve : ∀ u, A u t = -f u) : A t t = 0 ↔ ∀ u, f u = 0 := by
  constructor
  · intro e u
    have k := solve u
    rw [pd t e, base] at k
    exact (Rat.neg_neg _).symm.trans ((congrArg Neg.neg k.symm).trans Rat.neg_zero)
  · intro e
    rw [solve, e, Rat.neg_zero]

/- D2. Signed radial coordinates, with the same positive mass twice. -/
theorem couple (hm : 0 < a) (hr : 0 < b) (hz : 0 < c) :
    a*b+a*(-b) = 0 ∧ a*b*c+a*(-b)*(-c) = 2*a*b*c ∧ 0 < 2*a*b*c := by
  rw [Rat.mul_neg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, twice, Rat.add_mul, Rat.add_mul]
  have h := Rat.mul_pos (Rat.mul_pos hm hr) hz
  exact ⟨Rat.add_neg_cancel _,rfl,addPos h h⟩

def plane2 (z w F M : Rat) := (M-z*F)/(w-z)

theorem twoPlanes (z w F M : Rat) (hz : z ≠ w) :
    w-z ≠ 0 ∧ ∀ u v : Rat, (u+v = F ∧ z*u+w*v = M) ↔
      (u = F-plane2 z w F M ∧ v = plane2 z w F M) := by
  have d : w-z ≠ 0 := fun e => hz (subZero.mp e).symm
  have sol : plane2 z w F M*(w-z) = M-z*F := Rat.div_mul_cancel d
  have red (u v : Rat) : v*(w-z) + z*(u+v) = z*u+w*v := by
    rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.mul_add, Rat.mul_comm v z,
      Rat.add_comm (z*u), Rat.add_assoc, ← Rat.add_assoc (-(z*v)), Rat.neg_add_cancel,
      Rat.zero_add, Rat.mul_comm v, Rat.add_comm]
  refine ⟨d, ?_⟩
  intro u v
  constructor
  · rintro ⟨rfl, rfl⟩
    have h : v = plane2 z w (u+v) (z*u+w*v) :=
      cancelMul d (Rat.add_right_cancel (z*(u+v)) (by rw [sol, Rat.sub_add_cancel, red]))
    exact ⟨by rw [← h, Rat.add_sub_cancel], h⟩
  · rintro ⟨rfl,rfl⟩
    rw [← red, Rat.sub_add_cancel, sol, Rat.sub_add_cancel]
    exact ⟨rfl,rfl⟩

/- D3. Clear u^4 in the normalized power model. -/
theorem subBalance {d : Rat} (e : a+d = c+b) : a-b = c-d := by
  apply Rat.add_right_cancel b
  apply Rat.add_right_cancel d
  rw [Rat.sub_add_cancel, Rat.add_assoc (c-d), Rat.add_comm b, ← Rat.add_assoc,
      Rat.sub_add_cancel, e]

theorem subMul (a b c : Rat) : (a-b)*c = a*c-b*c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg]

def poly (u : Rat) := 4*u^3 + 3*u^2 + 2*u + 1

set_option maxHeartbeats 2000000 in
theorem hallIdentity (u : Rat) : 4*u^5 + 1 - 5*u^4 = (u-1)^2 * poly u := by
  have sq : (u-1)^2 = u*u+1-2*u := by
    rw [Rat.pow_succ, Rat.pow_one, subMul, Rat.one_mul, Rat.mul_comm u, subMul, Rat.one_mul,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
      Rat.neg_neg, twice, Rat.sub_eq_add_neg, Rat.neg_add]
    simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
  rw [sq, subMul]
  apply subBalance
  simp only [poly, show (5 : Rat) = 4+1 by decide +kernel,
    show (4 : Rat) = 3+1 by decide +kernel, show (3 : Rat) = 2+1 by decide +kernel,
    show (2 : Rat) = 1+1 by decide +kernel, Rat.pow_succ, Rat.pow_zero,
    Rat.add_mul, Rat.mul_add, Rat.one_mul, Rat.mul_one, Rat.mul_assoc,
    Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]

theorem hallWindow (h : 0 < x) :
    0 ≤ 4*x^5 + 1 - 5*x^4 ∧ (4*x^5 + 1 - 5*x^4 = 0 ↔ x = 1) := by
  have hp : 0 < poly x := addPos (addPos (addPos
    (Rat.mul_pos (by decide +kernel) (Rat.pow_pos h))
    (Rat.mul_pos (by decide +kernel) (Rat.pow_pos h)))
    (Rat.mul_pos (by decide +kernel) h)) (by decide +kernel)
  rw [hallIdentity, Rat.pow_succ, Rat.pow_one, Rat.mul_comm]
  exact ⟨(scaledSquare hp _).1, (scaledSquare hp _).2.trans subZero⟩

theorem beat {m n : Nat} (h : Nat.gcd m n = 1) : Nat.lcm m n = m*n :=
  Nat.lcm_eq_mul_iff.mpr (.inr (.inr h))

theorem collision : Nat.lcm 6 8 = 24 ∧ 24 < 6*8 ∧ 6*4 % 8 = 0 := by decide

/- D4. Rigid-body energy at fixed squared momentum. -/
def spin (i j k x y z : Rat) := x*x/(2*i) + y*y/(2*j) + z*z/(2*k)
def normSq (x y z : Rat) := x*x+y*y+z*z

theorem subSum (a b c d : Rat) : (a+b)-(c+d) = (a-c)+(b-d) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_left_comm]

theorem divSum (a b c : Rat) : (a+b)/c = a/c+b/c := Rat.add_mul _ _ _

theorem termGap {i k : Rat} (hi : 0 < i) (hk : 0 < k) (j x : Rat) :
    2*i*j*k*(x*x/(2*i)-x*x/(2*k)) = j*(k-i)*(x*x) := by
  have t : (0 : Rat) < 2 := by decide +kernel
  have scale (a b c : Rat) (h : 0 < a) : 2*a*b*c*(x*x/(2*a)) = b*c*(x*x) := by
    rw [Rat.mul_assoc (2*a), Rat.mul_comm (2*a), Rat.mul_assoc, Rat.mul_comm (2*a),
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos t h))]
  rw [Rat.mul_comm _ (_-_), subMul, Rat.mul_comm _ (2*i*j*k), scale i j k hi,
    Rat.mul_comm _ (2*i*j*k), show 2*i*j*k = 2*k*j*i by
      simp only [Rat.mul_comm, mulSwap], scale k j i hk,
    Rat.mul_comm j (k-i), subMul, subMul, Rat.mul_comm k j, Rat.mul_comm i j]

theorem weights {d e f : Rat} (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (idn : d*(b-a) = e*(x*x) + f*(y*y)) :
    a ≤ b ∧ (a = b ↔ x = 0 ∧ y = 0) := by
  have l := scaledSquare he x
  have r := scaledSquare hf y
  have h := Rat.add_nonneg l.1 r.1
  rw [← idn, ← Rat.mul_zero d] at h
  refine ⟨(Rat.le_iff_sub_nonneg ..).mpr (Rat.le_of_mul_le_mul_left h hd), ?_⟩
  constructor
  · intro eq
    rw [eq, Rat.sub_self, Rat.mul_zero] at idn
    have z := (sumZero l.1 r.1).mp idn.symm
    exact ⟨l.2.mp z.1, r.2.mp z.2⟩
  · rintro ⟨hx,hy⟩
    rw [l.2.mpr hx, r.2.mpr hy, Rat.zero_add] at idn
    exact (subZero.mp ((Rat.mul_eq_zero.mp idn).resolve_left (Rat.ne_of_gt hd))).symm

theorem major {i j k : Rat} (hi : 0 < i) (ij : i < j) (jk : j < k) (x y z : Rat) :
    2*i*j*k*(spin i j k x y z - normSq x y z/(2*k)) =
      j*(k-i)*(x*x) + i*(k-j)*(y*y) ∧
    normSq x y z/(2*k) ≤ spin i j k x y z ∧
    (normSq x y z/(2*k) = spin i j k x y z ↔ x = 0 ∧ y = 0) := by
  have hj := posChain hi ij
  have hk := posChain hj jk
  have idn : 2*i*j*k*(spin i j k x y z - normSq x y z/(2*k)) =
      j*(k-i)*(x*x) + i*(k-j)*(y*y) := by
    rw [spin, normSq, divSum, divSum, subSum, subSum, Rat.sub_self, Rat.add_zero,
      Rat.mul_add, termGap hi hk, show 2*i*j*k = 2*j*i*k by
        rw [Rat.mul_assoc 2 i, Rat.mul_comm i j, ← Rat.mul_assoc], termGap hj hk]
  exact ⟨idn, weights (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide +kernel) hi) hj) hk)
    (Rat.mul_pos hj ((Rat.lt_iff_sub_pos ..).mp (posChain ij jk)))
    (Rat.mul_pos hi ((Rat.lt_iff_sub_pos ..).mp jk)) idn⟩

theorem minor {i j k : Rat} (hi : 0 < i) (ij : i < j) (jk : j < k) (x y z : Rat) :
    2*i*j*k*(normSq x y z/(2*i) - spin i j k x y z) =
      k*(j-i)*(y*y) + j*(k-i)*(z*z) ∧
    spin i j k x y z ≤ normSq x y z/(2*i) ∧
    (spin i j k x y z = normSq x y z/(2*i) ↔ y = 0 ∧ z = 0) := by
  have hj := posChain hi ij
  have hk := posChain hj jk
  have idn : 2*i*j*k*(normSq x y z/(2*i) - spin i j k x y z) =
      k*(j-i)*(y*y) + j*(k-i)*(z*z) := by
    rw [spin, normSq, divSum, divSum, subSum, subSum, Rat.sub_self, Rat.zero_add,
      Rat.mul_add, termGap hi hk, Rat.mul_assoc (2*i) j, Rat.mul_comm j k,
      ← Rat.mul_assoc, termGap hi hj]
  exact ⟨idn, weights (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide +kernel) hi) hj) hk)
    (Rat.mul_pos hk ((Rat.lt_iff_sub_pos ..).mp ij))
    (Rat.mul_pos hj ((Rat.lt_iff_sub_pos ..).mp (posChain ij jk))) idn⟩

def bryan (n angle : Rat) := -2*angle/(n*n+1)

theorem ringPhase (n angle gain : Rat) (hg : gain ≠ 0) :
    bryan n (gain*angle/gain) = bryan n angle ∧
    bryan 2 angle = -2*angle/5 := by
  rw [Rat.mul_comm gain, Rat.mul_div_cancel hg, bryan, bryan, show (2 : Rat)*2+1 = 5 by decide +kernel]
  exact ⟨rfl,rfl⟩

/- D5. A permutation of [0,p) certifies both injectivity and coverage.
The shift d can be any natural representative, even larger than p. -/
theorem primeByCheck {p : Nat} (h : 2 ≤ p)
    (test : ∀ n : Fin (p+1), n.val ∣ p → n.val = 1 ∨ n.val = p) : Nat.Prime p :=
  ⟨h, fun n e => test ⟨n, Nat.lt_succ_of_le (Nat.le_of_dvd
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) h) e)⟩ e⟩

theorem coprimeShift {p d : Nat} (hp : Nat.Prime p) (hd : d % p ≠ 0) :
    Nat.Coprime p d := by
  cases hp.2 _ (Nat.gcd_dvd_left p d) with
  | inl h => exact h
  | inr h =>
    have e := Nat.gcd_dvd_right p d
    rw [h] at e
    exact False.elim (hd (Nat.mod_eq_zero_of_dvd e))

theorem dvdDiff {p u v : Nat} (h : u % p = v % p) : p ∣ u-v := by
  have e : u-v = p*(u/p)-p*(v/p) := by
    calc
      _ = (u%p+p*(u/p)) - (v%p+p*(v/p)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = _ := by rw [h, Nat.add_sub_add_left]
  rw [e]
  exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)

theorem affineLE {p a b m n : Nat} (hc : Nat.Coprime p a) (hm : m < p)
    (e : (a*m+b)%p = (a*n+b)%p) : m ≤ n := by
  have h := dvdDiff e
  rw [Nat.add_sub_add_right, ← Nat.mul_sub] at h
  have k := Nat.mod_eq_zero_of_dvd (hc.dvd_of_dvd_mul_left h)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) hm)] at k
  exact Nat.le_of_sub_eq_zero k

theorem permRange {p : Nat} {f : Nat → Nat} (bound : ∀ m, f m < p)
    (inj : ∀ m n, m < p → n < p → f m = f n → m = n) :
    ((List.range p).map f).Perm (List.range p) := by
  have s : (List.range p).map f ⊆ List.range p := by
    intro u hu
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hu
    exact List.mem_range.mpr (bound m)
  have nd : ((List.range p).map f).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp_of_mem (fun hm hn ne e =>
      ne (inj _ _ (List.mem_range.mp hm) (List.mem_range.mp hn) e)))
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro u
  refine ⟨fun h => s h, fun hu => ?_⟩
  by_cases h : u ∈ (List.range p).map f
  · exact h
  · have bad := (List.nodup_cons.mpr ⟨h, nd⟩).length_le_of_subset
      (l₂ := List.range p) (fun _ v => (List.mem_cons.mp v).elim (fun eq => eq ▸ hu) (fun t => s t))
    rw [List.length_cons, List.length_map] at bad
    exact False.elim (Nat.not_succ_le_self _ bad)

theorem diffSquare (m d : Nat) : (m+d)^2-m^2 = 2*d*m+d^2 := by
  have h : (m+d)^2 = m^2+(2*d*m+d^2) := by
    simp only [Nat.pow_two, Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_comm m d,
      Nat.add_assoc]
  rw [h, Nat.add_sub_cancel_left]

def chirpDiff (p d m : Nat) := ((m+d)^2-m^2)%p

theorem qrd {p : Nat} (hp : Nat.Prime p) (odd : p ≠ 2) (d : Nat) (hd : d%p ≠ 0) :
    ((List.range p).map (chirpDiff p d)).Perm (List.range p) := by
  have lt := Nat.lt_of_le_of_ne hp.1 (Ne.symm odd)
  have hc := (coprimeShift hp (show 2%p ≠ 0 by rw [Nat.mod_eq_of_lt lt]; decide)).mul_right
    (coprimeShift hp hd)
  apply permRange (fun _ => Nat.mod_lt _ (Nat.lt_trans (by decide : 0 < 2) lt))
  intro m n hm hn e
  unfold chirpDiff at e
  rw [diffSquare, diffSquare] at e
  exact Nat.le_antisymm (affineLE hc hm e) (affineLE hc hn e.symm)

theorem qrdFamily (p : Nat) (h : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (d : Nat) (hd : d%p ≠ 0) :
    ((List.range p).map (chirpDiff p d)).Perm (List.range p) := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    exact qrd (primeByCheck (by decide) (by decide)) (by decide) d hd

/- D5–6. Additive rotation R (e.g. multiplication by a nontrivial
root of unity). The argument needs only a commutative cancellative
monoid and absence of nonzero fixed vectors. -/
section Orbit
variable {T : Type} [Zero T] [Add T]

theorem permSum (swap : ∀ a b c : T, a+(b+c) = b+(a+c))
    {u v : List T} (e : u.Perm v) : u.sum = v.sum := by
  induction e with
  | nil => rfl
  | cons x _ ih => exact congrArg (x + ·) ih
  | swap x y l => exact swap _ _ _
  | trans _ _ a b => exact a.trans b

theorem cyclic (R : T → T) (f : Nat → T) (n : Nat)
    (swap : ∀ a b c : T, a+(b+c) = b+(a+c))
    (cancel : ∀ a b c : T, a+b = a+c → b = c)
    (rz : R 0 = 0) (lin : ∀ a b, R (a+b) = R a + R b)
    (fixed : ∀ v, R v = v → v = 0) (step : ∀ i, R (f i) = f (i+1))
    (wrap : f n = f 0) : ((List.range n).map f).sum = 0 := by
  have aux (l : List Nat) :
      R (l.map f).sum = (l.map (f ∘ Nat.succ)).sum := by
    induction l with
    | nil => exact rz
    | cons i l ih => rw [List.map_cons, List.sum_cons, lin, step, ih]; rfl
  apply fixed
  apply cancel (f 0)
  rw [aux, ← List.map_map, ← List.sum_cons, ← List.map_cons, ← List.range_succ_eq_map,
      List.range_succ, List.map_append]
  have rotate (l : List T) (x : T) : (l ++ [x]).sum = x + l.sum := by
    induction l with
    | nil => rfl
    | cons y l ih => exact (congrArg (y + ·) ih).trans (swap _ _ _)
  change ((_ ++ [f n]) : List T).sum = _
  rw [wrap, rotate]

theorem qrdCancel {p : Nat} (hp : Nat.Prime p) (odd : p ≠ 2) (d : Nat) (hd : d%p ≠ 0)
    (swap : ∀ a b c : T, a+(b+c) = b+(a+c)) (f : Nat → T)
    (zero : ((List.range p).map f).sum = 0) :
    ((List.range p).map (f ∘ chirpDiff p d)).sum = 0 := by
  rw [← List.map_map]
  exact (permSum swap ((qrd hp odd d hd).map f)).trans zero

theorem zeroSum (right : ∀ a : T, a+0 = a) {l : List Nat} {f : Nat → T}
    (h : ∀ i, i ∈ l → f i = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e := ih (fun j hj => h j (List.mem_cons.mpr (.inr hj)))
    exact (congrArg (f i + ·) e).trans ((right _).trans (h i List.mem_cons_self))

-- The Fourier transform of the autocorrelation. For frequency k,
-- twist d acts by multiplication by the character at -kd.
def corr (p : Nat) (f : Nat → T) (d : Nat) :=
  ((List.range p).map (f ∘ chirpDiff p d)).sum

theorem qrdPower {p : Nat} (hp : Nat.Prime p) (odd : p ≠ 2)
    (swap : ∀ a b c : T, a+(b+c) = b+(a+c)) (right : ∀ a : T, a+0 = a)
    (f : Nat → T) (zero : ((List.range p).map f).sum = 0)
    (twist : Nat → T → T) (origin : ∀ x, twist 0 x = x) (tz : ∀ d, twist d 0 = 0) :
    ((List.range p).map (fun d => twist d (corr p f d))).sum =
      (List.replicate p (f 0)).sum := by
  have dc : corr p f 0 = (List.replicate p (f 0)).sum := by
    unfold corr
    have idn : (List.range p).map (f ∘ chirpDiff p 0) =
        (List.range p).map (fun _ => f 0) := by
      apply List.map_congr_left
      intro i _
      change f (((i+0)^2-i^2)%p) = _
      rw [Nat.add_zero, Nat.sub_self, Nat.zero_mod]
    rw [idn, List.map_const', List.length_range]
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hp.1)
  | succ n =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, origin, dc, List.map_map]
    have tail : ((List.range n).map
        ((fun d => twist d (corr (n+1) f d)) ∘ Nat.succ)).sum = 0 := by
      apply zeroSum right
      intro i hi
      have hd : (i+1)%(n+1) ≠ 0 := by
        rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (List.mem_range.mp hi))]
        exact Nat.succ_ne_zero _
      exact (congrArg (twist (i+1)) (qrdCancel hp odd (i+1) hd swap f zero)).trans (tz _)
    rw [tail, right]
end Orbit

theorem airy (a b : Rat) (h : a ≠ 0 ∨ b ≠ 0) :
    a*a-b*(-b) = a*a+b*b ∧ a*(-b)+b*a = 0 ∧ 0 < a*a+b*b := by
  rw [Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.mul_neg, Rat.mul_comm b a,
    Rat.neg_add_cancel]
  have l := square a
  have r := square b
  refine ⟨rfl, rfl, Rat.lt_of_le_of_ne (Rat.add_nonneg l.1 r.1) ?_⟩
  intro e
  have z := (sumZero l.1 r.1).mp e.symm
  exact h.elim (fun ne => ne (l.2.mp z.1)) (fun ne => ne (r.2.mp z.2))

/- D6. At each fork the two subtrees cover consecutive halves.
The leaf sum uses addition instead of a midpoint. -/
def tree : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | k+1, f => (tree k f + tree k (fun i => f (2^k+i)))/2

def leaves : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | k+1, f => leaves k f + leaves k (fun i => f (2^k+i))

theorem equalWeights (k : Nat) (f : Nat → Rat) :
    tree k f = leaves k (fun i => (1/(2:Rat)^k)*f i) := by
  induction k generalizing f with
  | zero => rw [tree, leaves, Rat.pow_zero, Rat.div_def,
      show (1 : Rat)⁻¹ = 1 by decide +kernel, Rat.one_mul, Rat.one_mul]
  | succ k ih =>
    have split (g : Nat → Rat) (j : Nat) :
        leaves j g / 2 = leaves j (fun i => g i / 2) := by
      induction j generalizing g with
      | zero => rfl
      | succ j h => rw [leaves, divSum, h, h, leaves]
    have half (x : Rat) : 1/(2:Rat)^k*x/2 = 1/(2:Rat)^(k+1)*x := by
      rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      simp only [Rat.mul_comm, mulSwap]
    rw [tree, ih, ih, divSum, split, split, leaves]
    simp only [half]

theorem constantTree (k : Nat) (a : Rat) : tree k (fun _ => a) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tree, ih, ← twice, Rat.mul_comm, Rat.mul_div_cancel (by decide +kernel)]

theorem weightSum (k : Nat) : leaves k (fun _ => 1/(2:Rat)^k) = 1 := by
  have e := equalWeights k (fun _ => 1)
  simp only [Rat.mul_one, constantTree] at e
  exact e.symm

theorem tilt (k : Nat) (f : Nat → Rat) (a b : Rat) :
    tree k (fun i => a+b*f i) = a+b*tree k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have m (u v : Rat) : (a+b*u+(a+b*v))/2 = a+b*((u+v)/2) := by
      apply cancelMul (show (2 : Rat) ≠ 0 by decide +kernel)
      rw [Rat.div_mul_cancel (by decide +kernel), Rat.add_mul, Rat.mul_assoc,
        Rat.div_mul_cancel (by decide +kernel), Rat.mul_comm a, twice, Rat.mul_add,
        Rat.add_assoc, Rat.add_assoc, Rat.add_left_comm (b*u)]
    rw [tree, ih, ih (fun i => f (2^k+i)), tree, m]

theorem centered (k : Nat) (f : Nat → Rat) (a b : Rat) :
    tree k (fun i => a+b*f i-(a+b*tree k f)) = 0 := by
  have e := tilt k f (a + -(a+b*tree k f)) b
  have h (x : Rat) : a+b*x-(a+b*tree k f) = a + -(a+b*tree k f) + b*x := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (b*x), ← Rat.add_assoc]
  simp only [h]
  rw [e, ← h, Rat.sub_self]

theorem lostSupport (k : Nat) :
    leaves k (fun _ => 1/(2:Rat)^k) - 1/(2:Rat)^k < 1 ∧
    ¬ ∃ l r : Rat, l+r = 1 ∧ l = r ∧ r = 0 := by
  have h : (0 : Rat) < 1/2^k := Rat.mul_pos (by decide +kernel)
    (Rat.inv_pos.mpr (Rat.pow_pos (by decide +kernel)))
  constructor
  · rw [weightSum, Rat.lt_iff_sub_pos, subSwap]
    exact h
  · rintro ⟨l,r,e,h₁,h₂⟩
    rw [h₁, h₂, Rat.zero_add] at e
    exact (by decide +kernel : (0 : Rat) ≠ 1) e

/- D7. Algebraic bounds for implicit shapes and a grid filter. -/
theorem subSquare (u v : Rat) :
    (u-v)*(u-v) = u*u+v*v-2*(u*v) := by
  rw [subMul, Rat.mul_comm u (u-v), Rat.mul_comm v (u-v), subMul, subMul,
      Rat.mul_comm v u, twice, Rat.sub_eq_add_neg (u*u-u*v), Rat.neg_sub]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]

theorem gyroidCeiling (s : Rat) :
    9 - 4*s*(3-s) = (2*s-3)^2 ∧ 0 ≤ (2*s-3)^2 := by
  have factor : 4*s*(3-s) = 12*s-4*(s*s) := by
    rw [Rat.mul_comm (4*s), subMul, mulSwap 3 4, ← Rat.mul_assoc 4 3,
        show (4 : Rat)*3 = 12 by decide +kernel, Rat.mul_comm s, Rat.mul_assoc]
  have expand : (2*s)*(2*s)+3*3-2*((2*s)*3) = 4*(s*s)+9-12*s := by
    have sq : (2*s)*(2*s) = (2*2)*(s*s) := by
      simp only [Rat.mul_assoc, Rat.mul_comm, mulSwap]
    rw [sq, show (3 : Rat)*3 = 9 by decide +kernel,
        show (2:Rat)*2 = 4 by decide +kernel, Rat.mul_comm (2*s) 3,
        ← Rat.mul_assoc 3 2, ← Rat.mul_assoc 2 (3*2) s,
        show (2:Rat)*(3*2) = 12 by decide +kernel]
  rw [Rat.pow_succ, Rat.pow_one]
  refine ⟨?_, (square _).1⟩
  rw [subSquare, expand, factor, Rat.sub_eq_add_neg 9, Rat.neg_sub]
  simp only [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_left_comm]

theorem rvachevProduct (x y r : Rat) (h : r*r = x*x+y*y) :
    (x+y-r)*(x+y+r) = 2*x*y := by
  rw [subMul, Rat.mul_add (x+y), Rat.mul_add r, Rat.mul_comm r (x+y),
      Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, ← Rat.add_assoc ((x+y)*r),
      Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg, h]
  rw [Rat.mul_add, Rat.add_mul, Rat.add_mul, Rat.mul_comm y x, twice, Rat.add_mul]
  have e : x*y+x*y - 0 = x*y+x*y := by
    rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  rw [← e]
  apply subBalance
  simp only [Rat.add_zero, Rat.add_assoc, Rat.add_left_comm]

theorem rvachevDiagonal (r : Rat) :
    (2-r)^2 = 2*(3-2*r)+(r*r-2) ∧ ((3-2*r)-3)^2-8 = 4*(r*r-2) := by
  constructor
  · rw [Rat.pow_succ, Rat.pow_one, subSquare, Rat.mul_comm 2 (3-2*r), subMul,
        show (2 : Rat)*2 = 4 by decide +kernel,
        show (3 : Rat)*2 = 4+2 by decide +kernel, Rat.mul_comm (2*r) 2]
    apply Rat.add_right_cancel (2:Rat)
    rw [Rat.add_assoc _ (r*r-2), Rat.sub_add_cancel]
    simp only [Rat.sub_eq_add_neg, Rat.add_comm, Rat.add_left_comm]
  · rw [Rat.sub_eq_add_neg 3, Rat.add_comm 3 (-(2*r)), Rat.add_sub_cancel,
        Rat.pow_succ, Rat.pow_one, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg,
        Rat.mul_comm 4, subMul, Rat.mul_comm (r*r) 4]
    have sq : (2*r)*(2*r) = 4*(r*r) := by
      rw [show (4 : Rat) = 2*2 by decide +kernel]
      simp only [Rat.mul_assoc, Rat.mul_comm, mulSwap]
    rw [sq, show (2 : Rat)*4 = 8 by decide +kernel]

theorem helmholtzNyquist :
    1 / (1+4*1*(1:Rat)^2) = 1/5 ∧ 1 / (1+4*2*(1:Rat)^2) = 1/9 := by
  decide +kernel

/- D8. A footprint relates each cutter center to the points it covers. -/
def minkowskiDilate {α : Type u} (cover : α → α → Prop) (S : α → Prop) (y : α) : Prop :=
  ∃ x, S x ∧ cover x y

def minkowskiErode {α : Type u} (cover : α → α → Prop) (S : α → Prop) (x : α) : Prop :=
  ∀ y, cover x y → S y

def minkowskiOpen {α : Type u} (cover : α → α → Prop) (S : α → Prop) : α → Prop :=
  minkowskiDilate cover (minkowskiErode cover S)

def minkowskiClose {α : Type u} (cover : α → α → Prop) (S : α → Prop) : α → Prop :=
  minkowskiErode cover (minkowskiDilate cover S)

theorem minkowskiOpening {α : Type u} (cover : α → α → Prop) (S : α → Prop) :
    (∀ y, minkowskiOpen cover S y → S y) ∧
    minkowskiOpen cover (minkowskiOpen cover S) = minkowskiOpen cover S := by
  have inside : ∀ (T : α → Prop) y, minkowskiOpen cover T y → T y := by
    rintro T y ⟨x, hx, hxy⟩
    exact hx y hxy
  refine ⟨inside S, funext fun y => propext ⟨inside (minkowskiOpen cover S) y, ?_⟩⟩
  rintro ⟨x, hx, hxy⟩
  exact ⟨x, fun z hxz => ⟨x, hx, hxz⟩, hxy⟩

theorem minkowskiClosing {α : Type u} (cover : α → α → Prop) (S : α → Prop) :
    (∀ x, S x → minkowskiClose cover S x) ∧
    minkowskiClose cover (minkowskiClose cover S) = minkowskiClose cover S := by
  have outside : ∀ (T : α → Prop) x, T x → minkowskiClose cover T x :=
    fun _ x hx _ hxy => ⟨x, hx, hxy⟩
  refine ⟨outside S, funext fun x => propext ⟨?_, outside (minkowskiClose cover S) x⟩⟩
  intro hx y hxy
  obtain ⟨z, hz, hzy⟩ := hx y hxy
  exact hz y hzy

theorem minkowskiComplement {α : Type u} (cover : α → α → Prop) (S : α → Prop) :
    (fun x => ¬ minkowskiOpen cover (fun y => ¬ S y) x) =
      minkowskiClose (fun x y => cover y x) S := by
  classical
  apply funext
  intro x
  apply propext
  constructor
  · intro h y hy
    apply Classical.byContradiction
    intro missing
    exact h ⟨y, fun z hz hsz => missing ⟨z, hsz, hz⟩, hy⟩
  · rintro h ⟨y, hy, hyx⟩
    obtain ⟨z, hs, hz⟩ := h y hyx
    exact hy z hz hs

theorem minkowskiReflection (B : Int → Prop) (x y : Int) :
    B (x-y) ↔ (fun d => B (-d)) (y-x) := by
  rw [show x-y = -(y-x) by omega]

-- t is squared frequency, with damping 1/4.
def chatterDen (t : Rat) : Rat := (1-t)^2 + t/4

theorem chatterSquare (t : Rat) :
    5*(1-t) + 4*chatterDen t = (2*(1-t)+1)^2 ∧ 0 ≤ (2*(1-t)+1)^2 := by
  have expand (x : Rat) : (2*x+1)^2 = 4*x^2+4*x+1 := by
    have sq : (2*x)*(2*x) = 4*(x*x) := by
      rw [show (4 : Rat) = 2*2 by decide +kernel]
      simp only [Rat.mul_assoc, Rat.mul_comm, mulSwap]
    rw [Rat.pow_succ, Rat.pow_one, Rat.pow_succ, Rat.pow_one,
      Rat.add_mul, Rat.mul_add (2*x), Rat.mul_one, Rat.one_mul, sq, Rat.add_assoc,
      ← Rat.add_assoc (2*x), ← twice, ← Rat.mul_assoc 2 2 x,
      show (2 : Rat)*2 = 4 by decide +kernel, ← Rat.add_assoc]
  rw [expand]
  constructor
  · unfold chatterDen
    rw [Rat.mul_add 4, Rat.mul_comm 4 (t/4), Rat.div_mul_cancel (by decide +kernel),
      show (5 : Rat) = 4+1 by decide +kernel, Rat.add_mul, Rat.one_mul]
    calc
      _ = (4*(1-t)^2 + 4*(1-t)) + ((1-t)+t) := by
        simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ = _ := by rw [Rat.sub_add_cancel]
  · rw [← expand, Rat.pow_succ, Rat.pow_one]
    exact (square _).1

theorem chatterTransfer (t : Rat) (ht : 0 ≤ t) :
    -(4/5 : Rat) ≤ (1-t)/chatterDen t := by
  have ht4 : 0 ≤ t/4 := Rat.mul_nonneg ht (by decide +kernel)
  have tSq : 0 ≤ (1-t)^2 := by rw [Rat.pow_succ, Rat.pow_one]; exact (square _).1
  have hd : 0 < chatterDen t := by
    refine Rat.lt_of_le_of_ne (Rat.add_nonneg tSq ht4) ?_
    intro h
    have hz := (sumZero tSq ht4).mp h.symm
    have hzero : t = 0 := by
      have eq := congrArg (· * (4 : Rat)) hz.2
      rwa [Rat.div_mul_cancel (by decide +kernel), Rat.zero_mul] at eq
    exact (by decide +kernel : ((1:Rat)-0)^2 ≠ 0) (hzero ▸ hz.1)
  have hs := (chatterSquare t).1.symm ▸ (chatterSquare t).2
  have hc : -(4/5 : Rat)*chatterDen t ≤ 1-t := by
    apply Rat.le_of_mul_le_mul_left (c := 5) _ (by decide +kernel)
    rw [← Rat.mul_assoc, show (5 : Rat)*(-(4/5)) = -4 by decide +kernel, Rat.neg_mul,
      Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.neg_neg]
    exact hs
  have h := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  rw [← Rat.div_def, Rat.mul_div_cancel (Rat.ne_of_gt hd)] at h
  exact h

theorem chatterAttainment :
    (1-3/2)/chatterDen (3/2) = -(4/5 : Rat) ∧
    (1-(3/2 : Rat)^2)/chatterDen ((3/2)^2) = -(10/17 : Rat) := by
  decide +kernel

-- Check the critical depth on the negative-real branch, where its denominator is positive.
theorem chatterDepthFloor (K g : Rat) (hK : 0 < K) (hg : g < 0) (floor : -(4/5 : Rat) ≤ g) :
    5/(8*K) ≤ 1/(2*K*(-g)) ∧
    1/(2*K*(-(-(4/5 : Rat)))) = 5/(8*K) := by
  have hk2 := Rat.mul_pos (by decide +kernel : (0 : Rat) < 2) hK
  have hk8 := Rat.mul_pos (by decide +kernel : (0 : Rat) < 8) hK
  have hg' : 0 < -g := by simpa only [Rat.sub_eq_add_neg, Rat.zero_add] using
    (Rat.lt_iff_sub_pos ..).mp hg
  have hd := Rat.mul_pos hk2 hg'
  have eq : 5*(2*K*(4/5)) = 8*K := by
    calc
      _ = (5*2*(4/5))*K := by simp only [Rat.mul_assoc, Rat.mul_comm, mulSwap]
      _ = _ := by rw [show (5*2*(4/5) : Rat) = 8 by decide +kernel]
  have clear (a d c : Rat) (h : d ≠ 0) : a/d*c*d = a*c := by
    rw [Rat.mul_assoc, Rat.mul_comm c d, ← Rat.mul_assoc, Rat.div_mul_cancel h]
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := 8*K) _ hk8
    apply Rat.le_of_mul_le_mul_right (c := 2*K*(-g)) _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hk8), clear 1 _ _ (Rat.ne_of_gt hd),
      Rat.one_mul, ← eq]
    exact Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left
        (by simpa only [Rat.neg_neg] using Rat.neg_le_neg floor) (Rat.le_of_lt hk2))
      (by decide +kernel)
  · rw [Rat.neg_neg]
    have h : 0 < 2*K*(4/5) := Rat.mul_pos hk2 (by decide +kernel)
    apply cancelMul (Rat.ne_of_gt h)
    apply cancelMul (Rat.ne_of_gt hk8)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h), Rat.one_mul,
      clear 5 _ _ (Rat.ne_of_gt hk8), eq]

theorem scallopIdentity (R s h : Rat) :
    (R-h)^2 = R^2-(s/2)^2 ↔ 8*R*h = s^2+4*h^2 := by
  have hs : 4*(s/2)^2 = s^2 := by
    rw [Rat.pow_succ, Rat.pow_one, Rat.pow_succ, Rat.pow_one,
      show (4 : Rat) = 2*2 by decide +kernel, Rat.mul_comm (2*2)]
    calc
      _ = (s/2*2)*(s/2*2) := by simp only [Rat.mul_comm, mulSwap]
      _ = _ := by rw [Rat.div_mul_cancel (by decide +kernel)]
  have h8 : 4*(2*(R*h)) = 8*R*h := by
    rw [← Rat.mul_assoc 4, ← Rat.mul_assoc, show (4*2 : Rat) = 8 by decide +kernel]
  have hscale (x y : Rat) : x = y ↔ 4*x = 4*y :=
    ⟨congrArg (4*·), fun e => by
      apply cancelMul (show (4 : Rat) ≠ 0 by decide +kernel)
      simpa only [Rat.mul_comm] using e⟩
  rw [hscale, Rat.mul_comm 4 ((R-h)^2), Rat.mul_comm 4 (R^2-(s/2)^2),
    subMul, Rat.mul_comm ((s/2)^2), hs,
    show (R-h)^2 = R^2+h^2-2*(R*h) by
      simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using subSquare R h,
    subMul, Rat.add_mul, Rat.mul_comm (2*(R*h)), h8, Rat.mul_comm (h^2)]
  constructor
  · intro e
    have k := congrArg (· + 8*R*h) e
    rw [Rat.sub_add_cancel, Rat.sub_eq_add_neg, Rat.add_assoc] at k
    have l := Rat.add_left_cancel (R^2*4) k
    have m := congrArg (· + s^2) l
    rw [Rat.add_comm (-s^2), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at m
    exact m.symm.trans (Rat.add_comm ..)
  · intro e
    rw [e, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc,
      Rat.add_left_comm (4*h^2), Rat.add_neg_cancel, Rat.add_zero,
      ← Rat.sub_eq_add_neg]

theorem scallopHeight (R s h : Rat) (hR : 0 < R) (chord : (R-h)^2 = R^2-(s/2)^2) :
    h = s^2/(8*R)+h^2/(2*R) := by
  have h2 := Rat.ne_of_gt (Rat.mul_pos (by decide +kernel : (0 : Rat) < 2) hR)
  have h8 := Rat.ne_of_gt (Rat.mul_pos (by decide +kernel : (0 : Rat) < 8) hR)
  have scale : 8*R = (2*R)*4 := by
    rw [Rat.mul_comm (2*R), ← Rat.mul_assoc, show (4*2 : Rat) = 8 by decide +kernel]
  apply cancelMul h8
  rw [Rat.mul_comm h, Rat.mul_assoc, Rat.add_mul, Rat.div_mul_cancel h8,
    scale, ← Rat.mul_assoc (h^2/(2*R)), Rat.div_mul_cancel h2, Rat.mul_comm (h^2) 4]
  simpa only [Rat.mul_assoc] using (scallopIdentity R s h).mp chord

theorem scallopCurvature (R κ : Rat) (hR : 0 < R) (hκ : 0 ≤ κ) :
    1/R ≤ 1/R+κ ∧ 0 < 1/R ∧
    (0 < 1/R-κ ↔ κ < 1/R) ∧ (1/R-κ = 0 ↔ κ = 1/R) := by
  refine ⟨?_, ?_, (Rat.lt_iff_sub_pos ..).symm, subZero.trans eq_comm⟩
  · simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := 1/R)).mpr hκ
  · rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr hR

-- Polynomial primitives for stress and for its first moment about z = 0.
def skinForcePrimitive (z : Rat) : Rat := z^3-z

def skinMomentPrimitive (z : Rat) : Rat := 3*z^4/4-z^2/2

theorem skinningWitness :
    (skinForcePrimitive 1-skinForcePrimitive (-1) = 0 ∧
      skinMomentPrimitive 1-skinMomentPrimitive (-1) = 0) ∧
    (8*(skinForcePrimitive (1/2)-skinForcePrimitive (-(1/2))) = -6 ∧
      skinMomentPrimitive (1/2)-skinMomentPrimitive (-(1/2)) = 0) ∧
    (8*(skinForcePrimitive (1/2)-skinForcePrimitive (-1)) = -3 ∧
      64*(skinMomentPrimitive (1/2)-skinMomentPrimitive (-1)) = -21 ∧
      skinMomentPrimitive (1/2)-skinMomentPrimitive (-1) ≠ 0) := by
  decide +kernel

theorem taylorToolLife (V : Rat) (hV : 0 < V) :
    2+V^3-3*V = (V-1)^2*(V+2) ∧
    0 ≤ 2+V^3-3*V ∧ (2+V^3-3*V = 0 ↔ V = 1) := by
  have factor : (V-1)^2*(V+2) = 2+V^3-3*V := by
    rw [Rat.pow_succ, Rat.pow_one, subSquare, Rat.mul_add,
      show (1 : Rat)*1 = 1 by decide +kernel, Rat.mul_one, subMul, subMul,
      Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul, Rat.mul_assoc 2 V V,
      Rat.mul_comm (V*V) 2, Rat.mul_assoc, show (2 : Rat)*V*2 = 4*V by
        rw [Rat.mul_comm, ← Rat.mul_assoc, show (2 : Rat)*2 = 4 by decide +kernel],
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.pow_succ, Rat.pow_succ, Rat.pow_one]
    have e : V + -(4*V) = -(3*V) := by
      calc
        _ = (1-4)*V := by rw [subMul, Rat.one_mul, Rat.sub_eq_add_neg]
        _ = _ := by rw [show (1:Rat)-4 = -3 by decide +kernel, Rat.neg_mul]
    calc
      _ = (2+(V*V)*V) + ((V+ -(4*V)) + (2*(V*V)+ -(2*(V*V)))) := by
        simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm, Rat.mul_assoc]
      _ = _ := by rw [e, Rat.add_neg_cancel, Rat.add_zero]
  have hp := scaledSquare (addPos hV (by decide +kernel : (0 : Rat) < 2)) (V-1)
  have e : (V+2)*((V-1)*(V-1)) = 2+V^3-3*V := by
    rw [← factor, Rat.pow_succ, Rat.pow_one, Rat.mul_comm]
  rw [e] at hp
  exact ⟨factor.symm, hp.1, hp.2.trans subZero⟩

end Industrial
