import BoundaryLeakage.DiscreteIVT

namespace MatrixWallAndMargin
open DiscreteIVT

-- An integer is represented by pos - neg. No cancellation is needed for signs.
structure Difference where
  pos : Nat
  neg : Nat

def encode : Int → Difference
  | .ofNat a => ⟨a,0⟩
  | .negSucc a => ⟨0,a+1⟩

def plus (x y : Difference) : Difference := ⟨x.pos+y.pos, x.neg+y.neg⟩
def minus (x y : Difference) : Difference := ⟨x.pos+y.neg, x.neg+y.pos⟩
def times (x y : Difference) : Difference :=
  ⟨x.pos*y.pos+x.neg*y.neg, x.pos*y.neg+x.neg*y.pos⟩
def scale (q : Nat) (x : Difference) : Difference := ⟨q*x.pos, q*x.neg⟩
def Positive (x : Difference) := x.neg < x.pos
def Negative (x : Difference) := x.pos < x.neg

structure Matrix where
  a : Difference
  b : Difference
  c : Difference
  d : Difference

def matrix (a b c d : Int) : Matrix := ⟨encode a, encode b, encode c, encode d⟩
def det (A : Matrix) := minus (times A.a A.d) (times A.b A.c)
def dilate (q : Nat) (A : Matrix) : Matrix :=
  ⟨scale q A.a, scale q A.b, scale q A.c, scale q A.d⟩
def add (A B : Matrix) : Matrix :=
  ⟨plus A.a B.a, plus A.b B.b, plus A.c B.c, plus A.d B.d⟩
def homotopy (A B : Matrix) (q t : Nat) := add (dilate (q-t) A) (dilate t B)

theorem product_assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem scale_product (q a b : Nat) : q*a*(q*b) = q*q*(a*b) := by
  rw [product_assoc, ← product_assoc a, Nat.mul_comm a q, product_assoc q a,
    product_assoc q q]

theorem times_scale (q : Nat) (x y : Difference) :
    times (scale q x) (scale q y) = scale (q*q) (times x y) := by
  change Difference.mk (q*x.pos*(q*y.pos)+q*x.neg*(q*y.neg))
    (q*x.pos*(q*y.neg)+q*x.neg*(q*y.pos)) =
    Difference.mk (q*q*(x.pos*y.pos+x.neg*y.neg)) (q*q*(x.pos*y.neg+x.neg*y.pos))
  rw [scale_product, scale_product, scale_product, scale_product, Nat.mul_add, Nat.mul_add (q*q)]

theorem minus_scale (q : Nat) (x y : Difference) :
    minus (scale q x) (scale q y) = scale q (minus x y) := by
  change Difference.mk (q*x.pos+q*y.neg) (q*x.neg+q*y.pos) =
    Difference.mk (q*(x.pos+y.neg)) (q*(x.neg+y.pos))
  rw [Nat.mul_add, Nat.mul_add]

theorem det_scale (A : Matrix) (q : Nat) : det (dilate q A) = scale (q*q) (det A) := by
  change minus (times (scale q A.a) (scale q A.d)) (times (scale q A.b) (scale q A.c)) = _
  rw [times_scale, times_scale, minus_scale]; rfl

theorem plus_zero (x y : Difference) : plus x (scale 0 y) = x := by
  change Difference.mk (x.pos+0*y.pos) (x.neg+0*y.neg) = x
  rw [Nat.zero_mul, Nat.zero_mul]; rfl

theorem zero_plus (x y : Difference) : plus (scale 0 x) y = y := by
  change Difference.mk (0*x.pos+y.pos) (0*x.neg+y.neg) = y
  rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]

theorem homotopy_start (A B : Matrix) (q : Nat) : homotopy A B q 0 = dilate q A := by
  unfold homotopy add dilate
  dsimp only
  rw [plus_zero, plus_zero, plus_zero, plus_zero]
  rfl

theorem homotopy_end (A B : Matrix) (q : Nat) : homotopy A B q q = dilate q B := by
  unfold homotopy add dilate
  dsimp only
  rw [Nat.sub_self, zero_plus, zero_plus, zero_plus, zero_plus]

variable {A B : Matrix} {q : Nat}

theorem start_positive (B : Matrix) (ha : Positive (det A)) (hq : 0 < q) :
    Positive (det (homotopy A B q 0)) := by
  rw [homotopy_start, det_scale]
  exact Nat.mul_lt_mul_of_pos_left ha (Nat.mul_pos hq hq)

theorem end_negative (A : Matrix) (hb : Negative (det B)) (hq : 0 < q) :
    Negative (det (homotopy A B q q)) := by
  rw [homotopy_end, det_scale]
  exact Nat.mul_lt_mul_of_pos_left hb (Nat.mul_pos hq hq)

theorem sign_bracket (f : Nat → Difference) (h : Positive (f 0)) {n : Nat}
    (e : (f n).pos ≤ (f n).neg) :
    ∃ i, i < n ∧ Positive (f i) ∧ (f (i+1)).pos ≤ (f (i+1)).neg := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge e h)
  | succ n ih =>
    rcases Nat.lt_or_ge (f n).neg (f n).pos with a | a
    · exact ⟨n, Nat.lt_succ_self _, a, e⟩
    · obtain ⟨i,r,p,s⟩ := ih a
      exact ⟨i, Nat.lt_succ_of_lt r, p, s⟩

theorem det_homotopy_sign_change (ha : Positive (det A)) (hb : Negative (det B))
    (hq : 0 < q) :
    ∃ i, i < q ∧ Positive (det (homotopy A B q i)) ∧
      (det (homotopy A B q (i+1))).pos ≤ (det (homotopy A B q (i+1))).neg :=
  sign_bracket (fun i => det (homotopy A B q i)) (start_positive B ha hq)
    (Nat.le_of_lt (end_negative A hb hq))

theorem double_sub (q t : Nat) : (q+q)-(t+t) = (q-t)+(q-t) := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    cases q with
    | zero => rw [Nat.zero_add, Nat.zero_sub, Nat.zero_sub]
    | succ q =>
      rw [Nat.succ_add, Nat.succ_add t, Nat.succ_sub_succ_eq_sub,
        Nat.succ_sub_succ_eq_sub, Nat.add_succ q, Nat.add_succ t, Nat.succ_sub_succ_eq_sub, ih]

theorem double_mul (q x : Nat) : (q+q)*x = 2*(q*x) := by
  rw [Nat.mul_comm (q+q), Nat.mul_add, Nat.mul_comm x q, Nat.succ_mul, Nat.one_mul]

theorem double_entry (x y : Difference) (u v : Nat) :
    plus (scale (u+u) x) (scale (v+v) y) = scale 2 (plus (scale u x) (scale v y)) := by
  change Difference.mk ((u+u)*x.pos+(v+v)*y.pos) ((u+u)*x.neg+(v+v)*y.neg) =
    Difference.mk (2*(u*x.pos+v*y.pos)) (2*(u*x.neg+v*y.neg))
  rw [double_mul, double_mul, double_mul, double_mul, Nat.mul_add, Nat.mul_add]

theorem refine_mesh (A B : Matrix) (q t : Nat) :
    homotopy A B (q+q) (t+t) = dilate 2 (homotopy A B q t) := by
  unfold homotopy add dilate
  dsimp only
  rw [double_sub, double_entry, double_entry, double_entry, double_entry]

def Bracket (A B : Matrix) (q t : Nat) :=
  t < q ∧ Positive (det (homotopy A B q t)) ∧
    (det (homotopy A B q (t+1))).pos ≤ (det (homotopy A B q (t+1))).neg

theorem bisect_bracket {t : Nat} (h : Bracket A B q t) :
    Bracket A B (q+q) (t+t) ∨ Bracket A B (q+q) (t+t+1) := by
  obtain ⟨r,p,s⟩ := h
  have bound : t+t+1 < q+q := by
    have e := Nat.add_le_add r r
    rw [Nat.succ_add] at e
    exact e
  let mid := det (homotopy A B (q+q) (t+t+1))
  rcases Nat.lt_or_ge mid.neg mid.pos with a | a
  · refine Or.inr ⟨bound,a,?_⟩
    have e : t+t+1+1 = (t+1)+(t+1) := by rw [Nat.succ_add t (t+1)]; rfl
    rw [e, refine_mesh, det_scale]
    exact Nat.mul_le_mul_left (2*2) s
  · refine Or.inl ⟨Nat.lt_of_succ_lt bound,?_,a⟩
    rw [refine_mesh, det_scale]
    exact Nat.mul_lt_mul_of_pos_left p (by decide : 0 < 2*2)

def signBit (x : Difference) := decide (x.neg < x.pos)
def labels (A B : Matrix) (q i : Nat) := signBit (det (homotopy A B q i))

theorem sign_odd (ha : Positive (det A)) (hb : Negative (det B)) (hq : 0 < q) :
    transitions (labels A B q) q % 2 = 1 := by
  apply boundary_transitions_odd
  have a : labels A B q 0 = true := decide_eq_true (start_positive B ha hq)
  have b : labels A B q q = false := decide_eq_false (Nat.lt_asymm (end_negative A hb hq))
  rw [a,b]; decide

theorem sign_slope (ha : Positive (det A)) (hb : Negative (det B)) (hq : 0 < q) :
    ∃ i, i < q ∧ q * edge (labels A B q i) (labels A B q (i+1)) = q := by
  obtain ⟨i,r,p,s⟩ := det_homotopy_sign_change ha hb hq
  have a : labels A B q i = true := decide_eq_true p
  have b : labels A B q (i+1) = false := decide_eq_false (Nat.not_lt_of_ge s)
  exact ⟨i,r,by rw [a,b]; exact Nat.mul_one _⟩

-- Absolute difference on cleared numerators.
def gap : Nat → Nat → Nat
  | 0, b => b
  | a+1, 0 => a+1
  | a+1, b+1 => gap a b

theorem gap_self (a : Nat) : gap a a = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem gap_symm (a b : Nat) : gap a b = gap b a := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih => cases b with
    | zero => rfl
    | succ b => exact ih b

theorem gap_upper (a b : Nat) : a ≤ b + gap a b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    cases b with
    | zero => rw [Nat.zero_add]; exact Nat.le_refl _
    | succ b => rw [Nat.succ_add]; exact Nat.succ_le_succ (ih b)

theorem gap_bound {a b d : Nat} (h : a ≤ b+d) (e : b ≤ a+d) : gap a b ≤ d := by
  induction a generalizing b with
  | zero => rw [Nat.zero_add] at e; exact e
  | succ a ih =>
    cases b with
    | zero => rw [Nat.zero_add] at h; exact h
    | succ b =>
      rw [Nat.succ_add] at h e
      exact ih (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ e)

theorem sum_upper (a b c d : Nat) : a+b ≤ c+d+(gap a c + gap b d) := by
  rw [Nat.add_add_add_comm c d]
  exact Nat.add_le_add (gap_upper _ _) (gap_upper _ _)

theorem signed_margin_bound (a b c d : Nat) : gap (a+d) (c+b) ≤ gap a c + gap b d := by
  apply gap_bound
  · rw [gap_symm b d]; exact sum_upper _ _ _ _
  · rw [gap_symm a c]; exact sum_upper _ _ _ _

-- Two distinguished coordinates and n further coordinates.
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

structure Point (n : Nat) where
  x : Nat
  y : Nat
  rest : Nat → Nat
  den : Nat
  positive : 0 < den
  normalized : x + y + total rest n = den

variable {n : Nat}

def l1 (p r : Point n) :=
  gap (p.x*r.den) (r.x*p.den) + gap (p.y*r.den) (r.y*p.den) +
    total (fun i => gap (p.rest i*r.den) (r.rest i*p.den)) n

def marginDistance (p r : Point n) :=
  gap (p.x*r.den + r.y*p.den) (r.x*p.den + p.y*r.den)

theorem margin_lipschitz (p r : Point n) : marginDistance p r ≤ l1 p r :=
  Nat.le_trans (signed_margin_bound _ _ _ _) (Nat.le_add_right _ _)

theorem margin_self (p : Point n) : marginDistance p p = 0 := gap_self _

theorem margin_symmetric (p r : Point n) : marginDistance p r = marginDistance r p :=
  gap_symm _ _

-- A tie goes to the first coordinate. Codes 0 and 2 translate -1 and +1 by one.
def hard (x y : Nat) := if y ≤ x then 2 else 0

theorem tie_label (a : Nat) : hard a a = 2 := ite_eq_left (Nat.le_refl a)

theorem strict_label {a b : Nat} (h : a < b) : hard a b = 0 :=
  ite_eq_right (Nat.not_le_of_gt h)

theorem jump_two (k : Nat) : gap (hard (k+1) (k+1)) (hard k (k+2)) = 2 := by
  rw [tie_label, strict_label (Nat.lt_succ_of_lt (Nat.lt_succ_self k))]; rfl

theorem gap_next (a : Nat) : gap a (a+1) = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem hard_distance (k : Nat) :
    gap (k+1) k + gap (k+1) (k+2) = 2 := by
  rw [gap_symm (k+1) k, gap_next, gap_next]

theorem hard_normalized (k : Nat) : k+(k+2) = (k+1)+(k+1) := by
  rw [Nat.succ_add]; rfl

theorem hard_unbounded (L : Nat) :
    L * (gap (L+1) L + gap (L+1) (L+2)) <
      ((L+1)+(L+1)) * gap (hard (L+1) (L+1)) (hard L (L+2)) := by
  rw [hard_distance, jump_two, Nat.mul_comm L, Nat.mul_comm _ 2]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (by decide)

end MatrixWallAndMargin
