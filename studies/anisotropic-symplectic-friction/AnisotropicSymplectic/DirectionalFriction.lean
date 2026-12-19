import AnisotropicSymplectic.Rational

namespace Mechanics
open Scalar
variable {A : Type} [Scalar A]

structure Matrix (A : Type) where
  a : A
  b : A
  c : A
  d : A

def act (m : Matrix A) (v : A × A) := (m.a*v.1+m.b*v.2,m.c*v.1+m.d*v.2)
def det (m : Matrix A) := m.a*m.d + -(m.b*m.c)
def trace (m : Matrix A) := m.a+m.d
def product (m n : Matrix A) : Matrix A :=
  ⟨m.a*n.a+m.b*n.c,m.a*n.b+m.b*n.d,m.c*n.a+m.d*n.c,m.c*n.b+m.d*n.d⟩
def transpose (m : Matrix A) : Matrix A := ⟨m.a,m.c,m.b,m.d⟩
def diag (x y : A) : Matrix A := ⟨x,0,0,y⟩
def characteristic (m : Matrix A) (z : A) := det ⟨z + -m.a,-m.b,-m.c,z + -m.d⟩

/-- u is the dimensionless curvature αλ. -/
def tau (u b : A) := 1 + -u + b
def companion (u b : A) : Matrix A := ⟨tau u b,-b,1,0⟩
def poly (t b z : A) := z*z + -(t*z) + b
def next (u b x y : A) := tau u b*x + -(b*y)

theorem recurrence (α k b x y : A) :
    act (companion (α*k) b) (x,y) = (next (α*k) b x y,x) := by
  unfold act companion next
  dsimp only
  rw [nm, om, zm, az]

theorem determinant (u b : A) : det (companion u b) = b := by
  unfold det companion
  dsimp only
  rw [mz, mo, nn, za]

theorem companionTrace (u b : A) : trace (companion u b) = tau u b := az _

theorem characteristicFormula (m : Matrix A) (z : A) :
    characteristic m z = poly (trace m) (det m) z := by
  unfold characteristic poly trace det
  dsimp only
  polynomial

theorem companionPolynomial (u b z : A) :
    characteristic (companion u b) z = poly (tau u b) b z := by
  rw [characteristicFormula, companionTrace, determinant]

def inside (x : A) := Pos (1 + -x) ∧ Pos (1+x)
def jury (t b : A) := Pos (poly t b 1) ∧ Pos (poly t b (-1)) ∧ inside b

theorem atOne (u b : A) : poly (tau u b) b 1 = u := by
  unfold poly tau
  polynomial

theorem atMinusOne (u b : A) : poly (tau u b) b (-1) = (1+b)+(1+b) + -u := by
  unfold poly tau
  polynomial

theorem doublePos (x : A) : Pos (x+x) ↔ Pos x := by
  refine ⟨fun p => ?_, fun p => plus p p⟩
  rcases sign x with e | q | q
  · rw [e, az] at p; exact False.elim (empty p)
  · exact q
  · have v := plus p (plus q q)
    rw [← na, an] at v
    exact False.elim (empty v)

theorem juryEnvelope (u b : A) :
    jury (tau u b) b ↔ Pos u ∧ Pos ((1+b)+(1+b) + -u) ∧ Pos (1 + -b) := by
  unfold jury inside
  rw [atOne, atMinusOne]
  constructor
  · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  · rintro ⟨p,q,r⟩
    have h := plus q p
    rw [cancel] at h
    exact ⟨p,q,r,(doublePos _).mp h⟩

theorem juryCliff (b : A) : poly (tau ((1+b)+(1+b)) b) b (-1) = 0 := by
  rw [atMinusOne, an]

theorem squarePlus {y : A} (x : A) (p : Pos y) : Pos (x*x+y) := by
  rcases sign x with e | q | q
  · rw [e, mz, za]; exact p
  · exact plus (times q q) p
  · rw [← squareNeg]; exact plus (times q q) p

theorem sameSign {x y : A} (s : Pos (x+y)) (p : Pos (x*y)) : Pos x ∧ Pos y := by
  have a := squarePlus x p
  rw [← dist] at a
  have h : Pos x := by
    rcases sign x with e | q | q
    · rw [e, zm] at a; exact False.elim (empty a)
    · exact q
    · have v := plus a (times q s)
      rw [nm, an] at v
      exact False.elim (empty v)
  refine ⟨h, ?_⟩
  rcases sign y with e | q | q
  · rw [e, mz] at p; exact False.elim (empty p)
  · exact q
  · have v := plus p (times h q)
    rw [mn, an] at v
    exact False.elim (empty v)

theorem realFactors (x y z : A) :
    poly (x+y) (x*y) z = (z + -x)*(z + -y) := by
  unfold poly
  polynomial

theorem realJury (x y : A) : jury (x+y) (x*y) ↔ inside x ∧ inside y := by
  have l : poly (x+y) (x*y) (-1) = (1+x)*(1+y) := by unfold poly; polynomial
  unfold jury
  rw [l, realFactors]
  constructor
  · rintro ⟨p,q,r,_⟩
    have a := plus p r
    have b := plus q r
    have e : (1 + -x)*(1 + -y)+(1 + -(x*y)) = (1 + -x)+(1 + -y) := by polynomial
    have f : (1+x)*(1+y)+(1 + -(x*y)) = (1+x)+(1+y) := by polynomial
    rw [e] at a
    rw [f] at b
    exact ⟨⟨(sameSign a p).1,(sameSign b q).1⟩,⟨(sameSign a p).2,(sameSign b q).2⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    refine ⟨times a c,times b d,(doublePos _).mp ?_,(doublePos _).mp ?_⟩
    · have e : (1 + -(x*y))+(1 + -(x*y)) = (1 + -x)*(1+y)+(1+x)*(1 + -y) := by polynomial
      rw [e]; exact plus (times a d) (times b c)
    · have e : (1+x*y)+(1+x*y) = (1 + -x)*(1 + -y)+(1+x)*(1+y) := by polynomial
      rw [e]; exact plus (times a c) (times b d)

theorem complexFactors (x y z : A) :
    poly (x+x) (x*x+y*y) z = (z + -x)*(z + -x)+y*y := by
  unfold poly
  polynomial

theorem complexJury (x y : A) (hy : y ≠ 0) :
    jury (x+x) (x*x+y*y) ↔ Pos (1 + -(x*x+y*y)) := by
  unfold jury
  rw [complexFactors, complexFactors]
  have p := squarePos hy
  exact ⟨fun h => h.2.2.1, fun q =>
    ⟨squarePlus _ p,squarePlus _ p,q,plus unit (squarePlus _ p)⟩⟩

theorem deadbeat (x y : A) : next 1 0 x y = 0 := by
  unfold next tau
  rw [an, az, zm, zm, nz, az]

theorem transverse {α k : A} (h : α*k=1) (x y : A) : next (α*k) 0 x y = 0 := by
  rw [h, deadbeat]

theorem memoryShift (v : A × A) : act (companion 1 0) v = (0,v.1) := by
  unfold act companion tau
  dsimp only
  rw [an, az, nz, zm, zm, az, om, az]

theorem nilpotent (v : A × A) : act (companion 1 0) (act (companion 1 0) v) = (0,0) := by
  rw [memoryShift, memoryShift]

theorem memoryNecessary {b : A} (h : ∀ x y, next 1 b x y = 0) : b=0 := by
  have e := h 1 0
  unfold next tau at e
  rw [an, za, mo, mz, nz, az] at e
  exact e

def radius (s : A) := 1 + -s
def critical (s : A) := radius s * radius s

theorem criticalTrace (s : A) : tau (s*s) (critical s) = radius s + radius s := by
  unfold tau critical radius
  polynomial

theorem repeatedRoot (s z : A) :
    poly (tau (s*s) (critical s)) (critical s) z = (z + -radius s)*(z + -radius s) := by
  rw [criticalTrace]
  exact realFactors _ _ _

theorem discriminantZero (s : A) :
    tau (s*s) (critical s)*tau (s*s) (critical s) = (1+1)*(1+1)*critical s := by
  rw [criticalTrace]
  unfold critical
  polynomial

theorem criticalStable (s : A) :
    jury (tau (s*s) (critical s)) (critical s) ↔ inside (radius s) := by
  rw [criticalTrace]
  unfold critical
  refine (realJury _ _).trans ?_
  exact ⟨And.left, fun h => ⟨h,h⟩⟩

theorem radiusTest (s b : A) :
    poly (tau (s*s) b) b (radius s) = s*(b + -critical s) := by
  unfold poly tau critical radius
  polynomial

theorem optimalRadius {s : A} (hs : Pos s) (b : A) :
    ¬ (Pos (poly (tau (s*s) b) b (radius s)) ∧ Pos (critical s + -b)) := by
  rintro ⟨p,q⟩
  rw [radiusTest] at p
  have v := plus p (times hs q)
  rw [← dist, aa, ← aa (-critical s), ac (-critical s), an, za, an, mz] at v
  exact empty v

theorem criticalPositive {s : A} (h : s*s ≠ 1) : Pos (critical s) := by
  apply squarePos
  intro e
  unfold radius at e
  have z := congrArg (fun x => x+s) e
  change 1 + -s + s = 0+s at z
  rw [cancel, za] at z
  exact h (by rw [← z, mo])

theorem noIsotropic {s : A} (h : s*s ≠ 1) (b : A) :
    ¬ ((∀ x y, next 1 b x y = 0) ∧ b = critical s) := by
  rintro ⟨p,rfl⟩
  exact neZero (criticalPositive h) (memoryNecessary p)

theorem mixedSpectrum {α l k s : A} (hk : α*k=1) (hl : α*l=s*s) (hne : l ≠ k) :
    s*s ≠ 1 := by
  intro e
  have ha : α ≠ 0 := by
    intro z
    rw [z, zm] at hk
    exact neZero unit hk.symm
  have d : l + -k ≠ 0 := by
    intro z
    have f := congrArg (fun x => x+k) z
    change l + -k + k = 0+k at f
    rw [cancel, za] at f
    exact hne f
  exact mulNe ha d (by rw [dist, mn, hk, hl, e, an])

theorem matchedCritical : critical (1:A) = 0 := by
  unfold critical radius
  rw [an, mz]

/-- Positions (B,d), previous positions (B+d,0), with d=1-u and B critical. -/
def response (u B b c : A) :=
  (next u b B (B+(1 + -u)), next 1 c (1 + -u) 0)

theorem responseFormula (u B b c : A) :
    response u B b c = ((1 + -u)*(B + -b),(1 + -u)*c) := by
  unfold response next tau
  apply Prod.ext <;> dsimp only <;> polynomial

theorem exactStop (u B : A) : response u B B 0 = (0,0) := by
  rw [responseFormula, an, mz]

theorem isotropicSum (u B b : A) :
    (response u B b b).1 + (response u B b b).2 = (1 + -u)*B := by
  rw [responseFormula]
  dsimp only
  rw [← dist, cancel]

theorem strictGap {s : A} (h : s*s ≠ 1) (b : A) :
    response (s*s) (critical s) b b ≠ response (s*s) (critical s) (critical s) 0 := by
  have d : 1 + -(s*s) ≠ 0 := by
    intro z
    have e := congrArg (fun x => x+s*s) z
    change 1 + -(s*s) + s*s = 0+s*s at e
    rw [cancel, za] at e
    exact h e.symm
  intro e
  have p := isotropicSum (s*s) (critical s) b
  rw [e, exactStop] at p
  exact mulNe d (neZero (criticalPositive h)) (p.symm.trans (az _))

theorem normBound (x y : A) :
    (x*x+y*y)+(x*x+y*y) = (x+y)*(x+y)+(x + -y)*(x + -y) := by polynomial

theorem strictNorm {s : A} (h : s*s ≠ 1) (b : A) :
    let v := response (s*s) (critical s) b b
    Pos (v.1*v.1 + v.2*v.2) := by
  intro v
  have ne : v ≠ (0,0) := by
    have p := strictGap h b
    rw [exactStop] at p
    exact p
  rcases sign v.2 with e | q | q
  · rw [e, mz, az]
    exact squarePos (fun z => ne (Prod.ext z e))
  · exact squarePlus _ (times q q)
  · rw [← squareNeg v.2]; exact squarePlus _ (times q q)

theorem matrixAssoc (m n r : Matrix A) :
    product (product m n) r = product m (product n r) := by
  unfold product
  dsimp only
  congr 1 <;> polynomial

theorem diagProduct (x y z w : A) : product (diag x y) (diag z w) = diag (x*z) (y*w) := by
  unfold product diag
  dsimp only
  rw [mz, zm, mz, zm, mz, az, az, za]

theorem leftId (m : Matrix A) : product (diag 1 1) m = m := by
  unfold product diag
  dsimp only
  rw [om, om, om, om, zm, zm, zm, zm, az, az, za, za]

theorem rightId (m : Matrix A) : product m (diag 1 1) = m := by
  unfold product diag
  dsimp only
  rw [mo, mo, mo, mo, mz, mz, mz, mz, az, za, az, za]

def orthogonal (q : Matrix A) :=
  product q (transpose q) = diag 1 1 ∧ product (transpose q) q = diag 1 1
def rotate (q m : Matrix A) := product (product (transpose q) m) q

theorem conjugateProduct {q : Matrix A} (hq : orthogonal q) (m n : Matrix A) :
    product (rotate q m) (rotate q n) = rotate q (product m n) := by
  unfold rotate
  rw [matrixAssoc, ← matrixAssoc q, ← matrixAssoc q, hq.1, leftId, matrixAssoc,
      matrixAssoc, matrixAssoc]

theorem restoreModes {q : Matrix A} (hq : orthogonal q) (d : Matrix A) :
    product (product q (rotate q d)) (transpose q) = d := by
  unfold rotate
  rw [← matrixAssoc q, ← matrixAssoc q, hq.1, leftId, matrixAssoc, hq.1, rightId]

theorem uniqueDrag {q : Matrix A} (hq : orthogonal q) (d m : Matrix A)
    (h : product (product q m) (transpose q) = d) : m = rotate q d := by
  unfold rotate
  rw [← h, ← matrixAssoc, ← matrixAssoc, hq.2, leftId, matrixAssoc, hq.2, rightId]

theorem diagonalCommutes (x y z w : A) :
    product (diag x y) (diag z w) = product (diag z w) (diag x y) := by
  rw [diagProduct, diagProduct, mc x, mc y]

theorem modalCommutes {q : Matrix A} (hq : orthogonal q) (x y z w : A) :
    product (rotate q (diag x y)) (rotate q (diag z w)) =
    product (rotate q (diag z w)) (rotate q (diag x y)) := by
  rw [conjugateProduct hq, conjugateProduct hq, diagonalCommutes]

theorem offAxis {k : Matrix A} {x y : A} (hk : k.b ≠ 0) (hd : x ≠ y) :
    product (diag x y) k ≠ product k (diag x y) := by
  intro h
  have e := congrArg Matrix.b h
  change x*k.b+0*k.d=k.a*0+k.b*y at e
  rw [zm, mz, az, za, mc k.b] at e
  have p : x + -y ≠ 0 := by
    intro z
    have f := congrArg (fun a => a+y) z
    change x + -y + y = 0+y at f
    rw [cancel, za] at f
    exact hd f
  exact mulNe p hk (by rw [rd, nm, e, an])

theorem coupledModes {q : Matrix A} (hq : orthogonal q) (l k x y : A)
    (hc : (rotate q (diag l k)).b ≠ 0) (hd : x ≠ y) (a b : A) :
    diag x y ≠ rotate q (diag a b) := by
  intro e
  apply offAxis hc hd
  rw [e, modalCommutes hq]

theorem equalRoots {s t : A} (hs : Pos s) (ht : Pos t) (h : s*s=t*t) : s=t := by
  have p : (s + -t)*(s+t)=0 := by
    have e : (s + -t)*(s+t)=s*s + -(t*t) := by polynomial
    rw [e, h, an]
  have z : s + -t=0 := by
    rcases sign (s + -t) with e | q | q
    · exact e
    · exact False.elim (mulNe (neZero q) (neZero (plus hs ht)) p)
    · have v := times q (plus hs ht)
      rw [nm, p, nz] at v
      exact False.elim (empty v)
  exact (cancel s t).symm.trans ((congrArg (fun a => a+t) z).trans (za t))

theorem flatSpectrum {α k s t : A} (hs : Pos s) (ht : Pos t)
    (a : α*k=s*s) (b : α*k=t*t) :
    diag (critical s) (critical t) = diag (critical s) (critical s) := by
  rw [equalRoots hs ht (a.symm.trans b)]

end Mechanics
