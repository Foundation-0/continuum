import CausalCurrents.Regime1CommutingAttractor

namespace Currents

/-- Rates a,b,c clockwise and d,e,f on the respective reverse edges. -/
def tree (b c d e : Nat) := b*c+d*e+d*c
def partition (a b c d e f : Nat) :=
  tree b c d e + tree c a e f + tree a b f d

theorem partition_pos {a b c : Nat} (d e f : Nat)
    (hb : 0 < b) (hc : 0 < c) : 0 < partition a b c d e f :=
  Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
    (Nat.add_pos_left (Nat.mul_pos hb hc) _) _) _) _

/-- Signed rational (plus - minus)/den, without truncating reverse flow. -/
structure Flux where
  plus : Nat
  minus : Nat
  den : Nat

def Flux.same (x y : Flux) := x.den = y.den ∧ x.plus+y.minus = y.plus+x.minus
def Flux.vanishes (x : Flux) := x.plus = x.minus
def Flux.production (x : Flux) :=
  let h := x.plus-x.minus + (x.minus-x.plus)
  h*h

def edge (a b c d e f z : Nat) : Flux := ⟨tree b c d e*a,tree c a e f*d,z⟩
def loop (a b c d e f z : Nat) : Flux := ⟨a*b*c,d*e*f,z⟩

theorem cycle (a b c : Nat) : b*c*a = a*b*c := by
  rw [Nat.mul_comm (b*c), assoc]

theorem edge_balance (a b c d e f z : Nat) :
    (edge a b c d e f z).same (loop a b c d e f z) := by
  refine ⟨rfl,?_⟩
  change tree b c d e*a+d*e*f = a*b*c+tree c a e f*d
  unfold tree
  rw [dist,dist,dist,dist,cycle a b c,cycle d c a,cycle d e f,
    Nat.add_assoc (a*b*c + _), Nat.add_assoc,
    cycle d e a, Nat.add_comm (d*e*a)]

theorem cancel_sum {a b c : Nat} (e : a+c=b+c) : a=b := by
  cases Nat.lt_trichotomy a b with
  | inl l => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_right l _) e)
  | inr r =>
    cases r with
    | inl t => exact t
    | inr l => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_right l _) e.symm)

theorem flux_trans {x y z : Flux} (h : x.same z) (k : y.same z) : x.same y := by
  refine ⟨h.1.trans k.1.symm,?_⟩
  have e : x.plus+y.minus+z.minus = y.plus+x.minus+z.minus := by
    rw [Nat.add_assoc, Nat.add_comm y.minus, ← Nat.add_assoc, h.2,
      Nat.add_assoc, Nat.add_assoc y.plus, Nat.add_comm x.minus z.minus,
      ← Nat.add_assoc y.plus, k.2, Nat.add_assoc z.plus y.minus,
      Nat.add_comm y.minus]
  exact cancel_sum e

theorem ring_conservation (a b c d e f : Nat)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    let z := partition a b c d e f
    let x := edge a b c d e f z
    let y := edge b c a e f d z
    let w := edge c a b f d e z
    let j := loop a b c d e f z
    0 < z ∧ 0 < j.plus ∧ 0 < j.minus ∧
    x.same j ∧ y.same j ∧ w.same j ∧ x.same y ∧ y.same w ∧ w.same x := by
  intro z x y w j
  have hx : x.same j := edge_balance ..
  have hy : y.same j := by
    have h := edge_balance b c a e f d z
    unfold loop at h
    rw [cycle a b c, cycle d e f] at h
    exact h
  have hw : w.same j := by
    have h := edge_balance c a b f d e z
    unfold loop at h
    rw [← cycle c a b, ← cycle f d e] at h
    exact h
  exact ⟨partition_pos d e f hb hc, Nat.mul_pos (Nat.mul_pos ha hb) hc,
    Nat.mul_pos (Nat.mul_pos hd he) hf, hx,hy,hw,
    flux_trans hx hy, flux_trans hy hw, flux_trans hw hx⟩

theorem kolmogorov (a b c d e f z : Nat) :
    (loop a b c d e f z).vanishes ↔ a*b*c = d*e*f := Iff.rfl

theorem balance_transfer {x y : Flux} (h : x.same y) : x.vanishes ↔ y.vanishes := by
  have e := h.2
  unfold Flux.vanishes
  constructor
  · intro a
    rw [a, Nat.add_comm x.minus] at e
    exact (cancel_sum e).symm
  · intro a
    rw [a, Nat.add_comm y.minus x.minus] at e
    exact cancel_sum e

theorem detailed_balance (a b c d e f : Nat) :
    let z := partition a b c d e f
    (edge a b c d e f z).vanishes ↔ Frac.eq ⟨a*b*c,d*e*f⟩ ⟨1,1⟩ := by
  intro z
  unfold Frac.eq
  dsimp only
  rw [Nat.mul_one,Nat.one_mul]
  exact balance_transfer (edge_balance ..)

theorem production_positive (x : Flux) :
    0 < x.production ↔ x.plus ≠ x.minus := by
  unfold Flux.production
  constructor
  · intro hp e
    rw [e, Nat.sub_self] at hp
    exact Nat.lt_irrefl 0 hp
  · intro e
    have h : 0 < x.plus-x.minus + (x.minus-x.plus) := by
      cases Nat.lt_trichotomy x.plus x.minus with
      | inl l => exact Nat.add_pos_right _ (Nat.pos_of_ne_zero
          (fun z => Nat.not_le_of_lt l (Nat.le_of_sub_eq_zero z)))
      | inr r =>
        cases r with
        | inl t => exact False.elim (e t)
        | inr l => exact Nat.add_pos_left (Nat.pos_of_ne_zero
            (fun z => Nat.not_le_of_lt l (Nat.le_of_sub_eq_zero z))) _
    exact Nat.mul_pos h h

theorem production_zero (x : Flux) : x.production = 0 ↔ x.vanishes := by
  constructor
  · intro h
    cases Nat.lt_trichotomy x.plus x.minus with
    | inl l => exact False.elim (Nat.ne_of_lt ((production_positive x).mpr (Nat.ne_of_lt l)) h.symm)
    | inr r =>
      cases r with
      | inl e => exact e
      | inr l => exact False.elim (Nat.ne_of_lt ((production_positive x).mpr
          (fun e => Nat.ne_of_lt l e.symm)) h.symm)
  · intro h
    unfold Flux.vanishes at h
    unfold Flux.production
    rw [h, Nat.sub_self]

theorem production_nonnegative (x : Flux) : 0 ≤ x.production := Nat.zero_le _

/-- Conductances g between terminals, x and y to the interior.
    All entries below are multiplied by the pivot x+y. -/
def reducedDiag (g x y : Nat) := (g+x)*(x+y)-x*x
def reducedLink (g x y : Nat) := g*(x+y)+x*y

theorem eliminate (g x y : Nat) : reducedDiag g x y = reducedLink g x y := by
  unfold reducedDiag reducedLink
  rw [dist, Nat.mul_add x, Nat.add_comm (x*x), ← Nat.add_assoc,
    Nat.add_comm _ (x*x), remove_left]

theorem link_symm (g x y : Nat) : reducedLink g y x = reducedLink g x y := by
  unfold reducedLink
  rw [Nat.add_comm y x, Nat.mul_comm y x]

def schur (g x y : Nat) : Mat2 :=
  ⟨Int.ofNat (reducedDiag g x y), -Int.ofNat (reducedLink g x y),
   -Int.ofNat (reducedLink g y x), Int.ofNat (reducedDiag g y x)⟩

theorem schur_law (g x y : Nat) (hp : 0 < x+y) :
    let l := schur g x y
    0 < x+y ∧ transpose l = l ∧ l.a+l.b=0 ∧ l.d+l.c=0 ∧ l.a+l.c=0 ∧ l.d+l.b=0 := by
  unfold schur
  rw [eliminate, eliminate, link_symm g x y]
  exact ⟨hp,rfl,self_sub _,self_sub _,self_sub _,self_sub _⟩

/-- Potentials p-n and q-m. The voltage difference is (p+m)-(q+n). -/
def boundary (k p n q m z : Nat) : Flux := ⟨k*(p+m),k*(q+n),z⟩

theorem charge (g x y p n q m : Nat) :
    let i := boundary (reducedLink g x y) p n q m (x+y)
    let j := boundary (reducedLink g y x) q m p n (x+y)
    i.plus+j.plus = i.minus+j.minus := by
  rw [link_symm]
  exact Nat.add_comm ..

/-- Dot product in the gauge with coordinates u=p+m, v=q+n. -/
def work (k u v : Nat) := k*(u*u+v*v) - k*(u*v+v*u)

theorem work_dot (k u v : Nat) :
    work k u v = (u*(k*u)+v*(k*v)) - (u*(k*v)+v*(k*u)) := by
  unfold work
  rw [Nat.mul_add, Nat.mul_add k (u*v), ← assoc, ← assoc k v,
    ← assoc k u v, ← assoc k v u, Nat.mul_comm k u, Nat.mul_comm k v,
    assoc, assoc v k, assoc u k v, assoc v k u, Nat.mul_comm k u, Nat.mul_comm k v]

theorem work_high (k v h : Nat) : work k (v+h) v = k*(h*h) := by
  unfold work
  have e : (v+h)*(v+h)+v*v = (v+h)*v+v*(v+h)+h*h := by
    rw [Nat.mul_add (v+h), dist v h h, Nat.mul_add v, Nat.add_assoc,
      Nat.add_comm (v*h+h*h), Nat.add_assoc ((v+h)*v) (v*v+v*h), Nat.add_assoc (v*v)]
  rw [e, Nat.mul_add k, remove_left]

theorem dirichlet (g x y p n q m : Nat) :
    let k := reducedLink g x y
    let u := p+m
    let v := q+n
    let d := u-v+(v-u)
    work k u v = k*(d*d) ∧ 0 ≤ work k u v := by
  intro k u v d
  refine ⟨?_,Nat.zero_le _⟩
  unfold d
  cases Nat.lt_trichotomy u v with
  | inl l =>
    obtain ⟨h,e⟩ := Nat.le.dest (Nat.le_of_lt l)
    rw [← e, remove_left, remove_right, Nat.zero_add]
    unfold work
    rw [Nat.add_comm (u*u), Nat.add_comm (u*(u+h))]
    exact work_high ..
  | inr r =>
    have le : v ≤ u := r.elim (fun e => e ▸ Nat.le_refl u) Nat.le_of_lt
    obtain ⟨h,e⟩ := Nat.le.dest le
    rw [← e, remove_left, remove_right, Nat.add_zero]
    exact work_high ..

theorem driven_order (q : Mat2) (u v : Int) (mix : mixes q) (ne : u ≠ v) :
    mul q (diag u v) ≠ mul (diag u v) q := by
  rw [left_diag, right_diag]
  intro e
  cases mix with
  | inl p => exact ne (cancel_int p (congrArg Mat2.b e.symm))
  | inr p => exact ne (cancel_int p (congrArg Mat2.c e))

def ringData (a b c d e f : Nat) :=
  let z := partition a b c d e f
  (Frac.mk (a*b*c) (d*e*f), Frac.mk (tree b c d e) z,
   Frac.mk (tree c a e f) z, Frac.mk (tree a b f d) z, loop a b c d e f z)

theorem ring_examples :
    (let (r,x,y,z,j) := ringData 3 2 2 1 1 1
     r.eq ⟨12,1⟩ ∧ x.eq ⟨7,26⟩ ∧ y.eq ⟨5,13⟩ ∧ z.eq ⟨9,26⟩ ∧
     j.same ⟨11,0,26⟩ ∧ j.minus < j.plus) ∧
    (let (r,x,y,z,j) := ringData 2 3 1 3 1 2
     r.eq ⟨1,1⟩ ∧ x.eq ⟨3,11⟩ ∧ y.eq ⟨2,11⟩ ∧ z.eq ⟨6,11⟩ ∧ j.vanishes) :=
  ⟨⟨rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,by decide⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

def interior : Mat2 := ⟨5,-2,-2,6⟩
def coupling : Mat2 := ⟨-2,-1,-1,-3⟩
def rot : RatMat := ⟨rotation,5⟩
def drive : RatMat := ⟨diag 4 1,2⟩
def forward (d x : RatMat) := rot.push ((d.push x).wishart 3 20)
def reverseOrder (d x : RatMat) := d.push ((rot.push x).wishart 3 20)

def steadyF : RatMat := ⟨⟨28781,7344,7344,35360⟩,42320⟩
def steadyR : RatMat := ⟨⟨115124,7344,7344,8840⟩,42320⟩
def steadyI : RatMat := ⟨scalar 17,20⟩
def identityDrive : RatMat := ⟨scalar 1,1⟩

theorem driven_steady :
    0 < (forward drive steadyF).den ∧ 0 < (reverseOrder drive steadyR).den ∧
    (forward drive steadyF).same steadyF ∧ (reverseOrder drive steadyR).same steadyR ∧
    frobSq (sub steadyF.num steadyR.num) = 8158424049 ∧
    steadyF.den * steadyF.den = 1790982400 := by
  exact ⟨by decide,by decide,rfl,rfl,rfl,rfl⟩

theorem identity_steady :
    0 < (forward identityDrive steadyI).den ∧ 0 < (reverseOrder identityDrive steadyI).den ∧
    (forward identityDrive steadyI).same steadyI ∧
    (reverseOrder identityDrive steadyI).same steadyI :=
  ⟨by decide,by decide,rfl,rfl⟩

theorem four_node :
    det interior = 26 ∧
    sub (mul (scalar (det interior)) (diag 3 4))
      (mul (mul coupling (adj interior)) (transpose coupling)) = ⟨41,-41,-41,41⟩ :=
  ⟨rfl,rfl⟩

/-- Leapfrog at x=p=1 with step 1/2, in units of 1/32. -/
def halfKick (p x : Int) := p - x/4
def proposal :=
  let p := halfKick 32 32
  halfKick p (32+p/2)
def rejection (p : Int) := p*p-32*32

theorem rejection_example :
    proposal = 13 ∧ 2*32*32 = (2048 : Int) ∧ rejection proposal = -855 ∧
    rejection (-32) = 0 := ⟨rfl,rfl,rfl,rfl⟩

end Currents
