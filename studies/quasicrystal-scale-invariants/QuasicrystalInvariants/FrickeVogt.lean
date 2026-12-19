import QuasicrystalInvariants.Arithmetic

namespace Quasicrystal

abbrev Triple := Int × Int × Int

def traceMap (t : Triple) : Triple := (t.2.1, t.2.2, t.2.1*t.2.2-t.1)
def traceMapInv (t : Triple) : Triple := (t.1*t.2.1-t.2.2, t.1, t.2.1)
def traceMapIter : Nat → Triple → Triple
  | 0, t => t
  | n+1, t => traceMap (traceMapIter n t)

def frickeVogt (t : Triple) :=
  t.1^2 + t.2.1^2 + t.2.2^2 - t.1*t.2.1*t.2.2 - 4

theorem traceMap_left_inv (t : Triple) : traceMapInv (traceMap t) = t := by
  change (t.2.1*t.2.2-(t.2.1*t.2.2-t.1), t.2.1, t.2.2) = t
  rw [isub_cancel]

theorem traceMap_right_inv (t : Triple) : traceMap (traceMapInv t) = t := by
  change (t.1, t.2.1, t.1*t.2.1-(t.1*t.2.1-t.2.2)) = t
  rw [isub_cancel]

-- H is the numerator of I(x/d,y/d,z/d) over d³.
def H (d x y z : Int) :=
  d*(x*x+y*y+z*z) - x*y*z - 4*(d*d*d)

theorem cleared_trace_step (d x y z w : Int) (h : w*d = y*z-x*d) :
    H d y z w = H d x y z := by
  have pair (u v : Int) (e : u*d = y*z-v*d) :
      d*(u*u) - y*z*u = -(v*d*u) := by
    rw [← imul_assoc, imul_comm d u, ← isub_mul, e, isub_eq, isub_eq,
      iadd_comm (y*z), iadd_assoc, iadd_neg_right, iadd_zero, ineg_mul]
  have h' : x*d = y*z-w*d := by rw [h, isub_cancel]
  unfold H
  rw [iadd_assoc (x*x), iadd_comm (x*x), imul_add d _ (w*w), imul_add d _ (x*x),
    imul_assoc x y z, imul_comm x (y*z), isub_eq _ (y*z*w), isub_eq _ (y*z*x),
    iadd_assoc, iadd_assoc (d*(y*y+z*z)) (d*(x*x)), ← isub_eq, ← isub_eq,
    pair w x h, pair x w h', imul_assoc x d w, imul_comm d w, ← imul_assoc,
    imul_comm x w, imul_assoc w x d, imul_comm x d, ← imul_assoc]

theorem H_one (x y z : Int) : H 1 x y z = frickeVogt (x,y,z) := by
  change 1*(x*x+y*y+z*z)-x*y*z-4*1 = x^2+y^2+z^2-x*y*z-4
  rw [ione_mul, imul_one, isquare, isquare, isquare]

theorem fricke_vogt_invariant (x y z : Int) :
    frickeVogt (traceMap (x,y,z)) = frickeVogt (x,y,z) := by
  rw [← H_one x y z]
  exact (H_one y z (y*z-x)).symm.trans
    (cleared_trace_step 1 x y z _ (by rw [imul_one, imul_one]))

theorem fricke_vogt_iter_invariant (n : Nat) (x y z : Int) :
    frickeVogt (traceMapIter n (x,y,z)) = frickeVogt (x,y,z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t := traceMapIter n (x,y,z)
    exact (fricke_vogt_invariant t.1 t.2.1 t.2.2).trans ih

theorem fricke_vogt_inverse_invariant (t : Triple) :
    frickeVogt (traceMapInv t) = frickeVogt t := by
  let u := traceMapInv t
  have h : frickeVogt (traceMap (traceMapInv t)) = frickeVogt u :=
    fricke_vogt_invariant u.1 u.2.1 u.2.2
  rw [traceMap_right_inv] at h
  exact h.symm

def initial (E V : Int) := traceMap (2,E,E-V)

theorem initial_level (E V : Int) : frickeVogt (initial E V) = V^2 := by
  rw [initial, fricke_vogt_invariant]
  generalize he : E-V = y
  have hv : V = E-y := by rw [← he, isub_cancel]
  change 4+E^2+y^2-2*E*y-4 = V^2
  rw [hv, isquare, isquare, isquare, isub_mul, imul_sub, imul_sub, imul_comm y E,
    itwo_mul, iadd_mul]
  rw [isub_eq, isub_eq, iadd_assoc 4, iadd_assoc 4, iadd_comm 4,
    iadd_assoc _ 4, iadd_neg_right, iadd_zero, ineg_add,
    isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg, iadd_four_swap, iadd_comm (y*y)]

theorem square_positive (v : Int) (h : v ≠ 0) : 0 < v^2 := by
  rw [isquare]
  have pos (n : Nat) : (0:Int) < Int.ofNat ((n+1)*(n+1)) := by
    rw [Nat.mul_succ, Nat.add_succ]
    apply (izdiff_le_iff_nonneg _ _).2
    refine ⟨(n+1)*n+n, ?_⟩
    rw [show (0:Int)+1 = 1 from rfl, iadd_comm]
    rfl
  cases v with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ n => exact pos n
  | negSucc n => exact pos n

theorem nonzero_potential_separates_surface (E V : Int) (hv : V ≠ 0) :
    frickeVogt (initial E V) = V^2 ∧ 0 < frickeVogt (initial E V) :=
  ⟨initial_level E V, (initial_level E V).symm ▸ square_positive V hv⟩

theorem cayley_cubic_zero_iff (E V : Int) : frickeVogt (initial E V) = 0 ↔ V = 0 := by
  rw [initial_level]
  constructor
  · intro h
    by_cases hv : V = 0
    · exact hv
    · have p := square_positive V hv
      rw [h] at p
      exact False.elim ((by decide : ¬ (0:Int) < 0) p)
  · intro h; rw [h]; rfl

-- Two successive strict increases after the threshold suffice.
def escapeCone (t : Triple) : Prop :=
  2 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < (traceMap t).2.2

theorem kohmoto_escape_step (t : Triple) (h : escapeCone t) : escapeCone (traceMap t) := by
  let y := t.2.1
  let z := t.2.2
  let w := (traceMap t).2.2
  obtain ⟨hy,hyz,hzw⟩ := h
  have step (a : Int) : a ≤ a+1 := (izdiff_le_iff_nonneg _ _).2 ⟨1,rfl⟩
  have hz : 2 ≤ z := ile_trans_af hy (ile_trans_af (step y) hyz)
  have hw : 0 ≤ w := ile_trans_af (by decide : (0:Int) ≤ 2)
    (ile_trans_af hz (ile_trans_af (step z) hzw))
  have hmul : 2*w ≤ z*w := by
    obtain ⟨k,hk⟩ := (izdiff_le_iff_nonneg _ _).1 hz
    rw [hk, iadd_mul]
    have p := imul_nonneg_af (x := Int.ofNat k) (by
      apply (izdiff_le_iff_nonneg _ _).2
      exact ⟨k,(izero_add _).symm⟩) hw
    have l := iadd_le_iadd_af (ile_refl_af (2*w)) p
    rw [iadd_zero] at l
    exact l
  refine ⟨hz,hzw,?_⟩
  have l : y+1 ≤ w := ile_trans_af hyz (ile_trans_af (step z) hzw)
  have b := iadd_le_iadd_af (ile_refl_af w) l
  rw [← itwo_mul] at b
  have g := iadd_le_iadd_af (ile_trans_af b hmul) (ile_refl_af (-y))
  rw [iadd_comm y 1, ← iadd_assoc, iadd_assoc (w+1), iadd_neg_right, iadd_zero] at g
  exact g

theorem kohmoto_escape_monotone (t : Triple) (h : escapeCone t) (n : Nat) :
    escapeCone (traceMapIter n t) ∧
    (traceMapIter n t).2.2 < (traceMapIter (n+1) t).2.2 := by
  have hn : escapeCone (traceMapIter n t) := by
    induction n with
    | zero => exact h
    | succ n ih => exact kohmoto_escape_step _ ih
  exact ⟨hn,hn.2.2⟩

theorem escape_order_needed :
    ((100:Int) ≥ 2 ∧ (3:Int) > 2 ∧ (100:Int)*3-296 > 3 ∧
      (traceMapIter 2 (296,100,3)).2.2 = -88) ∧
    ((10:Int) ≥ 2 ∧ (2:Int) ≥ 2 ∧ (3:Int) > 2 ∧ (traceMap (10,2,3)).2.2 = -4) := by
  decide

theorem escape_example : escapeCone (initial 5 0) := by
  unfold escapeCone
  decide

-- Start at (2,E,E-V) with E=e/q and V=v/q. Squaring the common
-- denominator at each step avoids division or rounding.
def rationalStep (d x y z : Int) : Int × Int × Int × Int :=
  (d*d, d*y, d*z, y*z-d*x)

def onLevel (q v : Int) : Nat → Int → Int → Int → Int → Bool
  | 0, _, _, _, _ => true
  | n+1, d, x, y, z =>
    let (r,a,b,c) := rationalStep d x y z
    decide (H r a b c * (q*q) = v*v*(r*r*r)) && onLevel q v n r a b c

def trajectory (e v q : Int) := onLevel q v 12 q (2*q) e (e-v)

set_option maxRecDepth 4096 in
theorem rational_trajectories :
    (trajectory 2 0 1 && trajectory 2 1 2 && trajectory 0 1 1 &&
     trajectory 3 3 2 && trajectory 1 2 1) = true := by decide +kernel

-- The last two tests change the second transfer trace to 1/3 and
-- reverse indices 2 through 6, respectively. The latter starts 1,0,1,0.
theorem perturbations_detected :
    (List.range 11).all (fun n =>
      let (x,y,z) := traceMapIter n (initial 1 1)
      decide (frickeVogt (x,y,z+1) ≠ 1)) = true ∧
    H 3 3 1 (-5) ≠ 27 ∧ frickeVogt (0,1,0) ≠ 1 := by decide +kernel

end Quasicrystal
