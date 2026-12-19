import LatentCodecDuality.Core
import LatentCodecDuality.Arithmetic

namespace LatentCodecDuality
abbrev Plane := Int × Int
abbrev State := Plane × Plane

def blocks {A : Type} (f : A → A) (v : A × A) := (f v.1, f v.2)
def scale (c : Int) := blocks (fun x : Int => c*x)
def dilate (c : Int) := blocks (scale c)
def rot (v : Plane) : Plane := (3*v.1 - 4*v.2, 4*v.1 + 3*v.2)
def back (v : Plane) : Plane := (3*v.1 + 4*v.2, 3*v.2 - 4*v.1)
def Q := blocks rot
def QT := blocks back
def sq (v : Plane) := v.1*v.1 + v.2*v.2
def energy (v : State) := sq v.1 + sq v.2
def visible (v : State) : Plane := (v.1.1,v.2.1)
def embed (v : Plane) : State := ((v.1,0),(v.2,0))
def P := embed ∘ visible
def token := P ∘ Q
def seed := embed (1,1)

theorem blocks_faithful {A : Type} {f : A → A} (h : Faithful f) : Faithful (blocks f) :=
  fun _ _ eq => Prod.ext (h _ _ (congrArg Prod.fst eq)) (h _ _ (congrArg Prod.snd eq))

theorem positive_scale (k : Nat) (h : 0 < k) : Faithful (fun a : Int => Int.ofNat k * a) := by
  intro x y eq
  obtain ⟨a,b,rfl⟩ := int_as_zdiff x
  obtain ⟨c,d,rfl⟩ := int_as_zdiff y
  change Int.ofNat k * ZDiff a b = Int.ofNat k * ZDiff c d at eq
  rw [← zdiff_pos k, zdiff_mul, zdiff_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul,
      Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero] at eq
  have e := zdiff_cross_of_eq eq
  rw [← Nat.mul_add, ← Nat.mul_add] at e
  exact zdiff_eq_of_cross (nat_mul_cancel_pos_af h e)

theorem rot_energy (v : Plane) : sq (rot v) = 25 * sq v :=
  i_brahmagupta 3 4 v.1 v.2

theorem Q_energy (v : State) : energy (Q v) = 25 * energy v := by
  change sq (rot v.1) + sq (rot v.2) = 25 * (sq v.1 + sq v.2)
  rw [rot_energy, rot_energy, imul_add]

theorem back_rot (v : Plane) : back (rot v) = scale 25 v := by
  obtain ⟨x,y⟩ := v
  apply Prod.ext
  · change 3*(3*x - 4*y) + 4*(4*x + 3*y) = 25*x
    rw [isub_eq, imul_add, imul_add 4, imul_neg, iadd_four_swap, ← imul_assoc,
      ← imul_assoc 4 4, ← imul_assoc 3 4, ← imul_assoc 4 3, imul_comm 4 3, iadd_neg_left, iadd_zero, ← iadd_mul]
    rfl
  · change 3*(4*x + 3*y) - 4*(3*x - 4*y) = 25*y
    rw [isub_eq, isub_eq, imul_add, ← ineg_mul, imul_add (-4), iadd_four_swap,
      ← imul_assoc, ← imul_assoc (-4) 3, ← iadd_mul, imul_neg, ← imul_assoc (-4) 4,
      ← ineg_mul, ← imul_assoc 3 3, ← iadd_mul]
    change 0*x + 25*y = 25*y
    rw [izero_mul, izero_add]

theorem QT_Q (v : State) : QT (Q v) = dilate 25 v :=
  Prod.ext (back_rot v.1) (back_rot v.2)

theorem Q_full : Faithful Q := by
  intro x y h
  have e := (QT_Q x).symm.trans ((congrArg QT h).trans (QT_Q y))
  exact blocks_faithful (blocks_faithful (positive_scale 25 (by decide))) x y e

theorem Q_power_full (n : Nat) : Faithful (run Q n) := faithful_run n Q_full

theorem rot_scale (c : Int) (v : Plane) : rot (scale c v) = scale c (rot v) := by
  have swap (a x : Int) : a*(c*x) = c*(a*x) := by
    rw [← imul_assoc, imul_comm a c, imul_assoc]
  apply Prod.ext
  · change 3*(c*v.1) - 4*(c*v.2) = c*(3*v.1 - 4*v.2)
    rw [swap, swap 4, isub_eq, isub_eq, imul_add, imul_neg]
  · change 4*(c*v.1) + 3*(c*v.2) = c*(4*v.1 + 3*v.2)
    rw [swap, swap 3, imul_add]

theorem Q_scale (c : Int) : Inter (dilate c) Q Q :=
  fun v => Prod.ext (rot_scale c v.1).symm (rot_scale c v.2).symm

theorem rot_add (x y : Plane) : rot (x.1+y.1,x.2+y.2) =
    ((rot x).1+(rot y).1,(rot x).2+(rot y).2) := by
  unfold rot
  dsimp only
  rw [isub_eq, ← ineg_mul, isub_eq, ← ineg_mul 4 x.2, isub_eq, ← ineg_mul 4 y.2,
      imul_add, imul_add (-4), imul_add 4, imul_add 3 x.2, iadd_four_swap, iadd_four_swap (4*x.1)]

def plus (x y : Plane) : Plane := (x.1+y.1,x.2+y.2)
def sum4 (x y : State) := (plus x.1 y.1,plus x.2 y.2)

theorem Q_linear_sum (n : Nat) (x y : State) :
    run Q n (sum4 x y) = sum4 (run Q n x) (run Q n y) :=
  run_additive Q n x sum4 (fun a b => Prod.ext (rot_add a.1 b.1) (rot_add a.2 b.2)) y

theorem Q_linear_scale (n : Nat) (c : Int) (x : State) :
    run Q n (dilate c x) = dilate c (run Q n x) := (inter_run n x (Q_scale c)).symm

theorem QT_recover (n : Nat) (v : State) :
    run QT n (run Q n v) = run (dilate 25) n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [run_first QT]
    change run QT n (QT (Q (run Q n v))) = _
    rw [QT_Q, ← Q_linear_scale, ih, ← run_first]

theorem Q_conserves (n : Nat) (v : State) :
    energy (run Q n v) = run (fun x : Int => 25*x) n (energy v) :=
  inter_run n v Q_energy

theorem codec_inverse : LeftInv visible embed := fun _ => rfl

theorem P_idempotent (v : State) : P (P v) = P v := projector_codec codec_inverse v

theorem P_loss : Loss P :=
  ⟨((0,1),(0,0)),((0,0),(0,0)),by decide,rfl⟩

theorem hidden_kernel (a b : Int) : P ((0,a),(0,b)) = embed (0,0) := rfl

theorem token_loss : Loss token :=
  ⟨((4,3),(0,0)),((0,0),(0,0)),by decide,by decide⟩

theorem token_unrecoverable (n : Nat) (r : State → State) :
    ¬ ∀ v, r (run token (n+1) v) = run Q (n+1) v :=
  token_wall n P token_loss Q_full r

theorem token_image (n : Nat) (v : State) :
    P (run token (n+1) v) = run token (n+1) v := P_idempotent _

theorem visible_decay : Inter embed (scale 3) token := by
  intro a
  have h (x : Int) : 3*x - 4*0 = 3*x := by rw [isub_eq, imul_zero]; exact iadd_zero _
  exact Prod.ext (Prod.ext (h a.1).symm rfl) (Prod.ext (h a.2).symm rfl)

theorem token_closed (n : Nat) (v : Plane) :
    run token n (embed v) = embed (run (scale 3) n v) := (inter_run n v visible_decay).symm

theorem embed_energy (v : Plane) : energy (embed v) = sq v := by
  change (v.1*v.1 + 0) + (v.2*v.2 + 0) = _
  rw [iadd_zero, iadd_zero]; rfl

theorem scale_energy (c : Int) (v : Plane) : sq (scale c v) = (c*c)*sq v := by
  change c*v.1*(c*v.1) + c*v.2*(c*v.2) = (c*c)*(v.1*v.1 + v.2*v.2)
  rw [imul_four_swap, imul_four_swap c v.2, ← imul_add]

theorem token_energy (n : Nat) (v : Plane) :
    energy (run token n (embed v)) = run (fun x : Int => 9*x) n (sq v) := by
  rw [token_closed, embed_energy]
  exact inter_run n v (scale_energy 3)

theorem noncommuting : P (Q seed) ≠ Q (P seed) := by decide

theorem energy_gap : (25:Nat)^12 > 200000*9^12 ∧ 100000*9^12 < 25^12 := by decide

theorem block_det : (3:Int)*3 - (-4)*4 = 5*5 := by decide

/-- Rotate the hidden pair only, with common denominator five. -/
def aligned (v : State) : State :=
  let w := rot (v.1.2,v.2.2)
  ((5*v.1.1,w.1),(5*v.2.1,w.2))

theorem aligned_embed : Inter embed (scale 5) aligned := fun _ => rfl

theorem aligned_commutes : Inter P aligned aligned := fun _ => rfl

theorem aligned_null (n : Nat) (v : Plane) :
    run (P ∘ aligned) n (embed v) = run aligned n (embed v) :=
  (inter_run n v (codec_step codec_inverse aligned_embed)).symm.trans
    (inter_run n v aligned_embed)

theorem aligned_decode (n : Nat) (v : Plane) :
    boundary embed visible aligned n v = run (scale 5) n v :=
  boundary_exact n v codec_inverse aligned_embed

/-- Every visible pair is attained, since 3(-x) - 4(-x) = x. -/
def liftPair (v : Plane) : State := ((-v.1,-v.1),(-v.2,-v.2))

theorem token_onto_visible (v : Plane) : token (liftPair v) = embed v := by
  have h (x : Int) : 3*(-x) - 4*(-x) = x := by
    rw [isub_eq, ← ineg_mul, ← iadd_mul]
    change (-1)*(-x) = x
    rw [ineg_mul, ione_mul, ineg_neg]
  exact Prod.ext (Prod.ext (h v.1) rfl) (Prod.ext (h v.2) rfl)

theorem rank_two_image (v : State) : (∃ w, token w = v) ↔ ∃ a, embed a = v := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨visible (Q w),rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨liftPair a,token_onto_visible a⟩

theorem boundary_loss : Loss (visible ∘ Q) :=
  ⟨((4,3),(0,0)),((0,0),(0,0)),by decide,by decide⟩

theorem singular_null (n : Nat) (v : State) :
    run (P ∘ P) (n+1) v = run P (n+1) v := by
  induction n with
  | zero => exact P_idempotent v
  | succ n ih => exact (congrArg (P ∘ P) ih).trans (P_idempotent _)

theorem delayed_readout : visible (run Q 2 seed) ≠ visible (run token 2 seed) := by decide

theorem seed_energy : energy seed = 2 := by decide

theorem iterate_factor (k n a : Nat) :
    run (fun x : Int => Int.ofNat k*x) n (Int.ofNat a) = Int.ofNat (k^n*a) := by
  induction n with
  | zero => exact congrArg Int.ofNat (Nat.one_mul a).symm
  | succ n ih =>
    change Int.ofNat k * run _ n _ = _
    rw [ih, Nat.pow_succ, Nat.mul_comm _ k, nat_mul_assoc_af]
    rfl

theorem seed_conservation (n : Nat) : energy (run Q n seed) = Int.ofNat (25^n*2) :=
  (Q_conserves n seed).trans (iterate_factor 25 n 2)

theorem seed_decay (n : Nat) : energy (run token n seed) = Int.ofNat (9^n*2) :=
  (token_energy n (1,1)).trans (iterate_factor 9 n 2)

theorem energy_twelfth :
    energy (run Q 12 seed) = 119209289550781250 ∧
    energy (run token 12 seed) = 564859072962 :=
  ⟨seed_conservation 12, seed_decay 12⟩

theorem token_two_parameters (n : Nat) :
    Faithful (fun a => run token (n+1) (liftPair a)) := by
  intro a b h
  change run token (n+1) (liftPair a) = run token (n+1) (liftPair b) at h
  rw [run_first, run_first token n (liftPair b), token_onto_visible, token_onto_visible,
      token_closed, token_closed] at h
  exact faithful_run n (blocks_faithful (positive_scale 3 (by decide))) a b
    (left_faithful codec_inverse _ _ h)

end LatentCodecDuality
