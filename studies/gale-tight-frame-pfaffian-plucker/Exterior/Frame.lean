import Exterior.Polynomial
namespace Exterior
open Expr

def vars : List Int → Vec
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, i+1 => vars xs i
def tr (d : Nat) (F : Mat) := finSum d fun i => F i i
def tr2 (d : Nat) (F : Mat) := tr d (matMul d F F)
def inner (d : Nat) (A B : Mat) := finSum d fun i => dot d (A i) (B i)
def diag (t : Int) : Mat := fun i j => if Nat.beq j i then t else 0
def residual (d : Nat) (F : Mat) : Mat :=
  fun i j => Int.ofNat d * F i j - diag (tr d F) i j
def Tight (d : Nat) (F : Mat) :=
  ∀ i, i < d → ∀ j, j < d → Int.ofNat d * F i j = diag (tr d F) i j

theorem diag_dot (d i : Nat) (hi : i < d) (v : Vec) (t : Int) :
    dot d v (diag t i) = v i * t := by
  refine Eq.trans ?_ (finSum_delta d i hi (v i * t))
  apply finSum_ext
  intro j _
  unfold diag
  cases h : Nat.beq j i with
  | false => exact imul_zero _
  | true => rw [nat_beq_true_eq_af h]; rfl

theorem const_sum (n : Nat) (t : Int) :
    finSum n (fun _ => t) = Int.ofNat n * t := by
  induction n with
  | zero => exact (izero_mul _).symm
  | succ n ih =>
    change finSum n (fun _ => t) + t = (Int.ofNat n + 1) * t
    rw [ih, iadd_mul, ione_mul]

theorem row_sq (d i : Nat) (hi : i < d) (v : Vec) (c t : Int) :
    let r := vecSub (vecScale c v) (diag t i)
    dot d r r = c * (c * dot d v v) - c * (v i * t) -
      (c * (v i * t) - t * t) := by
  dsimp only
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_scale_left,
    dot_scale_right, dot_scale_left, dot_comm d (diag t i), dot_scale_left,
    diag_dot d i hi, diag_dot d i hi]
  unfold diag
  rw [nat_beq_self_af]
  rfl

theorem frame_sos (d : Nat) (F : Mat) (symm : ∀ i j, F i j = F j i) :
    inner d (residual d F) (residual d F) =
      Int.ofNat d * (Int.ofNat d * tr2 d F - tr d F * tr d F) := by
  let c := Int.ofNat d
  let t := tr d F
  have h : inner d F F = tr2 d F := by
    apply finSum_ext
    intro i _
    apply finSum_ext
    intro j _
    exact congrArg (F i j * ·) (symm i j)
  unfold inner at *
  rw [← h]
  refine Eq.trans (finSum_ext d _ _ (fun i hi => row_sq d i hi (F i) c t)) ?_
  rw [finSum_sub, finSum_sub, finSum_sub, finSum_scale, finSum_scale,
      finSum_scale, finSum_scale_right, const_sum]
  change c * (c * inner d F F) - c * (t * t) - (c * (t * t) - c * (t * t)) =
    c * (c * inner d F F - t * t)
  rw [isub_self, isub_eq _ 0, show -(0:Int) = 0 from rfl, iadd_zero, imul_sub]

theorem sum_zero_entry (n : Nat) (f : Vec) (hp : ∀ i, 0 ≤ f i)
    (h : finSum n f = 0) (i : Nat) (hi : i < n) : f i = 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    have z := int_eq_zero_of_add_nonneg (finSum_nonneg n f (fun j _ => hp j)) (hp n) h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e => rw [e]; exact z.2
    | inr l => exact ih z.1 l

theorem inner_pos (d : Nat) (A : Mat) : 0 ≤ inner d A A :=
  finSum_nonneg d _ fun _ _ => finSum_nonneg d _ fun _ _ => isq_nonneg_af _

theorem trace_cauchy_schwarz (d : Nat) (hd : 1 ≤ Int.ofNat d) (F : Mat)
    (symm : ∀ i j, F i j = F j i) :
    tr d F * tr d F ≤ Int.ofNat d * tr2 d F := by
  apply ile_of_sub_nonneg
  apply int_nonneg_of_mul_pos_left hd
  rw [← frame_sos d F symm]
  exact inner_pos _ _

theorem tight_frame_equality_iff (d : Nat) (hd : 1 ≤ Int.ofNat d) (F : Mat)
    (symm : ∀ i j, F i j = F j i) :
    Int.ofNat d * tr2 d F = tr d F * tr d F ↔ Tight d F := by
  let R := residual d F
  have s := frame_sos d F symm
  constructor
  · intro eq i hi j hj
    rw [eq, isub_self, imul_zero] at s
    have row := sum_zero_entry d (fun k => dot d (R k) (R k))
      (fun _ => finSum_nonneg d _ fun _ _ => isq_nonneg_af _) s i hi
    exact isub_eq_zero_iff.mp (int_eq_zero_of_sq_zero
      (sum_zero_entry d (fun k => R i k * R i k) (fun _ => isq_nonneg_af _) row j hj))
  · intro tight
    have z : inner d R R = 0 := by
      refine Eq.trans ?_ (finSum_zero d)
      apply finSum_ext
      intro i hi
      refine Eq.trans ?_ (finSum_zero d)
      apply finSum_ext
      intro j hj
      have e : R i j = 0 := isub_eq_zero_iff.mpr (tight i hi j hj)
      change R i j * R i j = 0
      rw [e, imul_zero]
    have eq := s.symm.trans z
    let g := Int.ofNat d * tr2 d F - tr d F * tr d F
    have p : 0 ≤ g := int_nonneg_of_mul_pos_left hd (eq.symm ▸ ile_refl_af 0)
    have q : 0 ≤ -g := by
      apply int_nonneg_of_mul_pos_left hd
      rw [imul_neg, show Int.ofNat d * g = 0 from eq]
      exact ile_refl_af 0
    exact isub_eq_zero_iff.mp (int_eq_zero_of_add_nonneg p q (iadd_neg_right g)).1

theorem cyclic (d n : Nat) (A B : Mat) :
    tr d (matMul n A B) = tr n (matMul d B A) := by
  unfold tr matMul
  rw [finSum_swap]
  apply finSum_ext
  intro i _
  apply finSum_ext
  intro j _
  exact imul_comm _ _

theorem regroup (n d : Nat) (A B C : Mat) (i j : Nat) :
    matMul d (matMul n A B) C i j = matMul n A (matMul d B C) i j := by
  unfold matMul
  rw [finSum_ext d _ _ (fun k _ =>
    (finSum_scale_right n (C k j) (fun l => A i l * B l k)).symm), finSum_swap]
  apply finSum_ext
  intro l _
  rw [← finSum_scale]
  apply finSum_ext
  intro k _
  exact imul_assoc _ _ _

theorem cyclic_square (d n : Nat) (A B : Mat) :
    tr2 d (matMul n A B) = tr2 n (matMul d B A) := by
  unfold tr2
  have rotate (m k : Nat) (X Y Z : Mat) :
      tr m (matMul m (matMul k X Y) Z) = tr m (matMul k X (matMul m Y Z)) :=
    finSum_ext m _ _ fun i _ => regroup k m X Y Z i i
  rw [rotate, cyclic d n]
  apply finSum_ext
  intro i _
  refine Eq.trans ?_ (regroup n d (matMul d B A) B A i i)
  apply finSum_ext
  intro j _
  exact congrArg (· * A j i) (regroup d n B A B i j).symm

theorem gram_optimality (d n : Nat) (hd : 1 ≤ Int.ofNat d) (V : Mat) :
    let G := matMul d (matT V) V
    tr n G * tr n G ≤ Int.ofNat d * tr2 n G ∧
      (Int.ofNat d * tr2 n G = tr n G * tr n G ↔ Tight d (matMul n V (matT V))) := by
  dsimp only
  rw [cyclic n d, cyclic_square n d]
  have symm : ∀ i j, matMul n V (matT V) i j = matMul n V (matT V) j i :=
    fun i j => dot_comm n (V i) (V j)
  exact ⟨trace_cauchy_schwarz d hd _ symm, tight_frame_equality_iff d hd _ symm⟩

def unequal : Mat := fun i j => if i == j then (if i == 0 then 1 else 2) else 0

theorem strict_gap :
    let F := matMul 2 unequal (matT unequal)
    tr 2 F * tr 2 F < 2 * tr2 2 F ∧ 2 * tr2 2 F - tr 2 F * tr 2 F = 9 := by
  decide +kernel
end Exterior
