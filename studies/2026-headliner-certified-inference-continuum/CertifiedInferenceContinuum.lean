import Mathlib

-- uncompiled_source. Rational certificate interface with oriented tests.
namespace CertifiedInferenceContinuum

structure ScoreLaw (S : ℚ → ℚ) : Prop where
  zero : S 0 = 0
  unitPos : 0 < S 1
  rev : ∀ x, S (-x) = S x
  pool : ∀ x y, S (x + y) + S (x - y) = 2 * S x + 2 * S y

theorem natScale {S : ℚ → ℚ} (h : ScoreLaw S) (x : ℚ) (n : ℕ) :
    S (n * x) = (n : ℚ)^2 * S x := by
  suffices p : S (n * x) = (n : ℚ)^2 * S x ∧
      S (((n : ℚ) + 1) * x) = ((n : ℚ) + 1)^2 * S x from p.1
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨ih.2, ?_⟩
    have e := h.pool (((n : ℚ) + 1) * x) x
    rw [show ((n : ℚ) + 1) * x - x = n * x by ring,
        show ((n : ℚ) + 1) * x + x = ((n : ℚ) + 1 + 1) * x by ring,
        ih.1, ih.2] at e
    linear_combination e

theorem scoreRigidity {S : ℚ → ℚ} (h : ScoreLaw S) (t : ℚ) :
    S t = S 1 * t^2 := by
  have integers (z : ℤ) : S (z : ℚ) = (z : ℚ)^2 * S 1 := by
    cases z with
    | ofNat n => simpa using natScale h 1 n
    | negSucc n =>
      rw [Int.cast_negSucc, h.rev, neg_sq]
      simpa using natScale h 1 (n + 1)
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have eq : (t.den : ℚ) * t = (t.num : ℚ) := by
    rw [mul_comm]
    exact (eq_div_iff hd).mp (Rat.num_div_den t).symm
  have e := natScale h t t.den
  rw [eq, integers, ← eq] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [← e]
  ring

def radius (a b : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => a n * radius a b n + b n

theorem radiusClosed (a b : ℕ → ℚ) (n : ℕ) :
    radius a b n = ∑ i ∈ Finset.range n,
      b i * ∏ j ∈ Finset.range n, (if i < j then a j else 1) := by
  induction n with
  | zero => simp [radius]
  | succ n ih =>
    rw [radius, ih, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.prod_range_succ, ite_eq_left (Finset.mem_range.mp hi)]
      ring
    · have last : (∏ j ∈ Finset.range (n+1), (if n < j then a j else 1)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        exact ite_eq_right (not_lt.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      rw [last, mul_one]

-- true denotes a retained test. On the eliminated block all readings are negated.
structure System (V : Type) where
  score : ℚ → ℚ
  kept : V → Bool
  stages : ℕ
  gain : ℕ → ℚ
  localErr : ℕ → ℚ
  err : ℕ → V → ℚ
  ideal : V → ℚ
  margin : ℚ
  gap : ℚ
  defect : ℚ
  resolution : ℕ
  horizon : ℕ
  depth : ℕ
  readout : ℕ → V → ℚ

namespace System
variable {V : Type} (s : System V)

def eta := radius s.gain s.localErr s.stages
def report (v : V) := s.ideal v + s.err s.stages v
def fine (v : V) := s.readout s.depth v
def floorGap := min s.margin (s.gap - s.defect) - s.eta

def H1 := ScoreLaw s.score

structure H2 : Prop where
  initial : ∀ v, s.err 0 v = 0
  step : ∀ i, i < s.stages → 0 ≤ s.gain i ∧ 0 ≤ s.localErr i ∧
    ∀ v, |s.err (i+1) v| ≤ s.gain i * |s.err i v| + s.localErr i

structure H3 : Prop where
  budget : 0 ≤ s.defect
  separation : s.eta + s.defect < s.gap
  residual : ∀ v, |s.readout 0 v - s.ideal v| ≤ s.defect
  witness : ∀ v, (if s.kept v then s.margin + s.defect else s.gap) ≤ s.report v

structure H4 : Prop where
  resolved : s.horizon ≤ s.resolution
  commute : ∀ i, i < s.depth → s.horizon ≤ s.resolution →
    ∀ v, s.readout (i+1) v = s.readout i v

def Certified : Prop :=
  (0 < s.score 1 ∧ ∀ t, s.score t = s.score 1 * t^2) ∧
  0 < s.floorGap ∧
  ∀ v, s.floorGap ≤ s.fine v ∧ ∀ t, s.floorGap * s.score 1 * t^2 ≤ s.fine v * s.score t

theorem propagate (h : s.H2) (v : V) (i : ℕ) (hi : i ≤ s.stages) :
    |s.err i v| ≤ radius s.gain s.localErr i := by
  induction i with
  | zero => simp [radius, h.initial]
  | succ i ih =>
    obtain ⟨ha, _, hb⟩ := h.step i hi
    rw [radius]
    exact (hb v).trans (add_le_add (mul_le_mul_of_nonneg_left
      (ih (Nat.le_of_succ_le hi)) ha) le_rfl)

theorem preserve (h : s.H4) (v : V) (i : ℕ) (hi : i ≤ s.depth) :
    s.readout i v = s.readout 0 v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [h.commute i hi h.resolved v]
    exact ih (Nat.le_of_succ_le hi)

theorem masterBridge (one : s.H1) (two : s.H2) (three : s.H3) (four : s.H4)
    (ok : s.eta < s.margin) : s.Certified := by
  have law := scoreRigidity one
  have lo : 0 < s.floorGap := by
    unfold floorGap
    exact sub_pos.mpr (lt_min ok (by linarith [three.separation]))
  refine ⟨⟨one.unitPos, law⟩, lo, ?_⟩
  intro v
  have bound : s.floorGap ≤ s.fine v := by
    unfold fine floorGap
    rw [s.preserve four v s.depth le_rfl]
    have drift : |s.err s.stages v| ≤ s.eta := s.propagate two v s.stages le_rfl
    have upper := (abs_le.mp drift).2
    have lower := (abs_le.mp (three.residual v)).1
    have w := three.witness v
    unfold report at w
    split at w
    · linarith [min_le_left s.margin (s.gap - s.defect)]
    · linarith [min_le_right s.margin (s.gap - s.defect)]
  refine ⟨bound, ?_⟩
  intro t
  rw [law t, mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (mul_nonneg one.unitPos.le (sq_nonneg t))

end System

-- The independent box contains both adverse endpoints.
def Robust (M g d e : ℚ) : Prop :=
  ∀ u v : ℚ, |u| ≤ e → |v| ≤ d → 0 < M + d - u + v ∧ 0 < g - u + v

theorem sharpBox (M g d e : ℚ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Robust M g d e ↔ e < M ∧ e + d < g := by
  constructor
  · intro h
    obtain ⟨p, q⟩ := h e (-d) (by rw [abs_of_nonneg he]) (by rw [abs_neg, abs_of_nonneg hd])
    constructor <;> linarith
  · rintro ⟨hm, hg⟩ u v hu hv
    have a := (abs_le.mp hu).2
    have b := (abs_le.mp hv).1
    constructor <;> linarith

namespace Examples

def trial (f : ℚ → ℚ) (p q ep eq g : ℚ) (r : ℕ) (z : ℚ) : System Bool where
  score := f
  kept := id
  stages := 1
  gain := fun _ => 1
  localErr := fun _ => 1
  err := fun i v => if i = 0 then 0 else if v then ep else eq
  ideal := fun v => if v then p else q
  margin := 2
  gap := g
  defect := 1
  resolution := r
  horizon := 1
  depth := 1
  readout := fun i v => if v then (if i = 0 then p else z) else q

def quad (x : ℚ) := x^2
def base := trial quad 2 2 1 1 3 1 2
def badOne := trial (fun x => x^4) 2 2 1 1 3 1 2
def badTwo := trial quad (-1) 2 4 1 3 1 (-1)
def badThree := trial quad 2 (-1/2) 1 1 (1/2) 1 2
def badFour := trial quad 2 2 1 1 3 0 (-1)

theorem quadratic : ScoreLaw quad := by
  constructor
  · norm_num [quad]
  · norm_num [quad]
  · intro x
    simp [quad]
  · intro x y
    unfold quad
    ring

theorem unitTrace (f : ℚ → ℚ) (p q g z : ℚ) (r : ℕ) :
    (trial f p q 1 1 g r z).H2 := by
  constructor
  · intro v
    simp [trial]
  · intro i hi
    change i < 1 at hi
    have h : i = 0 := by omega
    subst i
    norm_num [trial]

theorem exactRead (f : ℚ → ℚ) (p q ep eq g : ℚ) :
    (trial f p q ep eq g 1 p).H4 := by
  constructor
  · exact le_rfl
  · intro i _ _ v
    simp [trial]

theorem blockCheck (f : ℚ → ℚ) (p ep z : ℚ) (r : ℕ) (h : p + ep = 3) :
    (trial f p 2 ep 1 3 r z).H3 := by
  constructor
  · norm_num [trial]
  · norm_num [System.eta, radius, trial]
  · intro v
    cases v <;> norm_num [trial]
  · intro v
    cases v <;> norm_num [trial, System.report, h]

theorem baseline : base.Certified := by
  apply System.masterBridge base quadratic (unitTrace _ _ _ _ _ _) (blockCheck _ _ _ _ _ (by norm_num))
    (exactRead _ _ _ _ _ _)
  norm_num [base, System.eta, radius, trial]

theorem dropOne : ¬ badOne.H1 ∧ badOne.H2 ∧ badOne.H3 ∧ badOne.H4 ∧
    badOne.eta < badOne.margin ∧ ¬ badOne.Certified := by
  refine ⟨?_, unitTrace _ _ _ _ _ _, blockCheck _ _ _ _ _ (by norm_num), exactRead _ _ _ _ _ _, ?_, ?_⟩
  · intro h
    have e := h.pool 1 1
    norm_num [badOne, trial] at e
  · norm_num [badOne, trial, System.eta, radius]
  · intro h
    have e := (h.2.2 true).2 (1/2)
    norm_num [badOne, trial, System.floorGap, System.eta, radius, System.fine, min_def] at e

theorem dropTwo : badTwo.H1 ∧ ¬ badTwo.H2 ∧ badTwo.H3 ∧ badTwo.H4 ∧
    badTwo.eta < badTwo.margin ∧ ¬ badTwo.Certified := by
  refine ⟨quadratic, ?_, blockCheck _ _ _ _ _ (by norm_num), exactRead _ _ _ _ _ _, ?_, ?_⟩
  · intro h
    have e := (h.step 0 (by decide)).2.2 true
    norm_num [badTwo, trial] at e
  · norm_num [badTwo, trial, System.eta, radius]
  · intro h
    have e := (h.2.2 true).1
    norm_num [badTwo, trial, System.floorGap, System.eta, radius, System.fine, min_def] at e

theorem dropThree : badThree.H1 ∧ badThree.H2 ∧ ¬ badThree.H3 ∧ badThree.H4 ∧
    badThree.eta < badThree.margin ∧ 0 < badThree.report false ∧
    badThree.fine false < 0 ∧ ¬ badThree.Certified := by
  refine ⟨quadratic, unitTrace _ _ _ _ _ _, ?_, exactRead _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · intro h
    have e := h.separation
    norm_num [badThree, trial, System.eta, radius] at e
  · norm_num [badThree, trial, System.eta, radius]
  · norm_num [badThree, trial, System.report]
  · norm_num [badThree, trial, System.fine]
  · intro h
    have e := h.2.1
    norm_num [badThree, trial, System.floorGap, System.eta, radius, min_def] at e

theorem dropFour : badFour.H1 ∧ badFour.H2 ∧ badFour.H3 ∧ ¬ badFour.H4 ∧
    badFour.eta < badFour.margin ∧ ¬ badFour.Certified := by
  refine ⟨quadratic, unitTrace _ _ _ _ _ _, blockCheck _ _ _ _ _ (by norm_num), ?_, ?_, ?_⟩
  · intro h
    have e := h.resolved
    norm_num [badFour, trial] at e
  · norm_num [badFour, trial, System.eta, radius]
  · intro h
    have e := (h.2.2 true).1
    norm_num [badFour, trial, System.floorGap, System.eta, radius, System.fine, min_def] at e

end Examples
end CertifiedInferenceContinuum
