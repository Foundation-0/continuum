/-
Exact orthogonal gauge invariance and subspace shadow identities.

Exact cave-shadow gauge identities over Int (cleared denominators), pure Init,
constructive axiom profile [propext, Quot.sound] (no Classical.choice).

Vectors are maps `Fin 3 -> Int`.  A rational Pythagorean gauge rotation
R(a,b) with a*a + b*b = c*c acts on the spike pair (u, v) as
  u' = a*u + b*v,   v' = -b*u + a*v      (unnormalized; divide by c).
-/

namespace GaugeShadow

/-- Gauge-rotated first axis (unnormalized). -/
def rotU (a b : Int) (u v : Fin 3 → Int) : Fin 3 → Int := fun i => a * u i + b * v i

/-- Gauge-rotated second axis (unnormalized). -/
def rotV (a b : Int) (u v : Fin 3 → Int) : Fin 3 → Int := fun i => -b * u i + a * v i

/-- Rank-2 spike projector entry `(u u^T + v v^T)_{ij}`. -/
def spike (u v : Fin 3 → Int) (i j : Fin 3) : Int := u i * u j + v i * v j

/-- Kronecker delta over Int. -/
def delta (i j : Fin 3) : Int := if i = j then 1 else 0

/-- Observed Gram shadow `M = lam (u u^T + v v^T) + s I` (equal spikes: degenerate). -/
def shadow (lam s : Int) (u v : Fin 3 → Int) (i j : Fin 3) : Int :=
  lam * spike u v i j + s * delta i j

/-- Three-term dot product. -/
def dot3 (w u : Fin 3 → Int) : Int := w 0 * u 0 + w 1 * u 1 + w 2 * u 2

/-- Core two-atom gauge identity: (aX+bY)^2 + (-bX+aY)^2 = (a^2+b^2)(X^2+Y^2). -/
theorem gauge_sq_identity (a b X Y : Int) :
    (a * X + b * Y) * (a * X + b * Y) + (-b * X + a * Y) * (-b * X + a * Y)
      = (a * a + b * b) * (X * X + Y * Y) := by
  simp only [Int.mul_add, Int.mul_neg, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Bilinear gauge identity on the outer product (works for any pair u, v). -/
theorem gauge_outer_identity (a b : Int) (u v : Fin 3 → Int) (i j : Fin 3) :
    spike (rotU a b u v) (rotV a b u v) i j = (a * a + b * b) * spike u v i j := by
  simp only [spike, rotU, rotV, Int.mul_add, Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Theorem B (gauge shadow invariance, cleared form): for every Pythagorean
gauge (a*a + b*b = c*c) the rotated spike pair reproduces `c^2 * M` exactly,
i.e. the normalized rotated axes give the identical Gram shadow `M`. -/
theorem theoremB_shadow_invariant (a b c lam s : Int) (u v : Fin 3 → Int)
    (hpyth : a * a + b * b = c * c) (i j : Fin 3) :
    lam * spike (rotU a b u v) (rotV a b u v) i j + (c * c) * (s * delta i j)
      = (c * c) * shadow lam s u v i j := by
  rw [gauge_outer_identity, hpyth]
  simp only [shadow, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]

/-- Theorem A(i): projector trace scales by exactly a^2+b^2 = c^2 (normalized trace invariant). -/
theorem theoremA_trace (a b c : Int) (u v : Fin 3 → Int) (hpyth : a * a + b * b = c * c) :
    spike (rotU a b u v) (rotV a b u v) 0 0 + spike (rotU a b u v) (rotV a b u v) 1 1
      + spike (rotU a b u v) (rotV a b u v) 2 2
      = (c * c) * (spike u v 0 0 + spike u v 1 1 + spike u v 2 2) := by
  rw [gauge_outer_identity, gauge_outer_identity, gauge_outer_identity, hpyth]
  simp only [Int.mul_add]

/-- Theorem A(ii): Frobenius energy of the spike block scales by exactly c^4. -/
theorem theoremA_frobenius (a b c : Int) (u v : Fin 3 → Int) (hpyth : a * a + b * b = c * c)
    (i j : Fin 3) :
    spike (rotU a b u v) (rotV a b u v) i j * spike (rotU a b u v) (rotV a b u v) i j
      = (c * c) * (c * c) * (spike u v i j * spike u v i j) := by
  rw [gauge_outer_identity, hpyth]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Summed squared Frobenius norm of a 3x3 matrix. -/
def frobSq (M : Fin 3 → Fin 3 → Int) : Int :=
  M 0 0 * M 0 0 + M 0 1 * M 0 1 + M 0 2 * M 0 2
    + M 1 0 * M 1 0 + M 1 1 * M 1 1 + M 1 2 * M 1 2
    + M 2 0 * M 2 0 + M 2 1 * M 2 1 + M 2 2 * M 2 2

/-- Theorem A(ii-sum): summed Frobenius energy of the 3x3 spike block scales by c^4. -/
theorem theoremA_frobenius_sum (a b c : Int) (u v : Fin 3 → Int) (hpyth : a * a + b * b = c * c) :
    frobSq (spike (rotU a b u v) (rotV a b u v)) = (c * c) * (c * c) * frobSq (spike u v) := by
  simp only [frobSq,
    theoremA_frobenius a b c u v hpyth 0 0, theoremA_frobenius a b c u v hpyth 0 1,
    theoremA_frobenius a b c u v hpyth 0 2, theoremA_frobenius a b c u v hpyth 1 0,
    theoremA_frobenius a b c u v hpyth 1 1, theoremA_frobenius a b c u v hpyth 1 2,
    theoremA_frobenius a b c u v hpyth 2 0, theoremA_frobenius a b c u v hpyth 2 1,
    theoremA_frobenius a b c u v hpyth 2 2, Int.mul_add]

/-- Linear transport of a probe dot product through the gauge. -/
theorem dot3_rotU (a b : Int) (w u v : Fin 3 → Int) :
    dot3 w (rotU a b u v) = a * dot3 w u + b * dot3 w v := by
  simp only [dot3, rotU, Int.mul_add, Int.mul_left_comm]
  omega

theorem dot3_rotV (a b : Int) (w u v : Fin 3 → Int) :
    dot3 w (rotV a b u v) = -b * dot3 w u + a * dot3 w v := by
  simp only [dot3, rotV, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_left_comm]
  omega

/-- Theorem A(iii): in-subspace captured energy of ANY probe w is gauge invariant
(scaled by c^2), hence the out-of-subspace bulk energy |w|^2 - captured is exact. -/
theorem theoremA_captured_energy (a b c : Int) (w u v : Fin 3 → Int)
    (hpyth : a * a + b * b = c * c) :
    dot3 w (rotU a b u v) * dot3 w (rotU a b u v) + dot3 w (rotV a b u v) * dot3 w (rotV a b u v)
      = (c * c) * (dot3 w u * dot3 w u + dot3 w v * dot3 w v) := by
  rw [dot3_rotU, dot3_rotV, gauge_sq_identity, hpyth]

/-- Theorem A(iv): a bulk probe orthogonal to the spike pair stays orthogonal
to every gauge-rotated pair (out-of-subspace projection is exact). -/
theorem theoremA_bulk_orthogonal (a b : Int) (w u v : Fin 3 → Int)
    (hu : dot3 w u = 0) (hv : dot3 w v = 0) :
    dot3 w (rotU a b u v) = 0 ∧ dot3 w (rotV a b u v) = 0 := by
  rw [dot3_rotU, dot3_rotV, hu, hv]
  exact ⟨by simp only [Int.mul_zero, Int.add_zero], by simp only [Int.mul_zero, Int.add_zero]⟩

/-- Schur-complement omitted-variable defect of a 3x3 block w.r.t. coordinate 2:
`M00*M22 - M02^2` (cleared form of M00 - M02^2/M22 times M22). -/
def schurDefect (M : Fin 3 → Fin 3 → Int) : Int := M 0 0 * M 2 2 - M 0 2 * M 0 2

/-- Theorem A(v): the Schur defect of the cleared rotated shadow equals c^4 times
the Schur defect of the observed shadow (gauge invariant after normalization). -/
theorem theoremA_schur_invariant (a b c lam s : Int) (u v : Fin 3 → Int)
    (hpyth : a * a + b * b = c * c) :
    schurDefect (fun i j => lam * spike (rotU a b u v) (rotV a b u v) i j + (c * c) * (s * delta i j))
      = (c * c) * (c * c) * schurDefect (shadow lam s u v) := by
  simp only [schurDefect, theoremB_shadow_invariant a b c lam s u v hpyth]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]

/-- Standard basis spike pair e0, e1 and bulk probe e2. -/
def e0 : Fin 3 → Int := fun i => if i = 0 then 1 else 0
def e1 : Fin 3 → Int := fun i => if i = 1 then 1 else 0
def e2 : Fin 3 → Int := fun i => if i = 2 then 1 else 0

/-- Theorem B (obstruction, general family): for EVERY Pythagorean gauge with b ≠ 0
the rotated axis is not the (scaled) original axis, although the shadow is identical. -/
theorem theoremB_axis_unidentifiable (a b c : Int) (hb : b ≠ 0) :
    rotU a b e0 e1 1 ≠ c * e0 1 := by
  have h1 : rotU a b e0 e1 1 = a * 0 + b * 1 := rfl
  have h2 : c * e0 1 = c * 0 := rfl
  rw [h1, h2]
  omega

/-- Euclid parametrization: every (m,n) yields an exact rational gauge
(m^2-n^2)^2 + (2mn)^2 = (m^2+n^2)^2 (full rational angle spectrum cos = a/c). -/
theorem euclid_gauge_family (m n : Int) :
    (m * m - n * n) * (m * m - n * n) + (m * n + m * n) * (m * n + m * n)
      = (m * m + n * n) * (m * m + n * n) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Concrete Law-5 cave-shadow witness (3,4,5): identical shadow entries, rotated axis. -/
theorem witness_345_shadow (lam s : Int) (i j : Fin 3) :
    lam * spike (rotU 3 4 e0 e1) (rotV 3 4 e0 e1) i j + (5 * 5) * (s * delta i j)
      = (5 * 5) * shadow lam s e0 e1 i j :=
  theoremB_shadow_invariant 3 4 5 lam s e0 e1 (by decide) i j

theorem witness_345_axis_moves : rotU 3 4 e0 e1 ≠ (fun i => 5 * e0 i) := by
  intro h
  have h1 := congrFun h 1
  exact absurd h1 (by decide)

/-- Distinct rational angles: cos = 3/5, 5/13, 8/17 are pairwise distinct (cross-multiplied). -/
theorem witness_angles_distinct : 3 * 13 ≠ 5 * 5 ∧ 3 * 17 ≠ 8 * 5 ∧ 5 * 17 ≠ 8 * 13 ∧
    (5 * 5 + 12 * 12 = 13 * 13) ∧ (8 * 8 + 15 * 15 = 17 * 17) := by decide

/-- NonVacuity witnesses for every quantified hypothesis bundle in this file. -/
theorem nonvacuity_theoremB_shadow_invariant : ∃ a b c : Int, a * a + b * b = c * c ∧ b ≠ 0 :=
  ⟨3, 4, 5, by decide, by decide⟩

theorem nonvacuity_theoremA_trace : ∃ a b c : Int, a * a + b * b = c * c ∧ a ≠ c :=
  ⟨5, 12, 13, by decide, by decide⟩

theorem nonvacuity_theoremA_frobenius : ∃ a b c : Int, a * a + b * b = c * c ∧ 0 < b :=
  ⟨8, 15, 17, by decide, by decide⟩

theorem nonvacuity_theoremA_captured_energy :
    ∃ a b c : Int, a * a + b * b = c * c ∧ dot3 e0 (rotU a b e0 e1) ≠ dot3 e0 e0 :=
  ⟨3, 4, 5, by decide, by decide⟩

theorem nonvacuity_theoremA_bulk_orthogonal : dot3 e2 e0 = 0 ∧ dot3 e2 e1 = 0 ∧ dot3 e2 e2 = 1 := by
  decide

theorem nonvacuity_theoremA_schur_invariant : ∃ a b c : Int, a * a + b * b = c * c ∧ b ≠ 0 :=
  ⟨5, 12, 13, by decide, by decide⟩

theorem nonvacuity_theoremB_axis_unidentifiable : ∃ b : Int, b ≠ 0 ∧ 3 * 3 + b * b = 5 * 5 :=
  ⟨4, by decide, by decide⟩

theorem nonvacuity_theoremA_frobenius_sum :
    ∃ a b c : Int, a * a + b * b = c * c ∧ 0 < frobSq (spike e0 e1) :=
  ⟨3, 4, 5, by decide, by decide⟩

end GaugeShadow

#print axioms GaugeShadow.gauge_sq_identity
#print axioms GaugeShadow.gauge_outer_identity
#print axioms GaugeShadow.theoremB_shadow_invariant
#print axioms GaugeShadow.theoremA_trace
#print axioms GaugeShadow.theoremA_frobenius
#print axioms GaugeShadow.theoremA_frobenius_sum
#print axioms GaugeShadow.dot3_rotU
#print axioms GaugeShadow.dot3_rotV
#print axioms GaugeShadow.theoremA_captured_energy
#print axioms GaugeShadow.theoremA_bulk_orthogonal
#print axioms GaugeShadow.theoremA_schur_invariant
#print axioms GaugeShadow.theoremB_axis_unidentifiable
#print axioms GaugeShadow.euclid_gauge_family
#print axioms GaugeShadow.witness_345_shadow
#print axioms GaugeShadow.witness_345_axis_moves
#print axioms GaugeShadow.witness_angles_distinct
#print axioms GaugeShadow.nonvacuity_theoremB_shadow_invariant
#print axioms GaugeShadow.nonvacuity_theoremA_trace
#print axioms GaugeShadow.nonvacuity_theoremA_frobenius
#print axioms GaugeShadow.nonvacuity_theoremA_captured_energy
#print axioms GaugeShadow.nonvacuity_theoremA_bulk_orthogonal
#print axioms GaugeShadow.nonvacuity_theoremA_schur_invariant
#print axioms GaugeShadow.nonvacuity_theoremB_axis_unidentifiable
#print axioms GaugeShadow.nonvacuity_theoremA_frobenius_sum
