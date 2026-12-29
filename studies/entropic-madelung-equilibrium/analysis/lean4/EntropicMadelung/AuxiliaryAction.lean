import EntropicMadelung.Order

/-!
# The auxiliary action and the domain of the logarithm

The printed action weights the source by `H - I`, the repaired one by `H`. Both have the stationary
point `H (I + X) = I`. There the repaired trace part vanishes and the printed one leaves `Tr X`.

The second half concerns real `2 × 2` matrices. A positive determinant does not give a positive matrix,
and `diag(-1,-2)` has no square root and so lies on no one-parameter group, while `-I` does.
-/

namespace EntropicMadelung

open Lean.Grind Std

/-! ## Matrices of any size over any ring -/

section Trace

variable {R : Type} [Ring R] {n : Nat}

/-- Square matrices. -/
abbrev Mat (n : Nat) (R : Type) := Fin n → Fin n → R

/-- The identity matrix. -/
def Mat.one : Mat n R := fun i j => ind (i.1 = j.1)

/-- The matrix product. -/
def Mat.mul (A B : Mat n R) : Mat n R := fun i j => sum fun k => A i k * B k j

/-- The entrywise sum. -/
def Mat.add (A B : Mat n R) : Mat n R := fun i j => A i j + B i j

/-- The entrywise difference. -/
def Mat.sub (A B : Mat n R) : Mat n R := fun i j => A i j - B i j

/-- The trace. -/
def Mat.tr (A : Mat n R) : R := sum fun i => A i i

/-- The stationary equation `H (I + X) = I` of the auxiliary field. -/
def OnShell (H X : Mat n R) : Prop := ∀ i j, H.mul (Mat.one.add X) i j = Mat.one i j

/-- `-H + I - H X`, the repaired action without its logarithm. -/
def repaired (H X : Mat n R) : Mat n R := (Mat.one.sub H).sub (H.mul X)

/-- `-H + I - (H - I) X`, the printed action without its logarithm. -/
def printed (H X : Mat n R) : Mat n R := (Mat.one.sub H).sub ((H.sub Mat.one).mul X)

theorem mul_one_add (H X : Mat n R) (i j : Fin n) :
    H.mul (Mat.one.add X) i j = H i j + H.mul X i j := by
  have h : ∀ k, H i k * (ind (k.1 = j.1) + X k j) = ind (k.1 = j.1) * H i k + H i k * X k j := fun k => by
    rw [Semiring.left_distrib]
    by_cases e : k.1 = j.1
    · rw [ind_true e, Semiring.mul_one, Semiring.one_mul]
    · rw [ind_false e, Semiring.mul_zero, Semiring.zero_mul]
  show (sum fun k => H i k * (ind (k.1 = j.1) + X k j)) = _
  rw [sum_congr h, sum_add, sum_ind_mul]
  rfl

theorem sub_one_mul (H X : Mat n R) (i j : Fin n) :
    (H.sub Mat.one).mul X i j = H.mul X i j - X i j := by
  have h : ∀ k, (H i k - ind (i.1 = k.1)) * X k j = H i k * X k j - ind (k.1 = i.1) * X k j := fun k => by
    rw [sub_mul]
    by_cases e : i.1 = k.1
    · rw [ind_true e, ind_true e.symm]
    · rw [ind_false e, ind_false fun e' => e e'.symm]
  show (sum fun k => (H i k - ind (i.1 = k.1)) * X k j) = _
  rw [sum_congr h, sum_sub, sum_ind_mul]
  rfl

/-- On shell every entry of `-H + I - H X` vanishes, not only the trace. -/
theorem repaired_entry_zero {H X : Mat n R} (h : OnShell H X) (i j : Fin n) : repaired H X i j = 0 := by
  have h1 := h i j
  rw [mul_one_add] at h1
  show Mat.one i j - H i j - H.mul X i j = 0
  rw [← h1, ← eq_sub_of_add (Semiring.add_comm (H.mul X i j) (H i j)), sub_self]

/-- **Repaired action.** `Tr(-H + I - H X) = 0` on shell, in every dimension and over every ring. -/
theorem repaired_trace_zero {H X : Mat n R} (h : OnShell H X) : (repaired H X).tr = 0 :=
  (sum_congr fun i => repaired_entry_zero h i i).trans (sum_zero n)

/-- The two actions differ by `X`, on shell or not. -/
theorem printed_eq_repaired_add (H X : Mat n R) (i j : Fin n) :
    printed H X i j = repaired H X i j + X i j := by
  show Mat.one i j - H i j - (H.sub Mat.one).mul X i j = Mat.one i j - H i j - H.mul X i j + X i j
  rw [sub_one_mul]
  refine (eq_sub_of_add ?_).symm
  rw [Semiring.add_assoc, Semiring.add_comm (X i j), sub_add_cancel, sub_add_cancel]

theorem printed_trace_eq (H X : Mat n R) : (printed H X).tr = (repaired H X).tr + X.tr := by
  unfold Mat.tr
  rw [sum_congr fun i => printed_eq_repaired_add H X i i, sum_add]

/-- **Printed action.** `Tr(-H + I - (H - I) X) = Tr X` on shell. -/
theorem printed_trace_residual {H X : Mat n R} (h : OnShell H X) : (printed H X).tr = X.tr := by
  rw [printed_trace_eq, repaired_trace_zero h, zero_add]

/-- The actions with their logarithm, whose value `l` is the same term in both. On shell the repaired
action is `l`, and the printed action equals it only if `Tr X = 0`. -/
theorem printed_value_iff {H X : Mat n R} (h : OnShell H X) (l : R) :
    l + (repaired H X).tr = l ∧ (l + (printed H X).tr = l ↔ X.tr = 0) := by
  rw [printed_trace_residual h, repaired_trace_zero h, Semiring.add_zero]
  refine ⟨rfl, fun e => ?_, fun e => by rw [e, Semiring.add_zero]⟩
  exact add_left_cancel (e.trans (Semiring.add_zero l).symm)

end Trace

/-- The scalar matrices `H = 1/2`, `X = 1` in dimension 2 are on shell, and the printed action is off by
`2`. -/
theorem printed_residual_example :
    OnShell (n := 2) (fun i j => (1 / 2 : Rat) * Mat.one i j) Mat.one ∧
      (printed (n := 2) (fun i j => (1 / 2 : Rat) * Mat.one i j) Mat.one).tr = 2 := by
  unfold OnShell
  decide +kernel

/-! ## Two by two matrices -/

/-- The matrix `[[a, b], [c, d]]`. -/
structure Mat2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

namespace Mat2

section

variable {R : Type} [CommRing R]

/-- The matrix product. -/
def mul (M N : Mat2 R) : Mat2 R :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d, M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- The determinant. -/
def det (M : Mat2 R) : R := M.a * M.d - M.b * M.c

/-- The quadratic form at the vector `(x, y)`. -/
def quad (M : Mat2 R) (x y : R) : R := x * (M.a * x + M.b * y) + y * (M.c * x + M.d * y)

/-- `diag(-1, -2)`. -/
def culver : Mat2 R := ⟨-1, 0, 0, -2⟩

/-- `-I`. -/
def negOne : Mat2 R := ⟨-1, 0, 0, -1⟩

/-- `[[c, -s], [s, c]]`, the rotation if `c² + s² = 1`. -/
def rot (c s : R) : Mat2 R := ⟨c, -s, s, c⟩

theorem det_mul (M N : Mat2 R) : (M.mul N).det = M.det * N.det := by
  simp only [det, mul]; grind

/-- `R² = -I` for the quarter turn `R = [[0, -1], [1, 0]]`. -/
theorem quarter_turn_sq : (rot (0 : R) 1).mul (rot 0 1) = negOne := by
  show Mat2.mk (0 * 0 + -1 * 1 : R) (0 * -1 + -1 * 0) (1 * 0 + 0 * 1) (1 * -1 + 0 * 0) = ⟨-1, 0, 0, -1⟩
  rw [Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul, Semiring.mul_one, Semiring.mul_zero,
    Semiring.mul_zero, Semiring.one_mul, zero_add, Semiring.add_zero, Semiring.add_zero]

/-- The product of two rotations is given by the addition formulas. -/
theorem rot_mul (c s c' s' : R) : (rot c s).mul (rot c' s') = rot (c * c' - s * s') (s * c' + c * s') := by
  have h1 : c * c' + -s * s' = c * c' - s * s' := by rw [neg_mul, ← Ring.sub_eq_add_neg]
  have h2 : c * -s' + -s * c' = -(s * c' + c * s') := by
    rw [neg_mul, mul_neg, neg_add, Semiring.add_comm]
  have h3 : s * -s' + c * c' = c * c' - s * s' := by
    rw [mul_neg, Semiring.add_comm, ← Ring.sub_eq_add_neg]
  show Mat2.mk (c * c' + -s * s') (c * -s' + -s * c') (s * c' + c * s') (s * -s' + c * c') = _
  rw [h1, h2, h3, rot]

/-- Rotations have determinant one. -/
theorem det_rot {c s : R} (h : c * c + s * s = 1) : (rot c s).det = 1 := by
  show c * c - -s * s = 1
  rw [neg_mul, Ring.sub_eq_add_neg, neg_neg, h]

/-- Any pair of functions with the addition formulas of cosine and sine gives a one-parameter group, and
it passes through `-I` where they take the values `-1` and `0`. Over the reals: `cos`, `sin` and `π`. -/
theorem negOne_on_rotation_group {T : Type} [Add T] {c s : T → R}
    (hc : ∀ x y, c (x + y) = c x * c y - s x * s y) (hs : ∀ x y, s (x + y) = s x * c y + c x * s y)
    {p : T} (hcp : c p = -1) (hsp : s p = 0) :
    (∀ x y, rot (c (x + y)) (s (x + y)) = (rot (c x) (s x)).mul (rot (c y) (s y))) ∧
      rot (c p) (s p) = negOne := by
  refine ⟨fun x y => by rw [rot_mul, hc, hs], ?_⟩
  rw [hcp, hsp, rot, negOne, neg_zero]

/-- The rotation `[[c, -s], [s, c]]` is self-adjoint for the Lorentzian form `diag(-1, 1)`: the product
`diag(-1, 1) · rot c s` is symmetric. Its determinant is one. So `det > 0` holds all the way from `I` to `-I`
along a path of admissible Lorentzian matrices. -/
theorem lorentz_path {c s : R} (h : c * c + s * s = 1) :
    ((⟨-1, 0, 0, 1⟩ : Mat2 R).mul (rot c s)).b = ((⟨-1, 0, 0, 1⟩ : Mat2 R).mul (rot c s)).c ∧
      (rot c s).det = 1 := by
  refine ⟨?_, det_rot h⟩
  show -1 * -s + 0 * c = 0 * c + 1 * s
  rw [neg_mul, mul_neg, neg_neg, Semiring.zero_mul, Semiring.add_comm]

end

section

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- `diag(-1, -2)` has determinant `2 > 0` and the distinct negative eigenvalues `-1` and `-2`, with the
coordinate vectors as eigenvectors. -/
theorem culver_spectrum :
    (culver : Mat2 K).det = 2 ∧ (0 : K) < 2 ∧ (-1 : K) ≠ -2 ∧ (-1 : K) < 0 ∧ (-2 : K) < 0 ∧
      (culver : Mat2 K).mul ⟨1, 0, 0, 0⟩ = ⟨-1, 0, 0, 0⟩ ∧
      (culver : Mat2 K).mul ⟨0, 0, 1, 0⟩ = ⟨0, 0, -2, 0⟩ := by
  simp only [culver, det, mul, mk.injEq]; grind

/-- **A positive determinant does not make a matrix positive.** Even the form of `culver` is negative at
every vector other than zero. -/
theorem culver_negative {x y : K} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < (culver : Mat2 K).det ∧ (culver : Mat2 K).quad x y < 0 := by
  have hx := mul_self_nonneg x
  have hy := mul_self_nonneg y
  have h1 : 0 < x * x + y * y := by
    rcases h with h | h
    · have := mul_self_pos h; grind
    · have := mul_self_pos h; grind
  simp only [culver, det, quad]; grind

/-- `diag(-1, -2)` is not the square of a matrix over an ordered field. -/
theorem culver_not_square (S : Mat2 K) : S.mul S ≠ culver := by
  intro h
  simp only [mul, culver, mk.injEq] at h
  obtain ⟨h1, h2, _, h4⟩ := h
  have ha := mul_self_nonneg S.a
  have hb : S.b * (S.a + S.d) = 0 := by grind
  by_cases hs : S.a + S.d = 0
  · have : S.d = -S.a := by grind
    rw [this] at h4
    grind
  · have : S.b = 0 := by grind
    rw [this] at h1
    grind

/-- **`diag(-1, -2)` lies on no one-parameter group** `t ↦ f t` with `f (s + t) = f s · f t`. A real
logarithm `L` would give the group `exp (t L)`, so there is none. -/
theorem culver_not_on_group {f : K → Mat2 K} (h : ∀ s t, f (s + t) = (f s).mul (f t)) (t : K) :
    f t ≠ culver := by
  intro e
  have h1 := h (t / 2) (t / 2)
  have h2 : t / 2 + t / 2 = t := by grind
  rw [h2, e] at h1
  exact culver_not_square _ h1.symm

end

end Mat2

end EntropicMadelung
