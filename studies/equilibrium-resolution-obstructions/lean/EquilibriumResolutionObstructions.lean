import Init

/-!
# Finite observations, contraction and axial area

Logarithmic curvature, operator estimates and the integrated slice
constraint enter as hypotheses. All fields are abstract.
-/
set_option autoImplicit false

namespace EquilibriumResolution
open Lean.Grind Std

section Algebra
variable {K : Type} [Field K]

def defect {X I : Type} (π : X → I → K) (F : X → X)
    (G : (I → K) → I → K) (x : X) (i : I) : K := π (F x) i - G (π x) i

theorem refinement {X I : Type} (π : X → I → K) (F : X → X)
    (J : (I → K) → X) (V : X → X)
    (hv : ∀ x i, π (F (V x)) i = π (F x) i) (x : X) (i : I) :
    defect π F (fun y => π (F (J y))) x i =
      π (F (V x)) i - π (F (J (π x))) i := by
  unfold defect
  rw [hv]

/-- Nonlinear composition needs a finite difference of the second map. -/
theorem compose {X I : Type} (π : X → I → K) (F H : X → X)
    (G L : (I → K) → I → K) (x : X) (i : I) :
    defect π (H ∘ F) (L ∘ G) x i =
      defect π H L (F x) i + (L (π (F x)) i - L (G (π x)) i) := by
  simp only [defect, Function.comp_apply]
  grind

theorem feedback_leakage {X : Type} (P F : X → X) (u : X → K) (x : X) :
    u (P (F x)) - u (F (P x)) =
      (u (P (F x)) - u (P (F (P x)))) - (u (F (P x)) - u (P (F (P x)))) := by
  grind

theorem quadratic_average (m t : K) :
    (m + t)^2 + (m - t)^2 - 2 * m^2 = 2 * t^2 := by grind

def total {I : Type} (f : I → K) : List I → K
  | [] => 0
  | i :: xs => f i + total f xs

theorem entropy_rate_identity {I : Type} (xs : List I) (g d l : I → K) :
    total (fun i => -(1 + l i) * (g i + d i)) xs -
      total (fun i => -(1 + l i) * g i) xs =
        -total (fun i => l i * d i) xs - total d xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih => simp only [total]; grind

/-- The two decompositions of the edge log ratio use forward and
reverse conditional probabilities respectively. -/
theorem edge_balance {I : Type} (xs : List I) (w p f q b : I → K)
    (factor : ∀ i, p i + f i = q i + b i) :
    total (fun i => w i * p i) xs + total (fun i => w i * f i) xs =
      total (fun i => w i * q i) xs + total (fun i => w i * b i) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := congrArg (fun z => w i * z) (factor i)
    simp only [total]
    grind

def budget (m : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => budget m n + m n

theorem entropy_telescope (D m b : Nat → K)
    (step : ∀ n, D n + m n = D (n+1) + b n) (n : Nat) :
    D n + budget b n = D 0 + budget m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := step n
    simp only [budget]
    grind
end Algebra

section Order
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- A finite transport between sites with scores l.
Minimum transported mass equals half the one-norm. -/
theorem transfer_rate {I : Type} (xs : List I) (w src dst : I → K)
    (lo hi : K) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, lo ≤ src i ∧ src i ≤ hi)
    (hd : ∀ i, lo ≤ dst i ∧ dst i ≤ hi) :
    let change := total (fun i => w i * (src i - dst i)) xs
    let bound := (hi - lo) * total w xs;
    -bound ≤ change ∧ change ≤ bound := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih =>
    have u := OrderedRing.mul_le_mul_of_nonneg_left
      (show src i - dst i ≤ hi - lo by have := hs i; have := hd i; grind) (hw i)
    have v := OrderedRing.mul_le_mul_of_nonneg_left
      (show lo - hi ≤ src i - dst i by have := hs i; have := hd i; grind) (hw i)
    simp only [total]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem binary_curvature (x : K) :
    1 - x * (1-x) * (4 + 4 * (2*x - 1)^2) = ((2*x - 1)^2)^2 := by grind

/-- d is half the one-norm and h = 2q-1.
The premise integrates the curvature minorant on the binary segment. -/
theorem quartic_entropy {d h D : K}
    (integral : d^2 * (18 + 18*h^2 + 24*h*d + 12*d^2) ≤ 9*D) :
    18 * (2*d)^2 + (2*d)^4 + 8*d^2*(3*h + 2*d)^2 ≤ 36*D := by
  grind

theorem terminal_defect (D m b : Nat → K) (n : Nat) (e : K)
    (step : ∀ t, D t + m t = D (t+1) + b t)
    (binary : 18*e^2 + e^4 ≤ 36*D n) :
    18*e^2 + e^4 + 36*budget b n ≤ 36*(D 0 + budget m n) := by
  have := entropy_telescope D m b step n
  grind

def accumulated (L : K) (δ : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => L * accumulated L δ n + δ n

theorem orbit_telescope {X : Type} (x y : Nat → X) (G : X → X)
    (dist : X → X → K) (L : K) (δ : Nat → K)
    (start : dist (x 0) (y 0) = 0) (predict : ∀ n, y (n+1) = G (y n))
    (tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hl : 0 ≤ L) (lip : ∀ a b, dist (G a) (G b) ≤ L * dist a b)
    (step : ∀ n, dist (x (n+1)) (G (x n)) ≤ δ n) (n : Nat) :
    dist (x n) (y n) ≤ accumulated L δ n := by
  induction n with
  | zero => rw [start, accumulated]; exact le_refl _
  | succ n ih =>
    have := tri (x (n+1)) (G (x n)) (G (y n))
    have := lip (x n) (y n)
    have := OrderedRing.mul_le_mul_of_nonneg_left ih hl
    have := step n
    rw [predict, accumulated]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem nonexpansive_budget (δ : Nat → K) (n : Nat) :
    accumulated 1 δ n = budget δ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulated, ih, Semiring.one_mul, budget]

theorem signed_change {s mf mb u a₀ a₁ df db : K}
    (change : s = mb - mf) (early : mf + u ≤ a₀) (late : mb + u ≤ a₁)
    (forward : 18*df^2 + df^4 ≤ 36*mf) (backward : 18*db^2 + db^4 ≤ 36*mb) :
    36*(u-a₀) + 18*db^2 + db^4 ≤ 36*s ∧
    36*s + 18*df^2 + df^4 ≤ 36*(a₁-u) := by grind


/- The elementary log inequality per atom can be proved by differentiating
twice. This is its curvature numerator. -/
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem tangent_curvature (x : K) :
    (x + 2)^3 - 27*x = (x-1)^2*(x+8) := by grind

/-- w=2p+4q, d=|p-q|, r=p log(p/q)-p+q. Omit empty pairs. -/
theorem dual_atom {w d r : K} (hw : 0 < w) (localBound : 3*d^2 ≤ w*r) (t : K) :
    6*t*d ≤ w*t^2 + 3*r := by
  have h : 0 ≤ (w*t - 3*d)^2 := OrderedRing.sq_nonneg
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hw).mp
  grind

theorem dual_sum {I : Type} (xs : List I) (w d r : I → K)
    (hw : ∀ i, 0 < w i) (localBound : ∀ i, 3*(d i)^2 ≤ w i*r i) (t : K) :
    6*t*total d xs ≤ total w xs*t^2 + 3*total r xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih =>
    have := dual_atom (hw i) (localBound i) t
    simp only [total]
    grind

/-- Finite Pinsker inequality from scalar logarithm bounds, followed
by contraction of the observer. No metric or entropy estimate on the
whole list is assumed. -/
theorem coarse_entropy {I : Type} (xs : List I) (w d r : I → K)
    (hw : ∀ i, 0 < w i) (localBound : ∀ i, 3*(d i)^2 ≤ w i*r i)
    (mass : total w xs = 6) {t e : K} (half : 2*t = total d xs)
    (he : 0 ≤ e) (contract : e ≤ total d xs) :
    e^2 ≤ 2*total r xs := by
  have h := dual_sum xs w d r hw localBound t
  rw [mass, ← half] at h
  have a := OrderedRing.mul_le_mul_of_nonneg_left contract he
  have b := OrderedRing.mul_le_mul_of_nonneg_right contract (le_trans he contract)
  rw [← half] at a b
  grind

theorem gap_inverse {γ norm residual err : K}
    (hγ : 0 < γ) (lower : γ * norm ≤ residual)
    (upper : residual ≤ γ * err) : norm ≤ err :=
  (Field.IsOrdered.mul_le_mul_iff_of_pos_left hγ).mp (le_trans lower upper)

theorem two_columns {U V H T a b d z : K}
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (head : H ≤ a * U + b * V) (tail : T ≤ d * (U + V))
    (col₁ : a + d ≤ z) (col₂ : b + d ≤ z) : H + T ≤ z * (U + V) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right col₁ hu
  have := OrderedRing.mul_le_mul_of_nonneg_right col₂ hv
  grind

/-- Y, Z and W are scaled by a common positive tail gap γ.
W is half a bound on the second derivative after scaling. -/
theorem gap_radii {γ Y Z W r : K} (hr : 0 < r)
    (hz : 0 ≤ Z) (hw : 0 ≤ W)
    (ball : Y + Z*r + W*r^2 < γ*r) (small : W*r^2 ≤ Y) :
    Y + (Z + W*r)*r < γ*r ∧ 0 ≤ Z + 2*W*r ∧ Z + 2*W*r < γ := by
  have := OrderedRing.mul_nonneg hw (show 0 ≤ r by grind)
  have hk : r*(Z + 2*W*r) < r*γ := by grind
  have := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hr).mp hk
  grind

theorem contraction_unique {γ z d : K} (hl : z < γ)
    (hd : 0 ≤ d) (fixed : γ*d ≤ z*d) : d = 0 := by
  by_cases h : 0 < d
  · have := OrderedRing.mul_pos (show 0 < γ-z by grind) h
    grind
  · grind
end Order

section Geometry
variable {K : Type} [Field K]

/-- At two distinct Kerr-Newman roots both frequency numerators
can vanish only on this exceptional locus. -/
theorem double_sync {outer inner ω a m e Q : K}
    (sep : outer - inner ≠ 0) (product : outer * inner = a^2 + Q^2)
    (plus : ω*(outer^2 + a^2) = a*m + e*Q*outer)
    (minus : ω*(inner^2 + a^2) = a*m + e*Q*inner) :
    ω*(outer + inner) = e*Q ∧ a*m + ω*Q^2 = 0 := by
  have z : (outer-inner)*(ω*(outer+inner)-e*Q) = 0 := by grind
  have k := (Field.of_mul_eq_zero z).resolve_left sep
  have k₁ := congrArg (fun x => outer*x) k
  have k₂ := congrArg (fun x => ω*x) product
  grind

/-- Real and imaginary parts of the derivative of (1-i c x)u. -/
theorem maxwell_square (c x p q dp dq : K) :
    (dp+c*(q+x*dq))^2 + (dq-c*(p+x*dp))^2 =
      (1+c^2*x^2)*(dp^2+dq^2) - 2*c*(p*dq-q*dp) +
        c^2*(p^2+q^2+2*x*(p*dp+q*dq)) := by grind

theorem axial_square (u f P c : K) :
    (u*P - c*f)^2 = u^2*P^2 - 2*c*P*u*f + c^2*f^2 := by grind

theorem test_weight (b x : K) :
    (b*x)^2 - b*(1+b*x^2) = -b := by grind

/-- Coefficients of the equality profile g=(1-x²)(C+d x²). -/
theorem extremal_profile (x b C d y s : K)
    (hd : d = -(y*b)) (hc : C+d = 1+b)
    (balance : b*(1+y+s) = 1+3*y-s) :
    (1+b*x^2)*(2*(d-C)-12*d*x^2) -
      2*b*x*(2*(d-C)*x-4*d*x^3) + 2*b*((1-x^2)*(C+d*x^2)) =
      6*y*(1+b*x^2)^2 - 2*s*(1+b)^2 := by
  have h := congrArg (fun z => (1+b)*z) balance
  rw [show C = 1+b-d by grind, hd]
  grind

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- N and F are the trace-free mixed Einstein and Maxwell tensors.
After trace expansion the residual pairs N² minus a scalar with N-3F. -/
theorem cubic_obstruction {L pairing : K} (active : 0 < L)
    (traceEq : 8*pairing = 3*L^3) : 0 < pairing := by
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos active active) active
  grind

theorem twist_violation {A B σ slope : K} (hA : 0 < A)
    (law : A*slope = A - σ*(3*A-B)) (tail : A < σ*(3*A-B)) :
    slope < 0 := by
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hA).mp
  grind

theorem clock_floor {r₂ C Q₂ d shear : K}
    (hd : 0 ≤ d) (hs : 0 ≤ shear) (hQ : 0 < Q₂)
    (constraint : shear + 2*Q₂ + 2*d ≤ C*r₂^2 + 2*r₂) :
    2*Q₂ ≤ C*r₂^2 + 2*r₂ ∧ r₂ ≠ 0 := by
  constructor
  · grind
  · intro h
    rw [h] at constraint
    grind

/-- Integrated slice inequality with signed angular momenta p and m,
charge square s, cosmological parameters X and Y, and loss allowance ε.
W and V denote integrated gravitational and electromagnetic energies. -/
theorem axial_envelope {X Y c I p m W V s ε : K}
    (test : W + V + c^2*I ≤ 2*X + 2*Y*c^2 + ε)
    (twist : 2*c*p ≤ W + c^2*I)
    (flux : 2*(1-c^2)*s + 2*c*m ≤ V) :
    2*c*(p+m) ≤ 2*(X-s) + 2*(Y+s)*c^2 + ε := by grind

/-- j=4J/R², X=1+λ-s, Y=1+λ/3+s. The nonnegative remainder
measures failure to saturate the two squares and the slice constraint. -/
theorem area_remainder {X Y j c slack ε : K}
    (hy : 0 < Y) (optimal : 2*Y*c = j)
    (estimate : 2*c*j + slack ≤ 2*X + 2*Y*c^2 + ε) :
    j^2 + 2*Y*slack ≤ 4*X*Y + 2*Y*ε := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left estimate (show 0 ≤ Y by grind)
  rw [← optimal] at h ⊢
  grind

theorem area_bound {X Y j c : K} (hy : 0 < Y)
    (optimal : 2*Y*c = j)
    (allTests : ∀ t, 2*t*j ≤ 2*X + 2*Y*t^2) : j^2 ≤ 4*X*Y := by
  have h := area_remainder (X := X) (slack := 0) (ε := 0) hy optimal
    (by have := allTests c; grind)
  grind

end Geometry
end EquilibriumResolution

