-- SPDX-License-Identifier: MIT
import LatticeIsotropy.ZPhi
import LatticeIsotropy.V120Geometry

/-!
# Part B: All-`n` Cauchy-Born Fourth-Moment Balance, Directional Quartic Isotropy, and Finite-Shell Checks

Pure `Init` Lean 4.36.0 (`[propext, Quot.sound]` ONLY; zero Mathlib, zero `Classical.choice`).

Proves:
1. Universal all-`n` non-degenerate fourth-moment balance (`FourthMomentBalance`, requiring
   `1 <= n`, `0 < S_card`, `0 < R2`, `0 < beta`, explicitly excluding the degenerate `alpha = beta = 0`
   case) and cleared-denominator Zener ratio equivalence (`zenerNum = 2 * beta`, `zenerDen = alpha - beta`):
     `alpha = 3 * beta  <->  n*(n+2)*alpha = 3*|S|*R^4 /\ n*(n+2)*beta = |S|*R^4`
   and `(zenerNum beta = zenerDen alpha beta /\ 0 < zenerDen alpha beta) <-> alpha = 3 * beta`.
2. Universal all-`n` directional quartic elasticity tensor identity:
     `Q_{alpha,beta}(u) = 3*beta*||u||^4 + (alpha - 3*beta) * sum_i u_i^4`
   for ALL `n : Nat` and ALL `u : Nat -> Int`, plus explicit `<110>` vs `<100>` anisotropy witness
   when `alpha != 3 * beta`, and the finite-shell bridge `shell_quartic_sum` (taking the full
   fourth-moment tensor `hM`, discharged explicitly below for ALL `D_n (n >= 3)`, `V120`, and `2 * E_8`).
3. Concrete shell instantiations proved from explicit vector lists:
   - All-`n` `D_n` root lists `dnRootList n` (`n >= 3`): exact bridge `shellMoment4 (dnRootList n) = dnMoment4 n`,
     degrees 1 and 3 vanish by sign-flip symmetry, degree-2 isotropy (`4*(n-1)*||u||^2`), full 4th-moment
     tensor `isoMoment4 (4*(n-1)) 4`, directional quartic `dn_quartic_sum_exact` for ALL `n >= 3`,
     cleared Zener ratio `A(D_n) = 2 / (n - 2)`, and uniqueness `A(D_n) = 1 <-> n = 4`.
   - Explicit 120-vertex `2 * V120` 600-cell shell (`alpha = 240, beta = 80, A = 1`): degrees 1 and 3 vanish,
     degree-2 isotropy (`120*||u||^2`), full 4th-moment tensor, and directional quartic `v120_quartic_isotropic`.
   - Explicit 240-vertex `2 * E_8` root shell (`twoE8Shell_nodup`, `length = 240`, `normSq = 8`,
     `alpha = 576, beta = 192, A = 1`): degrees 1 and 3 vanish, degree-2 isotropy (`240*||u||^2`),
     full combined odd-moment vanishing `e8_odd_moment_zero` across both orbits, and directional quartic
     `e8_quartic_isotropic`.
   - Concrete `[24, 12, 8]` Extended Binary Golay Code `G_24` (self-dual, exact weight spectrum
     `(1, 759, 2576, 759, 1, 0)`, order-11 row-permutation automorphism `sigma`, octad 1-design
     `lambda_1(i) = 253` for all `i : Fin 24` and 2-design `lambda_2(i, j) = 77` for all `i != j`),
     evaluating the classical Conway-Sloane 3-shape formulas to `196,560`, `alpha = 967680 = 3 * 322560`
     (`leech24_conway_sloane_shape_eval_from_golay`; explicit 196,560-vector enumeration and moment
     summation live in `verify_lattice_isotropy.py`).
-/

namespace LatticeIsotropy

/-! ## Section 1: Universal All-`n` Non-Degenerate Fourth-Moment Balance <-> Zener Condition (`A = 1`) -/

/-- Non-degenerate scalar moment-balance equation (a necessary condition, not a construction) for a
    nonempty finite spherical shell `S ⊂ R^n` of cardinality `S_card > 0`, squared radius `R2 > 0`,
    and positive mixed fourth moment `beta > 0` whose fourth moments are uniform (`alpha`, `beta`):
    expanding `sum_{v in S} ||v||^4 = S_card * R2^2` gives `n * alpha + n * (n - 1) * beta = S_card * R2^2`.
    Requiring `0 < S_card`, `0 < R2`, and `0 < beta` excludes degenerate `alpha = beta = 0` tuples.
    The explicit finite-vector-list bridge connecting the full moment tensor `hM` to the directional
    quartic form `sum_{v in S} <v, u>^4` is `shell_quartic_sum` below. -/
def FourthMomentBalance (n S_card R2 alpha beta : Nat) : Prop :=
  1 ≤ n ∧ 0 < S_card ∧ 0 < R2 ∧ 0 < beta ∧
  n * alpha + n * (n - 1) * beta = S_card * R2 * R2

/-- Cleared numerator `2 * beta` of the Cauchy-Born Zener anisotropy ratio `A = 2 * beta / (alpha - beta)`. -/
def zenerNum (beta : Nat) : Nat := 2 * beta

/-- Cleared denominator `alpha - beta` of the Cauchy-Born Zener anisotropy ratio `A = 2 * beta / (alpha - beta)`. -/
def zenerDen (alpha beta : Nat) : Nat := alpha - beta

/-- Universal all-`n` equivalence between the scalar balance condition `alpha = 3 * beta`
    and the spherical 4-design moment proportions (`pi^{n/2}` cancels identically) for any
    non-degenerate `FourthMomentBalance` tuple. -/
theorem zener_balance_iff_moment_proportions (n S_card R2 alpha beta : Nat)
    (h_sym : FourthMomentBalance n S_card R2 alpha beta) :
    (alpha = 3 * beta) ↔
      (n * (n + 2) * alpha = 3 * (S_card * R2 * R2) ∧
       n * (n + 2) * beta  = S_card * R2 * R2) := by
  rcases h_sym with ⟨hn, _, _, _, hbal⟩
  have hn_sub : n * (n - 1) + n * 3 = n * (n + 2) := by
    have h1 : n - 1 + 3 = n + 2 := by omega
    rw [← Nat.mul_add, h1]
  constructor
  · intro ha
    have hbeta : n * (n + 2) * beta = S_card * R2 * R2 := by
      calc n * (n + 2) * beta
          = (n * (n - 1) + n * 3) * beta := by rw [hn_sub]
        _ = n * (n - 1) * beta + n * 3 * beta := Nat.add_mul _ _ _
        _ = n * (3 * beta) + n * (n - 1) * beta := by rw [Nat.mul_assoc n 3 beta, Nat.add_comm]
        _ = n * alpha + n * (n - 1) * beta := by rw [ha]
        _ = S_card * R2 * R2 := hbal
    refine ⟨?_, hbeta⟩
    calc n * (n + 2) * alpha
        = n * (n + 2) * (3 * beta) := by rw [ha]
      _ = 3 * (n * (n + 2) * beta) := by ac_rfl
      _ = 3 * (S_card * R2 * R2) := by rw [hbeta]
  · rintro ⟨hA, hB⟩
    have hmul : n * (n + 2) * alpha = n * (n + 2) * (3 * beta) := by
      calc n * (n + 2) * alpha = 3 * (S_card * R2 * R2) := hA
        _ = 3 * (n * (n + 2) * beta) := by rw [hB]
        _ = n * (n + 2) * (3 * beta) := by ac_rfl
    have hpos : 0 < n * (n + 2) := Nat.mul_pos (by omega) (by omega)
    exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Non-degenerate cleared-denominator Cauchy-Born Zener condition: when `0 < beta` and `beta <= alpha`,
    `zenerNum beta = zenerDen alpha beta` with positive denominator `0 < zenerDen alpha beta`
    (i.e. `A = 2 * beta / (alpha - beta) = 1`, excluding `0/0`) holds iff `alpha = 3 * beta`. -/
theorem cauchy_born_zener_eq_one_iff (alpha beta : Nat) (hpos : 0 < beta) (h : beta ≤ alpha) :
    (zenerNum beta = zenerDen alpha beta ∧ 0 < zenerDen alpha beta) ↔ alpha = 3 * beta := by
  unfold zenerNum zenerDen
  constructor
  · rintro ⟨h1, _⟩; omega
  · intro h1; exact ⟨by omega, by omega⟩

/-- Shear-modulus Zener identity: along `<110>` (cleared by `sqrt(2)`),
    `4 * ((v_0 + v_1)/sqrt(2))^2 * ((v_0 - v_1)/sqrt(2))^2 = (v_0^2 - v_1^2)^2 = v_0^4 + v_1^4 - 2*v_0^2*v_1^2`,
    so summing over a `B_n`-symmetric shell gives `C'_{1212} = (alpha - beta) / 2` vs `C_{1212} = beta`. -/
theorem shear_45deg_algebraic_identity (v0 v1 : Int) :
    ((v0 + v1) * (v0 - v1)) * ((v0 + v1) * (v0 - v1)) =
      (v0 * v0) * (v0 * v0) + (v1 * v1) * (v1 * v1) - 2 * ((v0 * v0) * (v1 * v1)) := by
  have hd : (v0 + v1) * (v0 - v1) = v0 * v0 - v1 * v1 := by
    simp only [Int.add_mul, Int.mul_sub, Int.mul_comm v1 v0]; omega
  rw [hd]
  simp only [Int.sub_mul, Int.mul_sub]
  have e : (v1 * v1) * (v0 * v0) = (v0 * v0) * (v1 * v1) := by ac_rfl
  rw [e]; omega

/-! ## Section 2: Universal All-`n` Directional Quartic Elasticity Tensor Isotropy -/

/-- Sum over `i = 0 .. m - 1` of an `Int`-valued function. -/
def sumFinInt : (m : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFinInt k f + f k

def sumSq (n : Nat) (u : Nat → Int) : Int :=
  sumFinInt n (fun i => u i * u i)

def sumFourth (n : Nat) (u : Nat → Int) : Int :=
  sumFinInt n (fun i => (u i * u i) * (u i * u i))

def sumOffDiagSqSq (n : Nat) (u : Nat → Int) : Int :=
  sumFinInt n (fun i => sumFinInt n (fun j => if i = j then 0 else (u i * u i) * (u j * u j)))

private theorem sumFinInt_add (m : Nat) (f g : Nat → Int) :
    sumFinInt m (fun i => f i + g i) = sumFinInt m f + sumFinInt m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih]; omega

private theorem sumFinInt_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumFinInt m (fun i => c * f i) = c * sumFinInt m f := by
  induction m with
  | zero => simp [sumFinInt]
  | succ k ih => simp only [sumFinInt, ih, Int.mul_add]

private theorem sumFinInt_mul_right (m : Nat) (c : Int) (f : Nat → Int) :
    sumFinInt m (fun i => f i * c) = sumFinInt m f * c := by
  induction m with
  | zero => simp [sumFinInt]
  | succ k ih => simp only [sumFinInt, ih, Int.add_mul]

private theorem sumFinInt_congr {m : Nat} {f g : Nat → Int} (h : ∀ i, i < m → f i = g i) :
    sumFinInt m f = sumFinInt m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- Exact polynomial identity `(sum_{i<n} u_i^2)^2 = sum_{i<n} u_i^4 + sum_{i!=j<n} u_i^2 u_j^2`. -/
theorem sumSq_sq_eq (n : Nat) (u : Nat → Int) :
    sumSq n u * sumSq n u = sumFourth n u + sumOffDiagSqSq n u := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumSq, sumFourth, sumOffDiagSqSq, sumFinInt]
    -- Expand (S + uk^2)^2 = S^2 + 2 * uk^2 * S + uk^4
    have hL : (sumFinInt k (fun i => u i * u i) + u k * u k) *
              (sumFinInt k (fun i => u i * u i) + u k * u k) =
        sumFinInt k (fun i => u i * u i) * sumFinInt k (fun i => u i * u i) +
        (u k * u k) * (u k * u k) +
        sumFinInt k (fun i => (u i * u i) * (u k * u k)) +
        sumFinInt k (fun j => (u k * u k) * (u j * u j)) := by
      rw [sumFinInt_mul_right, sumFinInt_mul_left]
      simp only [Int.add_mul, Int.mul_add, Int.mul_comm (u k * u k) (sumFinInt k _)]
      omega
    -- Rewrite the inner sum in sumOffDiagSqSq (k+1)
    have h1 : sumFinInt k (fun i =>
        sumFinInt k (fun j => if i = j then 0 else u i * u i * (u j * u j)) +
        (if i = k then 0 else u i * u i * (u k * u k))) =
      sumFinInt k (fun i => sumFinInt k (fun j => if i = j then 0 else u i * u i * (u j * u j))) +
      sumFinInt k (fun i => u i * u i * (u k * u k)) := by
      rw [sumFinInt_add]
      congr 1
      apply sumFinInt_congr
      intro i hi
      have hne : i ≠ k := by omega
      simp [hne]
    have h2 : sumFinInt k (fun j => if k = j then 0 else u k * u k * (u j * u j)) =
        sumFinInt k (fun j => u k * u k * (u j * u j)) := by
      apply sumFinInt_congr
      intro j hj
      have hne : k ≠ j := by omega
      simp [hne]
    rw [hL, h1, h2]
    simp only [ite_true, Int.add_zero]
    change sumSq k u * sumSq k u + (u k * u k) * (u k * u k) +
        sumFinInt k (fun i => u i * u i * (u k * u k)) +
        sumFinInt k (fun j => u k * u k * (u j * u j)) =
      sumFourth k u + (u k * u k) * (u k * u k) +
        (sumOffDiagSqSq k u + sumFinInt k (fun i => u i * u i * (u k * u k)) +
         sumFinInt k (fun j => u k * u k * (u j * u j)))
    rw [ih]; omega

/-- Closed-form hypercubic quartic polynomial `Q_{alpha,beta}(u)` for parameters `(alpha, beta)`;
    equals the actual finite-shell sum `sum_{v in S} <v, u>^4` whenever `S` discharges the full
    fourth-moment tensor hypothesis `hM` in `shell_quartic_sum` below. -/
def elasticQuartic (n : Nat) (alpha beta : Int) (u : Nat → Int) : Int :=
  alpha * sumFourth n u + 3 * beta * sumOffDiagSqSq n u

/-- Universal all-`n` anisotropy decomposition of the fourth-rank elasticity tensor:
    `C(u) = 3 * beta * ||u||^4 + (alpha - 3 * beta) * sum_i u_i^4`. -/
theorem elastic_quartic_decomposition (n : Nat) (alpha beta : Int) (u : Nat → Int) :
    elasticQuartic n alpha beta u =
      3 * beta * (sumSq n u * sumSq n u) + (alpha - 3 * beta) * sumFourth n u := by
  unfold elasticQuartic
  rw [sumSq_sq_eq n u, Int.mul_add, Int.sub_mul]
  omega

/-- Exact rotational isotropy for ALL `n` and ALL directions `u` whenever `alpha = 3 * beta`. -/
theorem elastic_quartic_isotropic_of_four_design (n : Nat) (alpha beta : Int)
    (hiso : alpha = 3 * beta) (u : Nat → Int) :
    elasticQuartic n alpha beta u = 3 * beta * (sumSq n u * sumSq n u) := by
  rw [elastic_quartic_decomposition, hiso]
  simp

/-- Strict anisotropy witness when `alpha != 3 * beta` and `n >= 2`:
    comparing `<110>` direction `e_0 + e_1` (`||u||^2 = 2`) against `<100>` direction `e_0` (`||u||^2 = 1`)
    gives `C(e_0 + e_1) - 4 * C(e_0) = -2 * (alpha - 3 * beta) != 0`. -/
theorem elastic_quartic_anisotropic_witness (n : Nat) (hn : 2 ≤ n) (alpha beta : Int)
    (hane : alpha ≠ 3 * beta) :
    let e100 : Nat → Int := fun i => if i = 0 then 1 else 0
    let e110 : Nat → Int := fun i => if i = 0 ∨ i = 1 then 1 else 0
    sumSq n e100 = 1 ∧ sumSq n e110 = 2 ∧
    elasticQuartic n alpha beta e110 ≠ 4 * elasticQuartic n alpha beta e100 := by
  intro e100 e110
  have hzero_tail : ∀ (m : Nat) (f : Nat → Int), (∀ i, 2 ≤ i → f i = 0) → 2 ≤ m →
      sumFinInt m f = f 0 + f 1 := by
    intro m f hf hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk; simp [sumFinInt]
      · simp only [sumFinInt, ih (by omega), hf k (by omega), Int.add_zero]
  have hs100 : sumSq n e100 = 1 := by
    unfold sumSq; rw [hzero_tail n _ (fun i hi => by simp [e100, show i ≠ 0 by omega]) hn]
    simp [e100]
  have hf100 : sumFourth n e100 = 1 := by
    unfold sumFourth; rw [hzero_tail n _ (fun i hi => by simp [e100, show i ≠ 0 by omega]) hn]
    simp [e100]
  have hs110 : sumSq n e110 = 2 := by
    unfold sumSq; rw [hzero_tail n _ (fun i hi => by simp [e110, show i ≠ 0 by omega, show i ≠ 1 by omega]) hn]
    simp [e110]
  have hf110 : sumFourth n e110 = 2 := by
    unfold sumFourth; rw [hzero_tail n _ (fun i hi => by simp [e110, show i ≠ 0 by omega, show i ≠ 1 by omega]) hn]
    simp [e110]
  refine ⟨hs100, hs110, ?_⟩
  rw [elastic_quartic_decomposition, elastic_quartic_decomposition, hs100, hf100, hs110, hf110]
  omega

/-! ## Section 2b: Explicit Finite-Shell Quartic Sum Theorem

For an explicit finite list `S` of integer vectors (each given as a `List Int`, zero-padded to `n`
coordinates), suppose its fourth-moment tensor `sum_{v in S} v_i v_j v_k v_l` equals the
hyperoctahedral form `isoMoment4 alpha beta`, i.e. `alpha` when `i = j = k = l`, `beta` when the
indices form two distinct equal pairs, and `0` for every index pattern with an odd multiplicity.
Then for EVERY direction `u`:
  `sum_{v in S} <v, u>^4 = 3 * beta * ||u||^4 + (alpha - 3 * beta) * sum_i u_i^4 = elasticQuartic n alpha beta u`. -/

/-- Sum of an `Int`-valued function over a finite list. -/
def listSumInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + listSumInt f xs

/-- Coordinate `i` of a vector given as a list (zero-padded). -/
def vcoord (v : List Int) (i : Nat) : Int := v.getD i 0

/-- `<v, u> = sum_{i < n} v_i * u_i`. -/
def dotN (n : Nat) (v : List Int) (u : Nat → Int) : Int :=
  sumFinInt n (fun i => vcoord v i * u i)

/-- Kronecker delta. -/
def kron (i j : Nat) : Int := if i = j then 1 else 0

/-- Hyperoctahedral fourth-moment tensor with parameters `alpha, beta`. -/
def isoMoment4 (alpha beta : Int) (i j k l : Nat) : Int :=
  beta * (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) +
  (alpha - 3 * beta) * (kron i j * kron j k * kron k l)

/-- Fourth-moment tensor `sum_{v in S} v_i v_j v_k v_l` of an explicit finite list of vectors. -/
def shellMoment4 (S : List (List Int)) (i j k l : Nat) : Int :=
  listSumInt (fun v => vcoord v i * vcoord v j * vcoord v k * vcoord v l) S

theorem isoMoment4_iiii (alpha beta : Int) (i : Nat) : isoMoment4 alpha beta i i i i = alpha := by
  simp only [isoMoment4, kron, ite_true]; omega

theorem isoMoment4_iijj (alpha beta : Int) (i j : Nat) (h : i ≠ j) :
    isoMoment4 alpha beta i i j j = beta := by
  simp only [isoMoment4, kron, ite_true, h, ite_false]; omega

theorem isoMoment4_iiij (alpha beta : Int) (i j : Nat) (h : i ≠ j) :
    isoMoment4 alpha beta i i i j = 0 := by
  simp only [isoMoment4, kron, ite_true, h, ite_false]; omega

theorem isoMoment4_distinct (alpha beta : Int) (i j k l : Nat)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    isoMoment4 alpha beta i j k l = 0 := by
  simp only [isoMoment4, kron, hij, hik, hil, hjk, hjl, hkl, ite_false]; omega

private theorem sumFinInt_zero (m : Nat) : sumFinInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih]; rfl

private theorem sumFinInt_kron (m p : Nat) (f : Nat → Int) :
    sumFinInt m (fun l => kron p l * f l) = if p < m then f p else 0 := by
  induction m with
  | zero => simp [sumFinInt]
  | succ k ih =>
    rw [sumFinInt, ih]
    by_cases hpk : p = k
    · subst hpk; simp [kron]
    · have hk0 : kron p k = 0 := by simp [kron, hpk]
      rw [hk0, Int.zero_mul, Int.add_zero]
      by_cases hlt : p < k
      · have h2 : p < k + 1 := by omega
        simp [hlt, h2]
      · have h2 : ¬ p < k + 1 := by omega
        simp [hlt, h2]

private theorem listSumInt_mul_left {α : Type} (c : Int) (f : α → Int) (L : List α) :
    listSumInt (fun v => c * f v) L = c * listSumInt f L := by
  induction L with
  | nil => simp [listSumInt]
  | cons x xs ih => simp only [listSumInt, ih, Int.mul_add]

private theorem listSumInt_sumFinInt {α : Type} (m : Nat) (F : α → Nat → Int) (L : List α) :
    listSumInt (fun v => sumFinInt m (fun i => F v i)) L =
      sumFinInt m (fun i => listSumInt (fun v => F v i) L) := by
  induction L with
  | nil => simp only [listSumInt]; exact (sumFinInt_zero m).symm
  | cons x xs ih =>
    simp only [listSumInt, ih]
    exact (sumFinInt_add m (fun i => F x i) (fun i => listSumInt (fun v => F v i) xs)).symm

private theorem pull_dot (n : Nat) (v : List Int) (u : Nat → Int) (c : Int) :
    sumFinInt n (fun l => u l * (c * vcoord v l)) = c * dotN n v u := by
  have e : (fun l => u l * (c * vcoord v l)) = (fun l => c * (vcoord v l * u l)) := by
    funext l; ac_rfl
  rw [e, sumFinInt_mul_left]; rfl

/-- Per-vector expansion of `<v, u>^4` as a 4-fold sum over coordinate indices. -/
private theorem dot_pow4_expand (n : Nat) (v : List Int) (u : Nat → Int) :
    dotN n v u * dotN n v u * dotN n v u * dotN n v u =
      sumFinInt n (fun i => u i * sumFinInt n (fun j => u j * sumFinInt n (fun k => u k *
        sumFinInt n (fun l => u l * (vcoord v i * vcoord v j * vcoord v k * vcoord v l))))) := by
  simp only [pull_dot]
  have e3 : ∀ i j, (fun k => u k * (vcoord v i * vcoord v j * vcoord v k * dotN n v u)) =
      (fun k => u k * ((vcoord v i * vcoord v j * dotN n v u) * vcoord v k)) := by
    intro i j; funext k; ac_rfl
  simp only [e3, pull_dot]
  have e2 : ∀ i, (fun j => u j * (vcoord v i * vcoord v j * dotN n v u * dotN n v u)) =
      (fun j => u j * ((vcoord v i * dotN n v u * dotN n v u) * vcoord v j)) := by
    intro i; funext j; ac_rfl
  simp only [e2, pull_dot]
  have e1 : (fun i => u i * (vcoord v i * dotN n v u * dotN n v u * dotN n v u)) =
      (fun i => u i * ((dotN n v u * dotN n v u * dotN n v u) * vcoord v i)) := by
    funext i; ac_rfl
  rw [e1, pull_dot]

private theorem iso_level_l (n : Nat) (u : Nat → Int) (alpha beta : Int) (i j k : Nat)
    (hi : i < n) (hj : j < n) (hk : k < n) :
    sumFinInt n (fun l => u l * isoMoment4 alpha beta i j k l) =
      (beta * kron i j + (alpha - 3 * beta) * (kron i j * kron j k)) * u k +
      beta * kron i k * u j + beta * kron j k * u i := by
  have e : (fun l => u l * isoMoment4 alpha beta i j k l) = (fun l =>
      kron k l * ((beta * kron i j + (alpha - 3 * beta) * (kron i j * kron j k)) * u l) +
      kron j l * (beta * kron i k * u l) + kron i l * (beta * kron j k * u l)) := by
    funext l; simp only [isoMoment4, Int.mul_add, Int.add_mul]; ac_rfl
  rw [e, sumFinInt_add, sumFinInt_add, sumFinInt_kron, sumFinInt_kron, sumFinInt_kron]
  simp only [hi, hj, hk, ite_true]

private theorem iso_level_k (n : Nat) (u : Nat → Int) (alpha beta : Int) (i j : Nat)
    (hi : i < n) (hj : j < n) :
    sumFinInt n (fun k => u k * ((beta * kron i j + (alpha - 3 * beta) * (kron i j * kron j k)) * u k +
      beta * kron i k * u j + beta * kron j k * u i)) =
      beta * kron i j * sumSq n u + (alpha - 3 * beta) * kron i j * (u j * u j) +
      beta * u j * u i + beta * u i * u j := by
  have e : (fun k => u k * ((beta * kron i j + (alpha - 3 * beta) * (kron i j * kron j k)) * u k +
      beta * kron i k * u j + beta * kron j k * u i)) = (fun k =>
      beta * kron i j * (u k * u k) + kron j k * ((alpha - 3 * beta) * kron i j * (u k * u k)) +
      kron i k * (beta * u j * u k) + kron j k * (beta * u i * u k)) := by
    funext k; simp only [Int.mul_add, Int.add_mul]; ac_rfl
  rw [e, sumFinInt_add, sumFinInt_add, sumFinInt_add, sumFinInt_mul_left, sumFinInt_kron,
      sumFinInt_kron, sumFinInt_kron]
  simp only [hi, hj, ite_true]
  rfl

private theorem iso_level_j (n : Nat) (u : Nat → Int) (alpha beta : Int) (i : Nat) (hi : i < n) :
    sumFinInt n (fun j => u j * (beta * kron i j * sumSq n u + (alpha - 3 * beta) * kron i j * (u j * u j) +
      beta * u j * u i + beta * u i * u j)) =
      beta * sumSq n u * u i + (alpha - 3 * beta) * (u i * (u i * u i)) +
      (beta * u i + beta * u i) * sumSq n u := by
  have e : (fun j => u j * (beta * kron i j * sumSq n u + (alpha - 3 * beta) * kron i j * (u j * u j) +
      beta * u j * u i + beta * u i * u j)) = (fun j =>
      kron i j * (beta * sumSq n u * u j) + kron i j * ((alpha - 3 * beta) * (u j * (u j * u j))) +
      (beta * u i + beta * u i) * (u j * u j)) := by
    funext j; simp only [Int.mul_add, Int.add_mul]; ac_rfl
  rw [e, sumFinInt_add, sumFinInt_add, sumFinInt_kron, sumFinInt_kron, sumFinInt_mul_left]
  simp only [hi, ite_true]
  rfl

private theorem iso_level_i (n : Nat) (u : Nat → Int) (alpha beta : Int) :
    sumFinInt n (fun i => u i * (beta * sumSq n u * u i + (alpha - 3 * beta) * (u i * (u i * u i)) +
      (beta * u i + beta * u i) * sumSq n u)) =
      3 * beta * (sumSq n u * sumSq n u) + (alpha - 3 * beta) * sumFourth n u := by
  have e : (fun i => u i * (beta * sumSq n u * u i + (alpha - 3 * beta) * (u i * (u i * u i)) +
      (beta * u i + beta * u i) * sumSq n u)) = (fun i =>
      (beta * sumSq n u + beta * sumSq n u + beta * sumSq n u) * (u i * u i) +
      (alpha - 3 * beta) * ((u i * u i) * (u i * u i))) := by
    funext i; simp only [Int.mul_add, Int.add_mul]; ac_rfl
  rw [e, sumFinInt_add, sumFinInt_mul_left, sumFinInt_mul_left]
  have e2 : (beta * sumSq n u + beta * sumSq n u + beta * sumSq n u) * sumFinInt n (fun i => u i * u i) =
      3 * beta * (sumSq n u * sumSq n u) := by
    have h3 : 3 * beta * (sumSq n u * sumSq n u) = 3 * (beta * sumSq n u * sumSq n u) := by
      ac_rfl
    rw [h3, Int.add_mul, Int.add_mul]
    change beta * sumSq n u * sumSq n u + beta * sumSq n u * sumSq n u + beta * sumSq n u * sumSq n u =
      3 * (beta * sumSq n u * sumSq n u)
    omega
  rw [e2]; rfl

/-- **Explicit finite-shell quartic sum theorem.** For an explicit finite list `S` of integer vectors
    whose fourth-moment tensor (over indices `< n`) equals `isoMoment4 alpha beta`, and for EVERY
    direction `u : Nat → Int`:
      `sum_{v in S} <v, u>^4 = 3 * beta * ||u||^4 + (alpha - 3 * beta) * sum_i u_i^4`. -/
theorem shell_quartic_sum (n : Nat) (S : List (List Int)) (alpha beta : Int)
    (hM : ∀ i j k l, i < n → j < n → k < n → l < n →
      shellMoment4 S i j k l = isoMoment4 alpha beta i j k l)
    (u : Nat → Int) :
    listSumInt (fun v => dotN n v u * dotN n v u * dotN n v u * dotN n v u) S =
      3 * beta * (sumSq n u * sumSq n u) + (alpha - 3 * beta) * sumFourth n u := by
  simp only [dot_pow4_expand, listSumInt_sumFinInt, listSumInt_mul_left]
  have hsub : sumFinInt n (fun i => u i * sumFinInt n (fun j => u j * sumFinInt n (fun k => u k *
        sumFinInt n (fun l => u l * listSumInt (fun v => vcoord v i * vcoord v j * vcoord v k * vcoord v l) S)))) =
      sumFinInt n (fun i => u i * sumFinInt n (fun j => u j * sumFinInt n (fun k => u k *
        ((beta * kron i j + (alpha - 3 * beta) * (kron i j * kron j k)) * u k +
          beta * kron i k * u j + beta * kron j k * u i)))) := by
    apply sumFinInt_congr; intro i hi; congr 1
    apply sumFinInt_congr; intro j hj; congr 1
    apply sumFinInt_congr; intro k hk; congr 1
    rw [← iso_level_l n u alpha beta i j k hi hj hk]
    apply sumFinInt_congr; intro l hl
    rw [← hM i j k l hi hj hk hl]; rfl
  rw [hsub]
  have hk : sumFinInt n (fun i => u i * sumFinInt n (fun j => u j * sumFinInt n (fun k => u k *
        ((beta * kron i j + (alpha - 3 * beta) * (kron i j * kron j k)) * u k +
          beta * kron i k * u j + beta * kron j k * u i)))) =
      sumFinInt n (fun i => u i * (beta * sumSq n u * u i + (alpha - 3 * beta) * (u i * (u i * u i)) +
        (beta * u i + beta * u i) * sumSq n u)) := by
    apply sumFinInt_congr; intro i hi; congr 1
    rw [← iso_level_j n u alpha beta i hi]
    apply sumFinInt_congr; intro j hj; congr 1
    exact iso_level_k n u alpha beta i j hi hj
  rw [hk, iso_level_i]

/-- The explicit finite-shell sum equals the closed-form quartic `elasticQuartic`. -/
theorem shell_quartic_sum_eq_elasticQuartic (n : Nat) (S : List (List Int)) (alpha beta : Int)
    (hM : ∀ i j k l, i < n → j < n → k < n → l < n →
      shellMoment4 S i j k l = isoMoment4 alpha beta i j k l)
    (u : Nat → Int) :
    listSumInt (fun v => dotN n v u * dotN n v u * dotN n v u * dotN n v u) S = elasticQuartic n alpha beta u := by
  rw [shell_quartic_sum n S alpha beta hM u, elastic_quartic_decomposition]

/-- Odd-degree vanishing helper: if negating every summand leaves a finite integer sum unchanged,
    the sum is `0` (used for degrees 1 and 3 on centrally symmetric shells `S = -S`). -/
theorem listSumInt_eq_zero_of_neg_self {α : Type} (f : α → Int) (L : List α)
    (h : listSumInt (fun v => -f v) L = listSumInt f L) : listSumInt f L = 0 := by
  have hneg : ∀ M : List α, listSumInt (fun v => -f v) M = -listSumInt f M := by
    intro M; induction M with
    | nil => rfl
    | cons x xs ih => simp only [listSumInt, ih]; omega
  rw [hneg] at h; omega

private theorem listSumInt_append {α : Type} (f : α → Int) (A B : List α) :
    listSumInt f (A ++ B) = listSumInt f A + listSumInt f B := by
  induction A with
  | nil => simp [listSumInt]
  | cons x xs ih => simp only [List.cons_append, listSumInt, ih]; omega

private theorem listSumInt_flatMap {α β : Type} (f : β → Int) (g : α → List β) (L : List α) :
    listSumInt f (L.flatMap g) = listSumInt (fun x => listSumInt f (g x)) L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, listSumInt_append, listSumInt, ih]

private theorem listSumInt_range (m : Nat) (f : Nat → Int) :
    listSumInt f (List.range m) = sumFinInt m f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, listSumInt_append, ih]
    simp only [listSumInt, sumFinInt, Int.add_zero]

private theorem listSumInt_congr {α : Type} {f g : α → Int} {L : List α}
    (h : ∀ x ∈ L, f x = g x) : listSumInt f L = listSumInt g L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSumInt]
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSumInt_map {α β : Type} (f : β → Int) (g : α → β) (L : List α) :
    listSumInt f (L.map g) = listSumInt (fun x => f (g x)) L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSumInt, ih]

/-- Explicit `D_n` root list `{±e_a ± e_b : a < b < n}` as integer coordinate lists. -/
def dnRootList (n : Nat) : List (List Int) :=
  (List.range n).flatMap fun b => (List.range b).flatMap fun a =>
    ([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
      (List.range n).map fun t => if t = a then sa else if t = b then sb else 0

private theorem vcoord_dnVec (n a b t : Nat) (sa sb : Int) (hab : a ≠ b) (ht : t < n) :
    vcoord ((List.range n).map fun r => if r = a then sa else if r = b then sb else 0) t =
      (if t = a then sa else 0) + (if t = b then sb else 0) := by
  unfold vcoord
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  simp only [Option.map_some, Option.getD_some]
  by_cases hta : t = a
  · subst hta; simp [hab]
  · by_cases htb : t = b
    · subst htb; simp [hta]
    · simp [hta, htb]

private theorem dotN_dnVec (n a b : Nat) (sa sb : Int) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (u : Nat → Int) :
    dotN n ((List.range n).map fun r => if r = a then sa else if r = b then sb else 0) u =
      sa * u a + sb * u b := by
  unfold dotN
  have h1 : sumFinInt n (fun i =>
      vcoord ((List.range n).map fun r => if r = a then sa else if r = b then sb else 0) i * u i) =
      sumFinInt n (fun i => (if i = a then sa * u i else 0) + (if i = b then sb * u i else 0)) := by
    apply sumFinInt_congr
    intro i hi
    rw [vcoord_dnVec n a b i sa sb hab hi, Int.add_mul]
    by_cases hia : i = a
    · subst hia; simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]
  rw [h1, sumFinInt_add]
  have hdelta : ∀ (p : Nat) (c : Int), p < n →
      sumFinInt n (fun i => if i = p then c * u i else 0) = c * u p := by
    intro p c hp
    have hkeq : (fun i => if i = p then c * u i else 0) = (fun i => kron p i * (c * u i)) := by
      funext i; unfold kron
      by_cases hip : i = p
      · subst hip; simp
      · have hpi : p ≠ i := Ne.symm hip; simp [hip, hpi]
    rw [hkeq, sumFinInt_kron]
    simp [hp]
  rw [hdelta a sa ha, hdelta b sb hb]

/-- Degrees 1, 2, and 3 on the explicit `D_n` root list for ALL `n`:
    degrees 1 and 3 vanish identically (signed symmetry) and degree 2 is isotropic (`4*(n-1)*||u||^2`). -/
theorem dn_degrees_1_2_3 (n : Nat) (u : Nat → Int) :
    listSumInt (fun v => dotN n v u) (dnRootList n) = 0 ∧
    listSumInt (fun v => dotN n v u * dotN n v u) (dnRootList n) = 4 * ((n : Int) - 1) * sumSq n u ∧
    listSumInt (fun v => dotN n v u * dotN n v u * dotN n v u) (dnRootList n) = 0 := by
  have h1_pair : ∀ b, b < n → ∀ a, a < b →
      listSumInt (fun v => dotN n v u)
        (([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
          (List.range n).map fun t => if t = a then sa else if t = b then sb else 0) = 0 := by
    intro b hb a ha
    have hab : a ≠ b := by omega
    have han : a < n := by omega
    simp only [listSumInt_map, listSumInt, dotN_dnVec n a b _ _ han hb hab u]
    omega
  have h3_pair : ∀ b, b < n → ∀ a, a < b →
      listSumInt (fun v => dotN n v u * dotN n v u * dotN n v u)
        (([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
          (List.range n).map fun t => if t = a then sa else if t = b then sb else 0) = 0 := by
    intro b hb a ha
    have hab : a ≠ b := by omega
    have han : a < n := by omega
    simp only [listSumInt_map, listSumInt, dotN_dnVec n a b _ _ han hb hab u,
               Int.one_mul, Int.neg_mul]
    have hcube : ∀ x y : Int,
        (x + y) * (x + y) * (x + y) + (x + -y) * (x + -y) * (x + -y) +
        (-x + y) * (-x + y) * (-x + y) + (-x + -y) * (-x + -y) * (-x + -y) = 0 := by
      intro x y
      have e1 : -x + -y = -(x + y) := by omega
      have e2 : -x + y = -(x + -y) := by omega
      rw [e1, e2]
      have hneg3 : ∀ z : Int, (-z) * (-z) * (-z) = -(z * z * z) := by
        intro z; simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [hneg3, hneg3]; omega
    have := hcube (u a) (u b); omega
  have h2_pair : ∀ b, b < n → ∀ a, a < b →
      listSumInt (fun v => dotN n v u * dotN n v u)
        (([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
          (List.range n).map fun t => if t = a then sa else if t = b then sb else 0) =
        4 * (u a * u a + u b * u b) := by
    intro b hb a ha
    have hab : a ≠ b := by omega
    have han : a < n := by omega
    simp only [listSumInt_map, listSumInt, dotN_dnVec n a b _ _ han hb hab u,
               Int.one_mul, Int.neg_mul]
    have hsq : ∀ x y : Int,
        (x + y) * (x + y) + (x + -y) * (x + -y) +
        (-x + y) * (-x + y) + (-x + -y) * (-x + -y) = 4 * (x * x + y * y) := by
      intro x y
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_comm y x]
      omega
    have := hsq (u a) (u b); omega
  refine ⟨?_, ?_, ?_⟩
  · unfold dnRootList
    rw [listSumInt_flatMap, listSumInt_range]
    have hz : sumFinInt n (fun b => listSumInt (fun v => dotN n v u)
        ((List.range b).flatMap fun a =>
          ([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
            (List.range n).map fun t => if t = a then sa else if t = b then sb else 0)) =
        sumFinInt n (fun _ => 0) := by
      apply sumFinInt_congr; intro b hb
      rw [listSumInt_flatMap, listSumInt_range]
      rw [sumFinInt_congr (fun a ha => h1_pair b hb a ha), sumFinInt_zero]
    rw [hz, sumFinInt_zero]
  · unfold dnRootList
    rw [listSumInt_flatMap, listSumInt_range]
    have hred : sumFinInt n (fun b => listSumInt (fun v => dotN n v u * dotN n v u)
        ((List.range b).flatMap fun a =>
          ([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
            (List.range n).map fun t => if t = a then sa else if t = b then sb else 0)) =
        sumFinInt n (fun b => sumFinInt b (fun a => 4 * (u a * u a + u b * u b))) := by
      apply sumFinInt_congr; intro b hb
      rw [listSumInt_flatMap, listSumInt_range]
      exact sumFinInt_congr (fun a ha => h2_pair b hb a ha)
    rw [hred]
    have hpair_sum : ∀ m : Nat,
        sumFinInt m (fun b => sumFinInt b (fun a => 4 * (u a * u a + u b * u b))) =
        4 * ((m : Int) - 1) * sumSq m u := by
      intro m; induction m with
      | zero => simp [sumFinInt, sumSq]
      | succ k ih =>
        rw [sumFinInt, ih]
        have hinner : sumFinInt k (fun a => 4 * (u a * u a + u k * u k)) =
            4 * sumSq k u + 4 * (k : Int) * (u k * u k) := by
          have hconst : ∀ t : Nat, sumFinInt t (fun _ => 4 * (u k * u k)) = 4 * (t : Int) * (u k * u k) := by
            intro t; induction t with
            | zero => simp [sumFinInt]
            | succ r ihr =>
              rw [sumFinInt, ihr, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.add_mul]; omega
          have heq : (fun a => 4 * (u a * u a + u k * u k)) =
              (fun a => 4 * (u a * u a) + 4 * (u k * u k)) := by
            funext a; rw [Int.mul_add]
          rw [heq, sumFinInt_add, sumFinInt_mul_left, hconst]
          rfl
        rw [hinner]
        simp only [sumSq, sumFinInt, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
        omega
    exact hpair_sum n
  · unfold dnRootList
    rw [listSumInt_flatMap, listSumInt_range]
    have hz : sumFinInt n (fun b => listSumInt (fun v => dotN n v u * dotN n v u * dotN n v u)
        ((List.range b).flatMap fun a =>
          ([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
            (List.range n).map fun t => if t = a then sa else if t = b then sb else 0)) =
        sumFinInt n (fun _ => 0) := by
      apply sumFinInt_congr; intro b hb
      rw [listSumInt_flatMap, listSumInt_range]
      rw [sumFinInt_congr (fun a ha => h3_pair b hb a ha), sumFinInt_zero]
    rw [hz, sumFinInt_zero]

/-- `D_4` (24 roots): full fourth-moment tensor equals `isoMoment4 12 4` (all 256 index tuples). -/
theorem d4_shell_moments :
    (dnRootList 4).length = 24 ∧
    ∀ i j k l, i < 4 → j < 4 → k < 4 → l < 4 → shellMoment4 (dnRootList 4) i j k l = isoMoment4 12 4 i j k l := by
  have hlen : (dnRootList 4).length = 24 := by decide +kernel
  have hm : ∀ i, i < 4 → ∀ j, j < 4 → ∀ k, k < 4 → ∀ l, l < 4 →
      shellMoment4 (dnRootList 4) i j k l = isoMoment4 12 4 i j k l := by decide +kernel
  exact ⟨hlen, fun i j k l hi hj hk hl => hm i hi j hj k hk l hl⟩

/-- `D_3` (12 roots, FCC): full fourth-moment tensor equals `isoMoment4 8 4` (all 81 index tuples). -/
theorem d3_shell_moments :
    (dnRootList 3).length = 12 ∧
    ∀ i j k l, i < 3 → j < 3 → k < 3 → l < 3 → shellMoment4 (dnRootList 3) i j k l = isoMoment4 8 4 i j k l := by
  have hlen : (dnRootList 3).length = 12 := by decide +kernel
  have hm : ∀ i, i < 3 → ∀ j, j < 3 → ∀ k, k < 3 → ∀ l, l < 3 →
      shellMoment4 (dnRootList 3) i j k l = isoMoment4 8 4 i j k l := by decide +kernel
  exact ⟨hlen, fun i j k l hi hj hk hl => hm i hi j hj k hk l hl⟩

/-- `D_4` explicit finite-shell isotropy: `sum_{v in D_4} <v, u>^4 = 12 * ||u||^4` for EVERY `u`. -/
theorem d4_quartic_isotropic (u : Nat → Int) :
    listSumInt (fun v => dotN 4 v u * dotN 4 v u * dotN 4 v u * dotN 4 v u) (dnRootList 4) =
      12 * (sumSq 4 u * sumSq 4 u) := by
  rw [shell_quartic_sum 4 (dnRootList 4) 12 4 d4_shell_moments.2 u]
  omega

/-- `D_3` explicit finite-shell anisotropy:
    `sum_{v in D_3} <v, u>^4 = 12 * ||u||^4 - 4 * sum_i u_i^4` for EVERY `u`. -/
theorem d3_quartic_anisotropic (u : Nat → Int) :
    listSumInt (fun v => dotN 3 v u * dotN 3 v u * dotN 3 v u * dotN 3 v u) (dnRootList 3) =
      12 * (sumSq 3 u * sumSq 3 u) - 4 * sumFourth 3 u := by
  rw [shell_quartic_sum 3 (dnRootList 3) 8 4 d3_shell_moments.2 u]
  omega

/-! ## Section 3: All-`n` `D_n` Root System Exact Moments (`A(D_n) = 2/(n-2)`, Isotropic iff `n = 4`) -/

/-- Root-pair contribution to 4th moment `(i, j, k, l)` summed over the 4 signed roots `±e_a ± e_b` (`a < b`). -/
def dnPairContrib (a b i j k l : Nat) : Int :=
  let signs : List (Int × Int) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
  let coord (sa sb : Int) (a' b' : Nat) (t : Nat) : Int :=
    (if t = a' then sa else 0) + (if t = b' then sb else 0)
  signs.foldl (fun acc (sa, sb) =>
    acc + coord sa sb a b i * coord sa sb a b j * coord sa sb a b k * coord sa sb a b l) 0

/-- Exact 4th moment tensor `sum_{v in D_n} v_i v_j v_k v_l` summed over all `2*n*(n-1)` roots of `D_n`. -/
def dnMoment4 (n i j k l : Nat) : Int :=
  sumFinInt n (fun b => sumFinInt b (fun a => dnPairContrib a b i j k l))

/-- Exact root count of `D_n`: 4 signs for each unordered pair `0 <= a < b < n`. -/
def dnRootCount (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => dnRootCount k + 4 * k

theorem dn_root_count_exact (n : Nat) : dnRootCount n = 2 * n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dnRootCount, ih]
    cases k with
    | zero => decide
    | succ m =>
      have h1 : (m + 1) - 1 = m := by omega
      have h2 : (m + 1 + 1) - 1 = m + 1 := by omega
      rw [h1, h2]
      have e1 : 2 * (m + 1 + 1) * (m + 1) = 2 * (m + 1) * m + 4 * (m + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega

private theorem dnPairContrib_aaaa (a b i : Nat) (hab : a < b) :
    dnPairContrib a b i i i i = if i = a ∨ i = b then 4 else 0 := by
  have hne : a ≠ b := by omega
  unfold dnPairContrib
  by_cases hia : i = a
  · subst hia; simp [hne]
  · by_cases hib : i = b
    · subst hib; simp [hia]
    · simp [hia, hib]

private theorem dnPairContrib_aabb (a b i j : Nat) (hab : a < b) (hij : i ≠ j) :
    dnPairContrib a b i i j j = if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 4 else 0 := by
  have hne : a ≠ b := by omega
  unfold dnPairContrib
  by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all

/-- Odd multiplicity of an index in `(i, j, k, l)` (at least one index appears 1 or 3 times). -/
def OddMultiplicity4 (i j k l : Nat) : Prop :=
  ¬ ((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k))

private theorem dnPairContrib_odd_zero (a b i j k l : Nat) (hab : a < b)
    (hodd : OddMultiplicity4 i j k l) :
    dnPairContrib a b i j k l = 0 := by
  have hne : a ≠ b := by omega
  unfold dnPairContrib
  by_cases hia : i = a <;> by_cases hib : i = b <;>
  by_cases hja : j = a <;> by_cases hjb : j = b <;>
  by_cases hka : k = a <;> by_cases hkb : k = b <;>
  by_cases hla : l = a <;> by_cases hlb : l = b
  all_goals (try simp_all [OddMultiplicity4])

/-- Universal vanishing of ALL odd 4th moments on `D_n` for ALL `n` and ALL `(i, j, k, l)`! -/
theorem dn_odd_moment_zero (n i j k l : Nat) (hodd : OddMultiplicity4 i j k l) :
    dnMoment4 n i j k l = 0 := by
  unfold dnMoment4
  have hz : ∀ m, sumFinInt m (fun b => sumFinInt b (fun a => dnPairContrib a b i j k l)) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ r ihr =>
      simp only [sumFinInt, ihr, Int.zero_add]
      have hz2 : ∀ t, t ≤ r → sumFinInt t (fun a => dnPairContrib a r i j k l) = 0 := by
        intro t ht; induction t with
        | zero => rfl
        | succ s ihs =>
          simp only [sumFinInt, ihs (by omega), dnPairContrib_odd_zero s r i j k l (by omega) hodd,
                     Int.add_zero]
      exact hz2 r (Nat.le_refl r)
  exact hz n

/-- Exact diagonal 4th moment of `D_n`: `sum_{v in D_n} v_i^4 = 4*(n - 1)` for ALL `n >= 1`, `i < n`. -/
theorem dn_alpha_exact (n i : Nat) (hi : i < n) :
    dnMoment4 n i i i i = 4 * ((n : Int) - 1) := by
  unfold dnMoment4
  -- Sum over b < n of sum over a < b of (if i = a \/ i = b then 4 else 0)
  have hinner : ∀ b, sumFinInt b (fun a => dnPairContrib a b i i i i) =
      if i < b then 4 else if i = b then 4 * (b : Int) else 0 := by
    intro b
    have h1 : sumFinInt b (fun a => dnPairContrib a b i i i i) =
        sumFinInt b (fun a => if i = a ∨ i = b then (4 : Int) else 0) :=
      sumFinInt_congr (fun a ha => dnPairContrib_aaaa a b i ha)
    rw [h1]
    by_cases hib : i = b
    · subst hib
      have hconst : ∀ t, sumFinInt t (fun a => if i = a ∨ i = i then (4 : Int) else 0) = 4 * (t : Int) := by
        intro t; induction t with
        | zero => simp [sumFinInt]
        | succ s ihs =>
          rw [sumFinInt, ihs]
          simp only [or_true, ite_true, Int.natCast_add, Int.natCast_one]
          omega
      rw [hconst i]; simp
    · by_cases hlt : i < b
      · have hstep1 : ∀ t, sumFinInt t (fun a => if i = a ∨ i = b then (4 : Int) else 0) = if i < t then 4 else 0 := by
          intro t; induction t with
          | zero => simp [sumFinInt]
          | succ s ihs =>
            rw [sumFinInt, ihs]
            by_cases his : i = s
            · subst his
              have h1' : ¬ (i < i) := Nat.lt_irrefl i
              have h2' : i < i + 1 := Nat.lt_succ_self i
              simp [h1', h2']
            · by_cases hlt' : i < s
              · have h2' : i < s + 1 := by omega
                simp [his, hib, hlt', h2']
              · have h2' : ¬ (i < s + 1) := by omega
                simp [his, hib, hlt', h2']
        rw [hstep1 b]; simp [hlt]
      · have hstep0 : ∀ t, t ≤ b → sumFinInt t (fun a => if i = a ∨ i = b then (4 : Int) else 0) = 0 := by
          intro t ht; induction t with
          | zero => rfl
          | succ s ihs =>
            rw [sumFinInt, ihs (by omega)]
            have hne : i ≠ s := by omega
            simp [hne, hib]
        rw [hstep0 b (Nat.le_refl b)]; simp [hlt, hib]
  rw [sumFinInt_congr (fun b _ => hinner b)]
  suffices ∀ m, sumFinInt m (fun b => if i < b then (4 : Int) else if i = b then 4 * (b : Int) else 0) =
      if i < m then 4 * ((m : Int) - 1) else 0 by
    rw [this n]; simp [hi]
  intro m
  induction m with
  | zero => simp [sumFinInt]
  | succ k ih =>
    rw [sumFinInt, ih]
    by_cases hik : i < k
    · have h2' : i < k + 1 := by omega
      simp only [hik, h2', ite_true, Int.natCast_add, Int.natCast_one]; omega
    · by_cases hieq : i = k
      · subst hieq
        have h1' : ¬ (i < i) := Nat.lt_irrefl i
        have h2' : i < i + 1 := Nat.lt_succ_self i
        simp only [h1', h2', ite_false, ite_true, Int.natCast_add, Int.natCast_one]; omega
      · have h2' : ¬ (i < k + 1) := by omega
        simp [hik, hieq, h2']

/-- Exact off-diagonal 4th moment of `D_n`: `sum_{v in D_n} v_i^2 v_j^2 = 4` for ALL `i != j < n`. -/
theorem dn_beta_exact (n i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    dnMoment4 n i i j j = 4 := by
  unfold dnMoment4
  -- WLOG let p = min i j, q = max i j (so p < q < n); unique pair (a, b) = (p, q) contributes 4!
  let p := min i j
  let q := max i j
  have hpq : p < q := by dsimp only [p, q]; omega
  have hqn : q < n := by dsimp only [q]; omega
  have hcond : ∀ a b, a < b →
      (((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ↔ (a = p ∧ b = q)) := by
    intro a b hab; dsimp only [p, q]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by omega, by omega⟩
    · rintro ⟨rfl, rfl⟩
      by_cases hlt : i ≤ j
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
  have hinner : ∀ b, sumFinInt b (fun a => dnPairContrib a b i i j j) = if b = q then 4 else 0 := by
    intro b
    have h1 : sumFinInt b (fun a => dnPairContrib a b i i j j) =
        sumFinInt b (fun a => if a = p ∧ b = q then (4 : Int) else 0) := by
      apply sumFinInt_congr
      intro a ha
      rw [dnPairContrib_aabb a b i j ha hij]
      simp only [hcond a b ha]
    rw [h1]
    by_cases hbq : b = q
    · subst hbq
      have hstep : ∀ t, sumFinInt t (fun a => if a = p ∧ q = q then (4 : Int) else 0) = if p < t then 4 else 0 := by
        intro t; induction t with
        | zero => simp [sumFinInt]
        | succ s ihs =>
          rw [sumFinInt, ihs]
          by_cases hsp : s = p
          · subst hsp
            have h1' : ¬ (p < p) := Nat.lt_irrefl p
            have h2' : p < p + 1 := Nat.lt_succ_self p
            simp [h1', h2']
          · by_cases hlt : p < s
            · have h2' : p < s + 1 := by omega
              simp [hsp, hlt, h2']
            · have h2' : ¬ (p < s + 1) := by omega
              simp [hsp, hlt, h2']
      rw [hstep q]; simp [hpq]
    · have hzero : ∀ t, sumFinInt t (fun a => if a = p ∧ b = q then (4 : Int) else 0) = 0 := by
        intro t; induction t with
        | zero => rfl
        | succ s ihs => rw [sumFinInt, ihs]; simp [hbq]
      rw [hzero b]; simp [hbq]
  rw [sumFinInt_congr (fun b _ => hinner b)]
  suffices ∀ m, sumFinInt m (fun b => if b = q then (4 : Int) else 0) = if q < m then 4 else 0 by
    rw [this n]; simp [hqn]
  intro m
  induction m with
  | zero => simp [sumFinInt]
  | succ k ih =>
    rw [sumFinInt, ih]
    by_cases hkq : k = q
    · subst hkq
      have h1' : ¬ (q < q) := Nat.lt_irrefl q
      have h2' : q < q + 1 := Nat.lt_succ_self q
      simp [h1', h2']
    · by_cases hlt : q < k
      · have h2' : q < k + 1 := by omega
        simp [hkq, hlt, h2']
      · have h2' : ¬ (q < k + 1) := by omega
        simp [hkq, hlt, h2']

/-- Fourth moments of the `D_n` root shell as functions of `n` (`alpha(D_n) = 4 * (n - 1)`). -/
def dnAlpha (n : Nat) : Nat := 4 * (n - 1)

/-- Mixed fourth moment of the `D_n` root shell (`beta(D_n) = 4`, independent of `n`). -/
def dnBeta : Nat := 4

/-- Exact closed-form Zener anisotropy of `D_n` for ALL `n >= 3`, tied to the moment tensor `dnMoment4`:
    (1) `dnMoment4 n i i i i = dnAlpha n` and `dnMoment4 n i i j j = dnBeta` (`i != j`);
    (2) the non-degenerate moment-balance identity `FourthMomentBalance` with `|D_n| = 2n(n-1)`, `R^2 = 2`;
    (3) the cleared Zener ratio `A(D_n) = 2 * beta / (alpha - beta) = 2 / (n - 2)`, written without division as
        `(n - 2) * zenerNum dnBeta = 2 * zenerDen (dnAlpha n) dnBeta`;
    (4) isotropy `alpha = 3 * beta` holds IF AND ONLY IF `n = 4`. -/
theorem dn_all_n_zener_and_uniqueness_d4 (n : Nat) (hn : 3 ≤ n) :
    (∀ i, i < n → dnMoment4 n i i i i = (dnAlpha n : Int)) ∧
    (∀ i j, i < n → j < n → i ≠ j → dnMoment4 n i i j j = (dnBeta : Int)) ∧
    FourthMomentBalance n (2 * n * (n - 1)) 2 (dnAlpha n) dnBeta ∧
    (n - 2) * zenerNum dnBeta = 2 * zenerDen (dnAlpha n) dnBeta ∧
    (dnAlpha n = 3 * dnBeta ↔ n = 4) := by
  refine ⟨?_, ?_, ⟨by omega, Nat.mul_pos (by omega) (by omega), by omega, by simp [dnBeta], ?_⟩,
          by simp only [dnAlpha, dnBeta, zenerNum, zenerDen]; omega,
          by simp only [dnAlpha, dnBeta]; constructor <;> (intro h; omega)⟩
  · intro i hi
    rw [dn_alpha_exact n i hi]
    simp only [dnAlpha]
    omega
  · intro i j hi hj hij
    rw [dn_beta_exact n i j hi hj hij]
    rfl
  simp only [dnAlpha, dnBeta]
  have h1 : n * (4 * (n - 1)) + n * (n - 1) * 4 = 8 * (n * (n - 1)) := by
    have e1 : n * (4 * (n - 1)) = 4 * (n * (n - 1)) := by ac_rfl
    have e2 : n * (n - 1) * 4 = 4 * (n * (n - 1)) := by ac_rfl
    rw [e1, e2]; omega
  have h2 : 2 * n * (n - 1) * 2 * 2 = 8 * (n * (n - 1)) := by
    calc 2 * n * (n - 1) * 2 * 2 = (2 * 2 * 2) * (n * (n - 1)) := by ac_rfl
      _ = 8 * (n * (n - 1)) := rfl
  rw [h1, h2]

private theorem dnMoment4_symm_swap23 (n i j k l : Nat) :
    dnMoment4 n i j k l = dnMoment4 n i k j l := by
  unfold dnMoment4
  apply sumFinInt_congr; intro b _
  apply sumFinInt_congr; intro a _
  unfold dnPairContrib
  simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
  have hterm : ∀ x y z w : Int, x * y * z * w = x * z * y * w := by intro x y z w; ac_rfl
  congr 1
  · congr 1
    · congr 1
      · exact hterm _ _ _ _
      · exact hterm _ _ _ _
    · exact hterm _ _ _ _
  · exact hterm _ _ _ _

private theorem dnMoment4_symm_swap24 (n i j k l : Nat) :
    dnMoment4 n i j k l = dnMoment4 n i l k j := by
  unfold dnMoment4
  apply sumFinInt_congr; intro b _
  apply sumFinInt_congr; intro a _
  unfold dnPairContrib
  simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
  have hterm : ∀ x y z w : Int, x * y * z * w = x * w * z * y := by intro x y z w; ac_rfl
  congr 1
  · congr 1
    · congr 1
      · exact hterm _ _ _ _
      · exact hterm _ _ _ _
    · exact hterm _ _ _ _
  · exact hterm _ _ _ _

/-- Exact all-`n` identification of the concrete finite-list moment tensor `shellMoment4 (dnRootList n)`
    with the closed-form pair-sum tensor `dnMoment4 n` for ALL `n` and all indices `< n`. -/
theorem shellMoment4_dnRootList (n i j k l : Nat)
    (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) :
    shellMoment4 (dnRootList n) i j k l = dnMoment4 n i j k l := by
  unfold shellMoment4 dnRootList dnMoment4
  rw [listSumInt_flatMap, listSumInt_range]
  apply sumFinInt_congr; intro b hb
  rw [listSumInt_flatMap, listSumInt_range]
  apply sumFinInt_congr; intro a ha
  have hab : a ≠ b := by omega
  simp only [listSumInt_map, listSumInt, dnPairContrib, List.foldl_cons, List.foldl_nil,
             vcoord_dnVec n a b _ _ _ hab hi, vcoord_dnVec n a b _ _ _ hab hj,
             vcoord_dnVec n a b _ _ _ hab hk, vcoord_dnVec n a b _ _ _ hab hl]
  omega

private theorem list_flatMap_length_const {α β : Type} (g : α → List β) (c : Nat)
    (hc : ∀ x, (g x).length = c) : ∀ L : List α, (L.flatMap g).length = L.length * c
  | [] => by simp
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, hc x, list_flatMap_length_const g c hc xs]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem dnRootList_length (n : Nat) : (dnRootList n).length = dnRootCount n := by
  unfold dnRootList
  have hinner : ∀ b : Nat,
      ((List.range b).flatMap fun a =>
        ([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
          (List.range n).map fun t => if t = a then sa else if t = b then sb else 0).length = 4 * b := by
    intro b
    rw [list_flatMap_length_const _ 4 (fun _ => by simp), List.length_range, Nat.mul_comm]
  have houter : ∀ m : Nat,
      ((List.range m).flatMap fun b => (List.range b).flatMap fun a =>
        ([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Int × Int)).map fun (sa, sb) =>
          (List.range n).map fun t => if t = a then sa else if t = b then sb else 0).length = dnRootCount m := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hinner k, dnRootCount]
  exact houter n

/-- Exact all-`n` concrete `dnRootList n` cardinality and full fourth-moment tensor equality
    `shellMoment4 (dnRootList n) = isoMoment4 (dnAlpha n) dnBeta` for ALL `n >= 3`. -/
theorem dn_shell_moments_all_n (n : Nat) (hn : 3 ≤ n) :
    (dnRootList n).length = 2 * n * (n - 1) ∧
    ∀ i j k l, i < n → j < n → k < n → l < n →
      shellMoment4 (dnRootList n) i j k l = isoMoment4 (dnAlpha n : Int) (dnBeta : Int) i j k l := by
  refine ⟨(dnRootList_length n).trans (dn_root_count_exact n), ?_⟩
  intro i j k l hi hj hk hl
  rw [shellMoment4_dnRootList n i j k l hi hj hk hl]
  have hA := (dn_all_n_zener_and_uniqueness_d4 n hn).1
  have hB := (dn_all_n_zener_and_uniqueness_d4 n hn).2.1
  by_cases h1 : i = j ∧ k = l
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hik : i = k
    · subst hik; rw [hA i hi, isoMoment4_iiii]
    · rw [hB i k hi hk hik, isoMoment4_iijj _ _ i k hik]
  · by_cases h2 : i = k ∧ j = l
    · rcases h2 with ⟨rfl, rfl⟩
      have hij : i ≠ j := fun h => h1 ⟨h, h⟩
      rw [dnMoment4_symm_swap23, hB i j hi hj hij]
      unfold isoMoment4 kron
      simp [hij, Ne.symm hij]
    · by_cases h3 : i = l ∧ j = k
      · rcases h3 with ⟨rfl, rfl⟩
        have hij : i ≠ j := fun h => h1 ⟨h, h.symm⟩
        rw [dnMoment4_symm_swap24, hB i j hi hj hij]
        unfold isoMoment4 kron
        simp [hij, Ne.symm hij]
      · have hodd : OddMultiplicity4 i j k l := by
          unfold OddMultiplicity4; intro h; rcases h with h | h | h
          · exact h1 h
          · exact h2 h
          · exact h3 h
        rw [dn_odd_moment_zero n i j k l hodd]
        unfold isoMoment4 kron
        have hne1 : ¬ (i = j ∧ k = l) := h1
        have hne2 : ¬ (i = k ∧ j = l) := h2
        have hne3 : ¬ (i = l ∧ j = k) := h3
        by_cases hij : i = j <;> by_cases hkl : k = l <;>
        by_cases hik : i = k <;> by_cases hjl : j = l <;>
        by_cases hil : i = l <;> by_cases hjk : j = k <;>
        simp_all

/-- Exact all-`n` directional quartic sum over the concrete list `dnRootList n` (`n >= 3`),
    discharging `shell_quartic_sum` uniformly for every `n >= 3`. -/
theorem dn_quartic_sum_exact (n : Nat) (hn : 3 ≤ n) (u : Nat → Int) :
    listSumInt (fun v => dotN n v u * dotN n v u * dotN n v u * dotN n v u) (dnRootList n) =
      12 * (sumSq n u * sumSq n u) + (4 * (n : Int) - 16) * sumFourth n u := by
  rw [shell_quartic_sum n (dnRootList n) (dnAlpha n : Int) (dnBeta : Int) (dn_shell_moments_all_n n hn).2 u]
  have h1 : ((dnAlpha n : Int) - 3 * (dnBeta : Int)) = 4 * (n : Int) - 16 := by
    simp only [dnAlpha, dnBeta]; omega
  have h2 : (3 : Int) * (dnBeta : Int) = 12 := by simp [dnBeta]
  rw [h1, h2]

/-! ## Section 4: Explicit 120-Vertex `2 * V120` 600-Cell 4-Design (`A(V120) = 1`) -/

def v120Moment4 (i j k l : Fin 4) : ZPhi :=
  v120Cleared.foldl (fun acc v =>
    acc + Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k * Vec4ZPhi.coord v l) 0

private def sumZPhiChunk (f : Vec4ZPhi → ZPhi) (L : List Vec4ZPhi) : ZPhi :=
  L.foldl (fun acc v => acc + f v) 0

private theorem sumZPhi_foldl_shift (f : Vec4ZPhi → ZPhi) :
    ∀ (L : List Vec4ZPhi) (init : ZPhi),
      L.foldl (fun acc v => acc + f v) init = init + sumZPhiChunk f L
  | [], init => by simp [sumZPhiChunk, ZPhi.add_zero]
  | x :: xs, init => by
    simp only [sumZPhiChunk, List.foldl_cons, ZPhi.zero_add]
    rw [sumZPhi_foldl_shift f xs (init + f x), sumZPhi_foldl_shift f xs (f x), ZPhi.add_assoc]

private theorem sumZPhi_append (f : Vec4ZPhi → ZPhi) (A B : List Vec4ZPhi) :
    sumZPhiChunk f (A ++ B) = sumZPhiChunk f A + sumZPhiChunk f B := by
  simp only [sumZPhiChunk, List.foldl_append]
  exact sumZPhi_foldl_shift f B _

private theorem sumZPhi_split4 (f : Vec4ZPhi → ZPhi) (L : List Vec4ZPhi) :
    sumZPhiChunk f L =
      sumZPhiChunk f (L.take 30) +
      sumZPhiChunk f ((L.drop 30).take 30) +
      sumZPhiChunk f ((L.drop 60).take 30) +
      sumZPhiChunk f (L.drop 90) := by
  calc sumZPhiChunk f L
      = sumZPhiChunk f (L.take 30 ++ L.drop 30) := by rw [List.take_append_drop]
    _ = sumZPhiChunk f (L.take 30) + sumZPhiChunk f (L.drop 30) := sumZPhi_append f _ _
    _ = sumZPhiChunk f (L.take 30) + sumZPhiChunk f ((L.drop 30).take 30 ++ (L.drop 30).drop 30) := by
        rw [List.take_append_drop]
    _ = sumZPhiChunk f (L.take 30) + (sumZPhiChunk f ((L.drop 30).take 30) + sumZPhiChunk f (L.drop 60)) := by
        rw [sumZPhi_append, List.drop_drop]
    _ = sumZPhiChunk f (L.take 30) + (sumZPhiChunk f ((L.drop 30).take 30) +
          sumZPhiChunk f ((L.drop 60).take 30 ++ (L.drop 60).drop 30)) := by
        rw [List.take_append_drop]
    _ = sumZPhiChunk f (L.take 30) + (sumZPhiChunk f ((L.drop 30).take 30) +
          (sumZPhiChunk f ((L.drop 60).take 30) + sumZPhiChunk f (L.drop 90))) := by
        rw [sumZPhi_append, List.drop_drop]
    _ = sumZPhiChunk f (L.take 30) + sumZPhiChunk f ((L.drop 30).take 30) +
          sumZPhiChunk f ((L.drop 60).take 30) + sumZPhiChunk f (L.drop 90) := by ac_rfl

private def v120Moment4Fast (i j k l : Fin 4) : ZPhi :=
  let f (v : Vec4ZPhi) : ZPhi :=
    Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k * Vec4ZPhi.coord v l
  sumZPhiChunk f (v120Cleared.take 30) +
  sumZPhiChunk f ((v120Cleared.drop 30).take 30) +
  sumZPhiChunk f ((v120Cleared.drop 60).take 30) +
  sumZPhiChunk f (v120Cleared.drop 90)

private theorem v120Moment4_eq_fast (i j k l : Fin 4) : v120Moment4 i j k l = v120Moment4Fast i j k l :=
  sumZPhi_split4 _ v120Cleared

private theorem v120Moment4_symm_swap12 (i j k l : Fin 4) : v120Moment4 i j k l = v120Moment4 j i k l := by
  unfold v120Moment4
  have hc : ∀ (L : List Vec4ZPhi) (init : ZPhi),
      L.foldl (fun acc v => acc + Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k * Vec4ZPhi.coord v l) init =
      L.foldl (fun acc v => acc + Vec4ZPhi.coord v j * Vec4ZPhi.coord v i * Vec4ZPhi.coord v k * Vec4ZPhi.coord v l) init := by
    intro L; induction L with
    | nil => intros; rfl
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons]
      have hmul : Vec4ZPhi.coord x i * Vec4ZPhi.coord x j * Vec4ZPhi.coord x k * Vec4ZPhi.coord x l =
                  Vec4ZPhi.coord x j * Vec4ZPhi.coord x i * Vec4ZPhi.coord x k * Vec4ZPhi.coord x l := by ac_rfl
      rw [hmul]; exact ih _
  exact hc _ _

private theorem v120Moment4_symm_swap23 (i j k l : Fin 4) : v120Moment4 i j k l = v120Moment4 i k j l := by
  unfold v120Moment4
  have hc : ∀ (L : List Vec4ZPhi) (init : ZPhi),
      L.foldl (fun acc v => acc + Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k * Vec4ZPhi.coord v l) init =
      L.foldl (fun acc v => acc + Vec4ZPhi.coord v i * Vec4ZPhi.coord v k * Vec4ZPhi.coord v j * Vec4ZPhi.coord v l) init := by
    intro L; induction L with
    | nil => intros; rfl
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons]
      have hmul : Vec4ZPhi.coord x i * Vec4ZPhi.coord x j * Vec4ZPhi.coord x k * Vec4ZPhi.coord x l =
                  Vec4ZPhi.coord x i * Vec4ZPhi.coord x k * Vec4ZPhi.coord x j * Vec4ZPhi.coord x l := by ac_rfl
      rw [hmul]; exact ih _
  exact hc _ _

private theorem v120Moment4_symm_swap34 (i j k l : Fin 4) : v120Moment4 i j k l = v120Moment4 i j l k := by
  unfold v120Moment4
  have hc : ∀ (L : List Vec4ZPhi) (init : ZPhi),
      L.foldl (fun acc v => acc + Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k * Vec4ZPhi.coord v l) init =
      L.foldl (fun acc v => acc + Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v l * Vec4ZPhi.coord v k) init := by
    intro L; induction L with
    | nil => intros; rfl
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons]
      have hmul : Vec4ZPhi.coord x i * Vec4ZPhi.coord x j * Vec4ZPhi.coord x k * Vec4ZPhi.coord x l =
                  Vec4ZPhi.coord x i * Vec4ZPhi.coord x j * Vec4ZPhi.coord x l * Vec4ZPhi.coord x k := by ac_rfl
      rw [hmul]; exact ih _
  exact hc _ _

private theorem v120Moment4_sort4 (i j k l : Fin 4) :
    ∃ a b c d : Fin 4, a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val ∧
      v120Moment4 i j k l = v120Moment4 a b c d ∧
      (OddMultiplicity4 i.val j.val k.val l.val → OddMultiplicity4 a.val b.val c.val d.val) := by
  have swap12 : ∀ p q r s : Fin 4,
      v120Moment4 p q r s = v120Moment4 q p r s ∧
      (OddMultiplicity4 p.val q.val r.val s.val → OddMultiplicity4 q.val p.val r.val s.val) := by
    intro p q r s; refine ⟨v120Moment4_symm_swap12 p q r s, fun ho h => ho ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  have swap23 : ∀ p q r s : Fin 4,
      v120Moment4 p q r s = v120Moment4 p r q s ∧
      (OddMultiplicity4 p.val q.val r.val s.val → OddMultiplicity4 p.val r.val q.val s.val) := by
    intro p q r s; refine ⟨v120Moment4_symm_swap23 p q r s, fun ho h => ho ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
  have swap34 : ∀ p q r s : Fin 4,
      v120Moment4 p q r s = v120Moment4 p q s r ∧
      (OddMultiplicity4 p.val q.val r.val s.val → OddMultiplicity4 p.val q.val s.val r.val) := by
    intro p q r s; refine ⟨v120Moment4_symm_swap34 p q r s, fun ho h => ho ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  -- Sorting network on 4 elements: (1,2), (3,4), (1,3), (2,4), (2,3)!
  -- Implement with 5 conditional swaps!
  have s12 : ∃ a b c d : Fin 4, a.val ≤ b.val ∧ v120Moment4 i j k l = v120Moment4 a b c d ∧
      (OddMultiplicity4 i.val j.val k.val l.val → OddMultiplicity4 a.val b.val c.val d.val) := by
    by_cases h : i.val ≤ j.val
    · exact ⟨i, j, k, l, h, rfl, id⟩
    · exact ⟨j, i, k, l, by omega, (swap12 i j k l).1, (swap12 i j k l).2⟩
  rcases s12 with ⟨a1, b1, c1, d1, h1, eq1, odd1⟩
  have s34 : ∃ a b c d : Fin 4, a.val ≤ b.val ∧ c.val ≤ d.val ∧
      v120Moment4 a1 b1 c1 d1 = v120Moment4 a b c d ∧
      (OddMultiplicity4 a1.val b1.val c1.val d1.val → OddMultiplicity4 a.val b.val c.val d.val) := by
    by_cases h : c1.val ≤ d1.val
    · exact ⟨a1, b1, c1, d1, h1, h, rfl, id⟩
    · exact ⟨a1, b1, d1, c1, h1, by omega, (swap34 a1 b1 c1 d1).1, (swap34 a1 b1 c1 d1).2⟩
  rcases s34 with ⟨a2, b2, c2, d2, h2a, h2b, eq2, odd2⟩
  -- Swap (b2, c2) if needed via bubble passes: sort (a2,b2,c2,d2) with at most 4 steps
  -- Actually swap (a2,c2) = swap23 ∘ swap12 ∘ swap23:
  have s13 : ∀ p q r s : Fin 4,
      v120Moment4 p q r s = v120Moment4 r q p s ∧
      (OddMultiplicity4 p.val q.val r.val s.val → OddMultiplicity4 r.val q.val p.val s.val) := by
    intro p q r s
    have t1 := swap23 p q r s
    have t2 := swap12 p r q s
    have t3 := swap23 r p q s
    exact ⟨t1.1.trans (t2.1.trans t3.1), fun ho => t3.2 (t2.2 (t1.2 ho))⟩
  have s24 : ∀ p q r s : Fin 4,
      v120Moment4 p q r s = v120Moment4 p s r q ∧
      (OddMultiplicity4 p.val q.val r.val s.val → OddMultiplicity4 p.val s.val r.val q.val) := by
    intro p q r s
    have t1 := swap23 p q r s
    have t2 := swap34 p r q s
    have t3 := swap23 p r s q
    exact ⟨t1.1.trans (t2.1.trans t3.1), fun ho => t3.2 (t2.2 (t1.2 ho))⟩
  have p3 : ∃ a b c d : Fin 4, a.val ≤ b.val ∧ a.val ≤ c.val ∧ a.val ≤ d.val ∧ c.val ≤ d.val ∧
      v120Moment4 a2 b2 c2 d2 = v120Moment4 a b c d ∧
      (OddMultiplicity4 a2.val b2.val c2.val d2.val → OddMultiplicity4 a.val b.val c.val d.val) := by
    by_cases h : a2.val ≤ c2.val
    · exact ⟨a2, b2, c2, d2, h2a, h, by omega, h2b, rfl, id⟩
    · exact ⟨c2, d2, a2, b2, h2b, by omega, by omega, h2a,
        (s13 a2 b2 c2 d2).1.trans (s24 c2 b2 a2 d2).1,
        fun ho => (s24 c2 b2 a2 d2).2 ((s13 a2 b2 c2 d2).2 ho)⟩
  rcases p3 with ⟨a3, b3, c3, d3, h3ab, h3ac, h3ad, h3cd, eq3, odd3⟩
  have p4 : ∃ a b c d : Fin 4, a.val ≤ b.val ∧ a.val ≤ c.val ∧ a.val ≤ d.val ∧
      b.val ≤ d.val ∧ c.val ≤ d.val ∧
      v120Moment4 a3 b3 c3 d3 = v120Moment4 a b c d ∧
      (OddMultiplicity4 a3.val b3.val c3.val d3.val → OddMultiplicity4 a.val b.val c.val d.val) := by
    by_cases h : b3.val ≤ d3.val
    · exact ⟨a3, b3, c3, d3, h3ab, h3ac, h3ad, h, h3cd, rfl, id⟩
    · exact ⟨a3, d3, c3, b3, h3ad, h3ac, h3ab, by omega, by omega,
        (s24 a3 b3 c3 d3).1, (s24 a3 b3 c3 d3).2⟩
  rcases p4 with ⟨a4, b4, c4, d4, h4ab, h4ac, h4ad, h4bd, h4cd, eq4, odd4⟩
  by_cases h5 : b4.val ≤ c4.val
  · exact ⟨a4, b4, c4, d4, h4ab, h5, h4cd, eq1.trans (eq2.trans (eq3.trans eq4)),
      fun ho => odd4 (odd3 (odd2 (odd1 ho)))⟩
  · exact ⟨a4, c4, b4, d4, h4ac, by omega, h4bd,
      eq1.trans (eq2.trans (eq3.trans (eq4.trans (swap23 a4 b4 c4 d4).1))),
      fun ho => (swap23 a4 b4 c4 d4).2 (odd4 (odd3 (odd2 (odd1 ho))))⟩

/-- Direct kernel verification over all 120 vertices of `2 * V120`:
    `alpha = 240`, `beta = 80`, all odd 4th moments `= 0`, `FourthMomentBalance`, and `alpha = 3 * beta` (`A(V120) = 1`). -/
theorem v120_four_design_zener_isotropic :
    (∀ i : Fin 4, v120Moment4 i i i i = ZPhi.ofInt 240) ∧
    (∀ i j : Fin 4, i ≠ j → v120Moment4 i i j j = ZPhi.ofInt 80) ∧
    (∀ i j k l : Fin 4, OddMultiplicity4 i.val j.val k.val l.val → v120Moment4 i j k l = 0) ∧
    FourthMomentBalance 4 120 4 240 80 ∧
    (∀ i j : Fin 4, i ≠ j → v120Moment4 i i i i = ZPhi.ofInt 3 * v120Moment4 i i j j) := by
  have ha : ∀ i : Fin 4, v120Moment4Fast i i i i = ZPhi.ofInt 240 := by decide
  have hb : ∀ i j : Fin 4, i ≠ j → v120Moment4Fast i i j j = ZPhi.ofInt 80 := by decide
  have ho_sorted : ∀ a b c d : Fin 4,
      a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
      (¬ ((a.val = b.val ∧ c.val = d.val) ∨ (a.val = c.val ∧ b.val = d.val) ∨ (a.val = d.val ∧ b.val = c.val))) →
      v120Moment4Fast a b c d = 0 := by decide
  refine ⟨fun i => (v120Moment4_eq_fast i i i i).trans (ha i),
          fun i j hij => (v120Moment4_eq_fast i i j j).trans (hb i j hij),
          ?_, ⟨by omega, by omega, by omega, by omega, by decide⟩, ?_⟩
  rotate_left
  · intro i j hij
    rw [v120Moment4_eq_fast, v120Moment4_eq_fast, ha i, hb i j hij]
    decide
  intro i j k l hodd
  rcases v120Moment4_sort4 i j k l with ⟨a, b, c, d, hab, hbc, hcd, heq, hodd'⟩
  rw [heq, v120Moment4_eq_fast]
  exact ho_sorted a b c d hab hbc hcd (hodd' hodd)

/-- Inner product `<v, u>` over `Z[phi]` for `v : Vec4ZPhi` and direction `u : Fin 4 → ZPhi`. -/
def v120Dot (v : Vec4ZPhi) (u : Fin 4 → ZPhi) : ZPhi :=
  v.x0 * u 0 + v.x1 * u 1 + v.x2 * u 2 + v.x3 * u 3

private def sum4ZPhi (f : Fin 4 → ZPhi) : ZPhi :=
  f 0 + f 1 + f 2 + f 3

private def kron4ZPhi (i j : Fin 4) : ZPhi :=
  if i = j then 1 else 0

private theorem sumZPhiChunk_add (f g : Vec4ZPhi → ZPhi) (L : List Vec4ZPhi) :
    sumZPhiChunk (fun v => f v + g v) L = sumZPhiChunk f L + sumZPhiChunk g L := by
  induction L with
  | nil => simp [sumZPhiChunk, ZPhi.add_zero]
  | cons x xs ih =>
    simp only [sumZPhiChunk, List.foldl_cons, ZPhi.zero_add]
    rw [sumZPhi_foldl_shift _ xs, sumZPhi_foldl_shift f xs, sumZPhi_foldl_shift g xs, ih]
    ac_rfl

private theorem sumZPhiChunk_mul_left (c : ZPhi) (f : Vec4ZPhi → ZPhi) (L : List Vec4ZPhi) :
    sumZPhiChunk (fun v => c * f v) L = c * sumZPhiChunk f L := by
  induction L with
  | nil => simp [sumZPhiChunk, ZPhi.mul_zero]
  | cons x xs ih =>
    simp only [sumZPhiChunk, List.foldl_cons, ZPhi.zero_add]
    rw [sumZPhi_foldl_shift _ xs, sumZPhi_foldl_shift f xs, ih, ZPhi.left_distrib]

private theorem sumZPhiChunk_sum4 (F : Vec4ZPhi → Fin 4 → ZPhi) (L : List Vec4ZPhi) :
    sumZPhiChunk (fun v => sum4ZPhi (F v)) L = sum4ZPhi (fun i => sumZPhiChunk (fun v => F v i) L) := by
  simp only [sum4ZPhi, sumZPhiChunk_add]

private theorem v120Dot_eq_sum4 (v : Vec4ZPhi) (u : Fin 4 → ZPhi) :
    v120Dot v u = sum4ZPhi (fun i => u i * Vec4ZPhi.coord v i) := by
  simp only [v120Dot, sum4ZPhi]
  have c0 : Vec4ZPhi.coord v 0 = v.x0 := rfl
  have c1 : Vec4ZPhi.coord v 1 = v.x1 := rfl
  have c2 : Vec4ZPhi.coord v 2 = v.x2 := rfl
  have c3 : Vec4ZPhi.coord v 3 = v.x3 := rfl
  rw [c0, c1, c2, c3, ZPhi.mul_comm (u 0), ZPhi.mul_comm (u 1), ZPhi.mul_comm (u 2), ZPhi.mul_comm (u 3)]

private theorem sum4ZPhi_mul_left (c : ZPhi) (f : Fin 4 → ZPhi) :
    c * sum4ZPhi f = sum4ZPhi (fun i => c * f i) := by
  simp only [sum4ZPhi, ZPhi.left_distrib]

private theorem sum4ZPhi_mul_right (f : Fin 4 → ZPhi) (c : ZPhi) :
    sum4ZPhi f * c = sum4ZPhi (fun i => f i * c) := by
  simp only [sum4ZPhi, ZPhi.right_distrib]

private theorem sum4ZPhi_add (f g : Fin 4 → ZPhi) :
    sum4ZPhi (fun i => f i + g i) = sum4ZPhi f + sum4ZPhi g := by
  simp only [sum4ZPhi]; ac_rfl

private theorem sum4ZPhi_congr {f g : Fin 4 → ZPhi} (h : ∀ i : Fin 4, f i = g i) :
    sum4ZPhi f = sum4ZPhi g := by
  simp only [sum4ZPhi, h]

private theorem sum4ZPhi_kron (p : Fin 4) (f : Fin 4 → ZPhi) :
    sum4ZPhi (fun i => kron4ZPhi i p * f i) = f p := by
  rcases p with ⟨pv, hpv⟩
  match pv, hpv with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp [sum4ZPhi, kron4ZPhi, ZPhi.one_mul, ZPhi.zero_mul, ZPhi.add_zero, ZPhi.zero_add]

private theorem v120Moment4_eq_iso (i j k l : Fin 4) :
    v120Moment4 i j k l =
      ZPhi.ofInt 80 * (kron4ZPhi i j * kron4ZPhi k l + kron4ZPhi i k * kron4ZPhi j l +
                       kron4ZPhi i l * kron4ZPhi j k) := by
  have h1 := v120_four_design_zener_isotropic.1
  have h2 := v120_four_design_zener_isotropic.2.1
  have h3 := v120_four_design_zener_isotropic.2.2.1
  by_cases hijkl : i = j ∧ k = l
  · rcases hijkl with ⟨rfl, rfl⟩
    by_cases hik : i = k
    · subst hik; rw [h1 i]; unfold kron4ZPhi; simp only [ite_true]; decide
    · rw [h2 i k hik]; unfold kron4ZPhi
      simp only [hik, ite_true, ite_false, ZPhi.mul_one, ZPhi.mul_zero, ZPhi.add_zero]
  · by_cases hikjl : i = k ∧ j = l
    · rcases hikjl with ⟨rfl, rfl⟩
      have hij : i ≠ j := fun h => hijkl ⟨h, h⟩
      rw [v120Moment4_symm_swap23, h2 i j hij]
      unfold kron4ZPhi
      simp only [hij, Ne.symm hij, ite_true, ite_false, ZPhi.mul_one, ZPhi.mul_zero, ZPhi.add_zero, ZPhi.zero_add]
    · by_cases hiljk : i = l ∧ j = k
      · rcases hiljk with ⟨rfl, rfl⟩
        have hij : i ≠ j := fun h => hijkl ⟨h, h.symm⟩
        rw [v120Moment4_symm_swap34, v120Moment4_symm_swap23, h2 i j hij]
        unfold kron4ZPhi
        simp only [hij, Ne.symm hij, ite_true, ite_false, ZPhi.mul_one, ZPhi.mul_zero, ZPhi.add_zero, ZPhi.zero_add]
      · have hodd : OddMultiplicity4 i.val j.val k.val l.val := by
          unfold OddMultiplicity4; intro h
          rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hijkl ⟨Fin.ext h1', Fin.ext h2'⟩
          · exact hikjl ⟨Fin.ext h1', Fin.ext h2'⟩
          · exact hiljk ⟨Fin.ext h1', Fin.ext h2'⟩
        rw [h3 i j k l hodd]
        unfold kron4ZPhi
        by_cases hij : i = j <;> by_cases hkl : k = l <;>
        by_cases hik : i = k <;> by_cases hjl : j = l <;>
        by_cases hil : i = l <;> by_cases hjk : j = k <;>
        simp_all [ZPhi.mul_zero, ZPhi.zero_mul, ZPhi.add_zero]

/-- Full spherical 4-design degrees 1, 2, and 3 on the explicit 120-vertex `2 * V120` shell:
    degrees 1 and 3 vanish identically and degree 2 is isotropic (`120 * ||u||^2`) for EVERY `u`. -/
theorem v120_degrees_1_2_3 (u : Fin 4 → ZPhi) :
    v120Cleared.foldl (fun acc v => acc + v120Dot v u) 0 = 0 ∧
    v120Cleared.foldl (fun acc v => acc + v120Dot v u * v120Dot v u) 0 =
      ZPhi.ofInt 120 * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3) ∧
    v120Cleared.foldl (fun acc v => acc + v120Dot v u * v120Dot v u * v120Dot v u) 0 = 0 := by
  have hm1_fast : ∀ i : Fin 4,
      let f := fun v => Vec4ZPhi.coord v i
      sumZPhiChunk f (v120Cleared.take 30) +
      sumZPhiChunk f ((v120Cleared.drop 30).take 30) +
      sumZPhiChunk f ((v120Cleared.drop 60).take 30) +
      sumZPhiChunk f (v120Cleared.drop 90) = 0 := by decide
  have hm1 : ∀ i : Fin 4, sumZPhiChunk (fun v => Vec4ZPhi.coord v i) v120Cleared = 0 := by
    intro i; rw [sumZPhi_split4 _ v120Cleared]; exact hm1_fast i
  have hm2_fast : ∀ i j : Fin 4,
      let f := fun v => Vec4ZPhi.coord v i * Vec4ZPhi.coord v j
      sumZPhiChunk f (v120Cleared.take 30) +
      sumZPhiChunk f ((v120Cleared.drop 30).take 30) +
      sumZPhiChunk f ((v120Cleared.drop 60).take 30) +
      sumZPhiChunk f (v120Cleared.drop 90) = ZPhi.ofInt 120 * kron4ZPhi i j := by decide
  have hm2 : ∀ i j : Fin 4, sumZPhiChunk (fun v => Vec4ZPhi.coord v i * Vec4ZPhi.coord v j) v120Cleared =
      ZPhi.ofInt 120 * kron4ZPhi i j := by
    intro i j; rw [sumZPhi_split4 _ v120Cleared]; exact hm2_fast i j
  have hm3_fast : ∀ i j k : Fin 4,
      let f := fun v => Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k
      sumZPhiChunk f (v120Cleared.take 30) +
      sumZPhiChunk f ((v120Cleared.drop 30).take 30) +
      sumZPhiChunk f ((v120Cleared.drop 60).take 30) +
      sumZPhiChunk f (v120Cleared.drop 90) = 0 := by decide
  have hm3 : ∀ i j k : Fin 4,
      sumZPhiChunk (fun v => Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k) v120Cleared = 0 := by
    intro i j k; rw [sumZPhi_split4 _ v120Cleared]; exact hm3_fast i j k
  have hstep : ∀ (v : Vec4ZPhi) (c : ZPhi),
      c * v120Dot v u = sum4ZPhi (fun i => u i * (c * Vec4ZPhi.coord v i)) := by
    intro v c
    rw [v120Dot_eq_sum4 v u, sum4ZPhi_mul_left]
    apply sum4ZPhi_congr; intro i; ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · change sumZPhiChunk (fun v => v120Dot v u) v120Cleared = 0
    have he : (fun v => v120Dot v u) = (fun v => sum4ZPhi (fun i => u i * Vec4ZPhi.coord v i)) := by
      funext v; exact v120Dot_eq_sum4 v u
    rw [he, sumZPhiChunk_sum4]
    simp only [sumZPhiChunk_mul_left, hm1, ZPhi.mul_zero, sum4ZPhi, ZPhi.add_zero]
  · change sumZPhiChunk (fun v => v120Dot v u * v120Dot v u) v120Cleared = _
    have he : (fun v => v120Dot v u * v120Dot v u) =
        (fun v => sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j)))) := by
      funext v
      rw [v120Dot_eq_sum4 v u, sum4ZPhi_mul_right]
      apply sum4ZPhi_congr; intro i
      rw [ZPhi.mul_assoc, ← v120Dot_eq_sum4 v u, hstep v (Vec4ZPhi.coord v i)]
    rw [he, sumZPhiChunk_sum4]
    have hinner : ∀ i : Fin 4,
        sumZPhiChunk (fun v => u i * sum4ZPhi (fun j => u j * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j))) v120Cleared =
        ZPhi.ofInt 120 * (u i * u i) := by
      intro i
      rw [sumZPhiChunk_mul_left, sumZPhiChunk_sum4]
      have hj : sum4ZPhi (fun j => sumZPhiChunk (fun v => u j * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j)) v120Cleared) =
          sum4ZPhi (fun j => kron4ZPhi j i * (ZPhi.ofInt 120 * u j)) := by
        apply sum4ZPhi_congr; intro j
        rw [sumZPhiChunk_mul_left, hm2]
        unfold kron4ZPhi
        by_cases hji : j = i
        · subst hji; simp only [ite_true, ZPhi.mul_one, ZPhi.one_mul]; ac_rfl
        · have hij : i ≠ j := Ne.symm hji
          simp only [hji, hij, ite_false, ZPhi.mul_zero, ZPhi.zero_mul]
      rw [hj, sum4ZPhi_kron]; ac_rfl
    rw [sum4ZPhi_congr hinner]
    change sum4ZPhi (fun i => ZPhi.ofInt 120 * (u i * u i)) = ZPhi.ofInt 120 * sum4ZPhi (fun i => u i * u i)
    rw [sum4ZPhi_mul_left]
  · change sumZPhiChunk (fun v => v120Dot v u * v120Dot v u * v120Dot v u) v120Cleared = 0
    have he' : (fun v => v120Dot v u * v120Dot v u * v120Dot v u) =
        (fun v => sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k =>
          u k * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k))))) := by
      funext v
      have h2 : v120Dot v u * v120Dot v u =
          sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j))) := by
        rw [v120Dot_eq_sum4 v u, sum4ZPhi_mul_right]
        apply sum4ZPhi_congr; intro i
        rw [ZPhi.mul_assoc, ← v120Dot_eq_sum4 v u, hstep v (Vec4ZPhi.coord v i)]
      rw [h2, sum4ZPhi_mul_right]
      apply sum4ZPhi_congr; intro i
      rw [ZPhi.mul_assoc, sum4ZPhi_mul_right]
      congr 1; apply sum4ZPhi_congr; intro j
      rw [ZPhi.mul_assoc, hstep v (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j)]
    rw [he', sumZPhiChunk_sum4]
    have hi : ∀ i : Fin 4,
        sumZPhiChunk (fun v => u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k =>
          u k * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k)))) v120Cleared = 0 := by
      intro i
      rw [sumZPhiChunk_mul_left, sumZPhiChunk_sum4]
      have hj : ∀ j : Fin 4,
          sumZPhiChunk (fun v => u j * sum4ZPhi (fun k =>
            u k * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k))) v120Cleared = 0 := by
        intro j
        rw [sumZPhiChunk_mul_left, sumZPhiChunk_sum4]
        have hk : sum4ZPhi (fun k => sumZPhiChunk (fun v => u k *
            (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k)) v120Cleared) = 0 := by
          have hk0 : ∀ k : Fin 4, sumZPhiChunk (fun v => u k *
              (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k)) v120Cleared = 0 := by
            intro k; rw [sumZPhiChunk_mul_left, hm3, ZPhi.mul_zero]
          rw [sum4ZPhi_congr hk0]; decide
        rw [hk, ZPhi.mul_zero]
      rw [sum4ZPhi_congr hj]
      have hz4 : sum4ZPhi (fun _ => (0 : ZPhi)) = 0 := by decide
      rw [hz4, ZPhi.mul_zero]
    rw [sum4ZPhi_congr hi]; decide

/-- Full directional quartic rotational isotropy on the explicit 120-vertex `2 * V120` shell:
    `sum_{v in 2 * V120} <v, u>^4 = 240 * ||u||^4` for EVERY direction `u : Fin 4 → ZPhi`. -/
theorem v120_quartic_isotropic (u : Fin 4 → ZPhi) :
    v120Cleared.foldl (fun acc v => acc + let d := v120Dot v u; d * d * d * d) 0 =
      ZPhi.ofInt 240 * ((u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3) *
                        (u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3)) := by
  change sumZPhiChunk (fun v => v120Dot v u * v120Dot v u * v120Dot v u * v120Dot v u) v120Cleared = _
  have h4 : ∀ v : Vec4ZPhi,
      v120Dot v u * v120Dot v u * v120Dot v u * v120Dot v u =
      sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k => u k *
        sum4ZPhi (fun l => u l * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j *
                                   Vec4ZPhi.coord v k * Vec4ZPhi.coord v l))))) := by
    intro v
    have hstep : ∀ c : ZPhi, c * v120Dot v u = sum4ZPhi (fun i => u i * (c * Vec4ZPhi.coord v i)) := by
      intro c; rw [v120Dot_eq_sum4 v u, sum4ZPhi_mul_left]
      apply sum4ZPhi_congr; intro i; ac_rfl
    have h2 : v120Dot v u * v120Dot v u =
        sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j))) := by
      rw [v120Dot_eq_sum4 v u, sum4ZPhi_mul_right]
      apply sum4ZPhi_congr; intro i
      rw [ZPhi.mul_assoc, ← v120Dot_eq_sum4 v u, hstep (Vec4ZPhi.coord v i)]
    have h3 : v120Dot v u * v120Dot v u * v120Dot v u =
        sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k =>
          u k * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k)))) := by
      rw [h2, sum4ZPhi_mul_right]
      apply sum4ZPhi_congr; intro i
      rw [ZPhi.mul_assoc, sum4ZPhi_mul_right]
      congr 1; apply sum4ZPhi_congr; intro j
      rw [ZPhi.mul_assoc, hstep (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j)]
    rw [h3, sum4ZPhi_mul_right]
    apply sum4ZPhi_congr; intro i
    rw [ZPhi.mul_assoc, sum4ZPhi_mul_right]
    congr 1; apply sum4ZPhi_congr; intro j
    rw [ZPhi.mul_assoc, sum4ZPhi_mul_right]
    congr 1; apply sum4ZPhi_congr; intro k
    rw [ZPhi.mul_assoc, hstep (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j * Vec4ZPhi.coord v k)]
  have hfun : (fun v => v120Dot v u * v120Dot v u * v120Dot v u * v120Dot v u) =
      (fun v => sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k => u k *
        sum4ZPhi (fun l => u l * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j *
                                   Vec4ZPhi.coord v k * Vec4ZPhi.coord v l)))))) := funext h4
  rw [hfun, sumZPhiChunk_sum4]
  have hpull : ∀ i : Fin 4,
      sumZPhiChunk (fun v => u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k => u k *
        sum4ZPhi (fun l => u l * (Vec4ZPhi.coord v i * Vec4ZPhi.coord v j *
                                   Vec4ZPhi.coord v k * Vec4ZPhi.coord v l))))) v120Cleared =
      u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k => u k *
        sum4ZPhi (fun l => u l * v120Moment4 i j k l))) := by
    intro i
    rw [sumZPhiChunk_mul_left, sumZPhiChunk_sum4]
    apply congrArg (fun z => u i * z); apply sum4ZPhi_congr; intro j
    rw [sumZPhiChunk_mul_left, sumZPhiChunk_sum4]
    apply congrArg (fun z => u j * z); apply sum4ZPhi_congr; intro k
    rw [sumZPhiChunk_mul_left, sumZPhiChunk_sum4]
    apply congrArg (fun z => u k * z); apply sum4ZPhi_congr; intro l
    rw [sumZPhiChunk_mul_left]; rfl
  rw [sum4ZPhi_congr hpull]
  let S : ZPhi := sum4ZPhi (fun i => u i * u i)
  have hkron_symm : ∀ a b : Fin 4, kron4ZPhi a b = kron4ZPhi b a := by
    intro a b; unfold kron4ZPhi
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have hL : ∀ i j k : Fin 4,
      sum4ZPhi (fun l => u l * v120Moment4 i j k l) =
      ZPhi.ofInt 80 * (kron4ZPhi i j * u k + kron4ZPhi i k * u j + kron4ZPhi j k * u i) := by
    intro i j k
    have he : sum4ZPhi (fun l => u l * v120Moment4 i j k l) =
        sum4ZPhi (fun l => kron4ZPhi l k * (ZPhi.ofInt 80 * (kron4ZPhi i j * u l)) +
                           kron4ZPhi l j * (ZPhi.ofInt 80 * (kron4ZPhi i k * u l)) +
                           kron4ZPhi l i * (ZPhi.ofInt 80 * (kron4ZPhi j k * u l))) := by
      apply sum4ZPhi_congr; intro l
      rw [v120Moment4_eq_iso i j k l, hkron_symm l k, hkron_symm l j, hkron_symm l i]
      simp only [ZPhi.left_distrib]; ac_rfl
    rw [he, sum4ZPhi_add, sum4ZPhi_add, sum4ZPhi_kron, sum4ZPhi_kron, sum4ZPhi_kron]
    simp only [ZPhi.left_distrib]
  have hK : ∀ i j : Fin 4,
      sum4ZPhi (fun k => u k * sum4ZPhi (fun l => u l * v120Moment4 i j k l)) =
      ZPhi.ofInt 80 * (kron4ZPhi i j * S + u i * u j + u j * u i) := by
    intro i j
    have he : sum4ZPhi (fun k => u k * sum4ZPhi (fun l => u l * v120Moment4 i j k l)) =
        sum4ZPhi (fun k => (ZPhi.ofInt 80 * kron4ZPhi i j) * (u k * u k) +
                           kron4ZPhi k i * (ZPhi.ofInt 80 * (u j * u k)) +
                           kron4ZPhi k j * (ZPhi.ofInt 80 * (u i * u k))) := by
      apply sum4ZPhi_congr; intro k; rw [hL i j k, hkron_symm k i, hkron_symm k j]
      simp only [ZPhi.left_distrib]; ac_rfl
    rw [he, sum4ZPhi_add, sum4ZPhi_add, ← sum4ZPhi_mul_left, sum4ZPhi_kron, sum4ZPhi_kron]
    simp only [S, ZPhi.left_distrib]; ac_rfl
  have hJ : ∀ i : Fin 4,
      sum4ZPhi (fun j => u j * sum4ZPhi (fun k => u k * sum4ZPhi (fun l => u l * v120Moment4 i j k l))) =
      ZPhi.ofInt 240 * (u i * S) := by
    intro i
    have he : sum4ZPhi (fun j => u j * sum4ZPhi (fun k => u k * sum4ZPhi (fun l => u l * v120Moment4 i j k l))) =
        sum4ZPhi (fun j => kron4ZPhi j i * (ZPhi.ofInt 80 * (u j * S)) +
                           (ZPhi.ofInt 80 * u i) * (u j * u j) +
                           (ZPhi.ofInt 80 * u i) * (u j * u j)) := by
      apply sum4ZPhi_congr; intro j; rw [hK i j, hkron_symm j i]
      simp only [ZPhi.left_distrib]; ac_rfl
    rw [he, sum4ZPhi_add, sum4ZPhi_add, sum4ZPhi_kron, ← sum4ZPhi_mul_left]
    have h240 : ZPhi.ofInt 240 * (u i * S) =
        ZPhi.ofInt 80 * (u i * S) + ZPhi.ofInt 80 * (u i * S) + ZPhi.ofInt 80 * (u i * S) := by
      have : ZPhi.ofInt 240 = ZPhi.ofInt 80 + ZPhi.ofInt 80 + ZPhi.ofInt 80 := by decide
      rw [this, ZPhi.right_distrib, ZPhi.right_distrib]
    change ZPhi.ofInt 80 * (u i * S) + ZPhi.ofInt 80 * u i * S + ZPhi.ofInt 80 * u i * S = _
    rw [h240, ZPhi.mul_assoc (ZPhi.ofInt 80) (u i) S]
  have hI : sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k => u k *
      sum4ZPhi (fun l => u l * v120Moment4 i j k l)))) = ZPhi.ofInt 240 * (S * S) := by
    have he : sum4ZPhi (fun i => u i * sum4ZPhi (fun j => u j * sum4ZPhi (fun k => u k *
        sum4ZPhi (fun l => u l * v120Moment4 i j k l)))) =
        sum4ZPhi (fun i => (ZPhi.ofInt 240 * S) * (u i * u i)) := by
      apply sum4ZPhi_congr; intro i; rw [hJ i]; ac_rfl
    rw [he, ← sum4ZPhi_mul_left]
    change ZPhi.ofInt 240 * S * S = ZPhi.ofInt 240 * (S * S)
    exact ZPhi.mul_assoc (ZPhi.ofInt 240) S S
  rw [hI]; rfl

/-! ## Section 5: Explicit 240-Vertex `2 * E_8` Root Shell 4-Design (`A(E_8) = 1`) -/

structure Vec8Int where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  deriving DecidableEq

def Vec8Int.coord (v : Vec8Int) : Fin 8 → Int
  | ⟨0, _⟩ => v.x0 | ⟨1, _⟩ => v.x1 | ⟨2, _⟩ => v.x2 | ⟨3, _⟩ => v.x3
  | ⟨4, _⟩ => v.x4 | ⟨5, _⟩ => v.x5 | ⟨6, _⟩ => v.x6 | ⟨7, _⟩ => v.x7

def Vec8Int.normSq (v : Vec8Int) : Int :=
  v.x0*v.x0 + v.x1*v.x1 + v.x2*v.x2 + v.x3*v.x3 +
  v.x4*v.x4 + v.x5*v.x5 + v.x6*v.x6 + v.x7*v.x7

def mkPairVec8 (a b : Nat) (sa sb : Int) : Vec8Int :=
  let c (t : Nat) : Int := (if t = a then sa else 0) + (if t = b then sb else 0)
  ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7⟩

/-- 112 `D_8`-type roots of `2 * E_8`: `±2 e_a ± 2 e_b` (`0 <= a < b < 8`). -/
def twoE8D8Part : List Vec8Int :=
  (List.range 8).flatMap fun a =>
    (List.range 8).flatMap fun b =>
      if a < b then
        [mkPairVec8 a b 2 2, mkPairVec8 a b 2 (-2), mkPairVec8 a b (-2) 2, mkPairVec8 a b (-2) (-2)]
      else []

/-- 128 spinor roots of `2 * E_8`: `(±1)^8` with an even number of `-1`s. -/
def twoE8SpinorPart : List Vec8Int :=
  let s : List Int := [1, -1]
  s.flatMap fun s0 => s.flatMap fun s1 => s.flatMap fun s2 => s.flatMap fun s3 =>
    s.flatMap fun s4 => s.flatMap fun s5 => s.flatMap fun s6 =>
      let prod := s0 * s1 * s2 * s3 * s4 * s5 * s6
      [⟨s0, s1, s2, s3, s4, s5, s6, prod⟩]

def twoE8Shell : List Vec8Int := twoE8D8Part ++ twoE8SpinorPart

def twoE8Alpha (i : Fin 8) : Int :=
  twoE8Shell.foldl (fun acc v => let c := v.coord i; acc + c * c * c * c) 0

def twoE8Beta (i j : Fin 8) : Int :=
  twoE8Shell.foldl (fun acc v => let ci := v.coord i; let cj := v.coord j; acc + ci * ci * cj * cj) 0

private def sumVec8Chunk (f : Vec8Int → Int) (L : List Vec8Int) : Int :=
  L.foldl (fun acc v => acc + f v) 0

private theorem sumVec8_foldl_shift (f : Vec8Int → Int) :
    ∀ (L : List Vec8Int) (init : Int),
      L.foldl (fun acc v => acc + f v) init = init + sumVec8Chunk f L
  | [], init => by simp [sumVec8Chunk]
  | x :: xs, init => by
    simp only [sumVec8Chunk, List.foldl_cons, Int.zero_add]
    rw [sumVec8_foldl_shift f xs (init + f x), sumVec8_foldl_shift f xs (f x)]; omega

private theorem sumVec8_append (f : Vec8Int → Int) (A B : List Vec8Int) :
    sumVec8Chunk f (A ++ B) = sumVec8Chunk f A + sumVec8Chunk f B := by
  simp only [sumVec8Chunk, List.foldl_append]
  exact sumVec8_foldl_shift f B _

private def sumVec8Split4 (f : Vec8Int → Int) (k : Nat) (L : List Vec8Int) : Int :=
  sumVec8Chunk f (L.take k) +
  sumVec8Chunk f ((L.drop k).take k) +
  sumVec8Chunk f ((L.drop (2 * k)).take k) +
  sumVec8Chunk f (L.drop (3 * k))

private theorem sumVec8_eq_split4 (f : Vec8Int → Int) (k : Nat) (L : List Vec8Int) :
    sumVec8Chunk f L = sumVec8Split4 f k L := by
  unfold sumVec8Split4
  have hk2 : k + k = 2 * k := by omega
  have hk3 : 2 * k + k = 3 * k := by omega
  calc sumVec8Chunk f L
      = sumVec8Chunk f (L.take k ++ L.drop k) := by rw [List.take_append_drop]
    _ = sumVec8Chunk f (L.take k) + sumVec8Chunk f (L.drop k) := sumVec8_append f _ _
    _ = sumVec8Chunk f (L.take k) + sumVec8Chunk f ((L.drop k).take k ++ (L.drop k).drop k) := by
        rw [List.take_append_drop]
    _ = sumVec8Chunk f (L.take k) + (sumVec8Chunk f ((L.drop k).take k) + sumVec8Chunk f (L.drop (2 * k))) := by
        rw [sumVec8_append, List.drop_drop, hk2]
    _ = sumVec8Chunk f (L.take k) + (sumVec8Chunk f ((L.drop k).take k) +
          sumVec8Chunk f ((L.drop (2 * k)).take k ++ (L.drop (2 * k)).drop k)) := by
        rw [List.take_append_drop]
    _ = sumVec8Chunk f (L.take k) + (sumVec8Chunk f ((L.drop k).take k) +
          (sumVec8Chunk f ((L.drop (2 * k)).take k) + sumVec8Chunk f (L.drop (3 * k)))) := by
        rw [sumVec8_append, List.drop_drop, hk3]
    _ = sumVec8Chunk f (L.take k) + sumVec8Chunk f ((L.drop k).take k) +
          sumVec8Chunk f ((L.drop (2 * k)).take k) + sumVec8Chunk f (L.drop (3 * k)) := by omega

/-- Direct verification over all 240 explicit integer vectors of `2 * E_8`:
    cardinality `240` (`112 + 128`), uniform `normSq = 8`, `alpha = 576`, `beta = 192`,
    `FourthMomentBalance`, and `alpha = 3 * beta` (`A(E_8) = 1`). -/
theorem e8_240_four_design_zener_isotropic :
    twoE8Shell.length = 240 ∧
    (twoE8Shell.all (fun v => decide (v.normSq = 8)) = true) ∧
    (∀ i : Fin 8, twoE8Alpha i = 576) ∧
    (∀ i j : Fin 8, i ≠ j → twoE8Beta i j = 192) ∧
    FourthMomentBalance 8 240 8 576 192 ∧
    (∀ i j : Fin 8, i ≠ j → twoE8Alpha i = 3 * twoE8Beta i j) := by
  have hlen1 : twoE8D8Part.length = 112 := by decide
  have hlen2 : twoE8SpinorPart.length = 128 := by simp [twoE8SpinorPart]
  have hlen : twoE8Shell.length = 240 := by
    simp only [twoE8Shell, List.length_append, hlen1, hlen2]
  have hnorm1 : twoE8D8Part.all (fun v => decide (v.normSq = 8)) = true := by decide
  have hnorm2 : twoE8SpinorPart.all (fun v => decide (v.normSq = 8)) = true := by
    rw [List.all_eq_true]
    intro v hv
    simp only [twoE8SpinorPart, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨s0, h0, s1, h1, s2, h2, s3, h3, s4, h4, s5, h5, s6, h6, rfl⟩
    have hsq : ∀ s : Int, s = 1 ∨ s = -1 → s * s = 1 := by intro s hs; rcases hs with rfl | rfl <;> rfl
    have hpsq : (s0 * s1 * s2 * s3 * s4 * s5 * s6) * (s0 * s1 * s2 * s3 * s4 * s5 * s6) = 1 := by
      have hre : (s0 * s1 * s2 * s3 * s4 * s5 * s6) * (s0 * s1 * s2 * s3 * s4 * s5 * s6) =
                 (s0 * s0) * (s1 * s1) * (s2 * s2) * (s3 * s3) * (s4 * s4) * (s5 * s5) * (s6 * s6) := by ac_rfl
      rw [hre, hsq s0 h0, hsq s1 h1, hsq s2 h2, hsq s3 h3, hsq s4 h4, hsq s5 h5, hsq s6 h6]; rfl
    simp only [decide_eq_true_eq, Vec8Int.normSq, hsq s0 h0, hsq s1 h1, hsq s2 h2, hsq s3 h3,
               hsq s4 h4, hsq s5 h5, hsq s6 h6, hpsq]
    rfl
  have hnorm : twoE8Shell.all (fun v => decide (v.normSq = 8)) = true := by
    simp only [twoE8Shell, List.all_append, hnorm1, hnorm2, Bool.and_self]
  have ha : ∀ i : Fin 8,
      sumVec8Split4 (fun v => let c := v.coord i; c * c * c * c) 28 twoE8D8Part +
      sumVec8Split4 (fun v => let c := v.coord i; c * c * c * c) 32 twoE8SpinorPart = 576 := by decide
  have hb : ∀ i j : Fin 8, i ≠ j →
      sumVec8Split4 (fun v => let ci := v.coord i; let cj := v.coord j; ci * ci * cj * cj) 28 twoE8D8Part +
      sumVec8Split4 (fun v => let ci := v.coord i; let cj := v.coord j; ci * ci * cj * cj) 32 twoE8SpinorPart = 192 := by decide
  have hA : ∀ i : Fin 8, twoE8Alpha i = 576 := by
    intro i
    change sumVec8Chunk (fun v => let c := v.coord i; c * c * c * c) (twoE8D8Part ++ twoE8SpinorPart) = 576
    rw [sumVec8_append, sumVec8_eq_split4 _ 28, sumVec8_eq_split4 _ 32]
    exact ha i
  have hB : ∀ i j : Fin 8, i ≠ j → twoE8Beta i j = 192 := by
    intro i j hij
    change sumVec8Chunk (fun v => let ci := v.coord i; let cj := v.coord j; ci * ci * cj * cj) (twoE8D8Part ++ twoE8SpinorPart) = 192
    rw [sumVec8_append, sumVec8_eq_split4 _ 28, sumVec8_eq_split4 _ 32]
    exact hb i j hij
  refine ⟨hlen, hnorm, hA, hB, ⟨by omega, by omega, by omega, by omega, by decide⟩, ?_⟩
  intro i j hij
  rw [hA i, hB i j hij]
  decide

/-- Duplicate-freeness of the complete 240-vector `2 * E_8` root shell (`twoE8D8Part` and
    `twoE8SpinorPart` are each duplicate-free and disjoint since `D_8` entries are even while
    spinor entries are `±1`). -/
theorem twoE8Shell_nodup : twoE8Shell.Nodup := by
  have hnd1 : twoE8D8Part.Nodup := listNoDup_sound twoE8D8Part (by decide +kernel)
  have hnd2 : twoE8SpinorPart.Nodup := listNoDup_sound twoE8SpinorPart (by decide +kernel)
  have heven : twoE8D8Part.all (fun v => decide (v.x0 % 2 = 0)) = true := by decide
  have hodd : twoE8SpinorPart.all (fun v => decide (v.x0 % 2 ≠ 0)) = true := by decide
  unfold twoE8Shell List.Nodup at *
  rw [List.pairwise_append]
  refine ⟨hnd1, hnd2, ?_⟩
  intro a ha b hb hab
  subst hab
  have h1 := of_decide_eq_true (List.all_eq_true.mp heven a ha)
  have h2 := of_decide_eq_true (List.all_eq_true.mp hodd a hb)
  exact h2 h1

/-- Analytical odd-moment vanishing on `2 * E_8`:
    - On the 112 `D_8` roots (scaled by 2), every coordinate sign flips independently.
    - On the 128 spinor roots `(±1)^8` (`prod s_r = 1`), any degree-4 monomial with odd multiplicity
      depends on at most 4 coordinates, leaving `>= 4` free coordinates whose parity absorbs any sign flip. -/
theorem e8_spinor_odd_moment_zero (i j k l : Fin 8)
    (hodd : OddMultiplicity4 i.val j.val k.val l.val) :
    twoE8SpinorPart.foldl (fun acc v => acc + v.coord i * v.coord j * v.coord k * v.coord l) 0 = 0 := by
  -- Proof outline: the spinor vectors are parametrized by 7 free signs `s0..s6` with the last
  -- coordinate equal to their product. An odd-multiplicity monomial has some free sign `s_r` (`r < 7`)
  -- occurring an odd number of times in total (counting the product coordinate), so the
  -- sign flip `s_r ↦ -s_r` negates the monomial and pairs the summands to `0`.
  have hparity : ∀ (a b c d : Nat), a < 8 → b < 8 → c < 8 → d < 8 → OddMultiplicity4 a b c d →
      let e (r : Nat) : Nat := (if a = r then 1 else 0) + (if b = r then 1 else 0) +
                               (if c = r then 1 else 0) + (if d = r then 1 else 0)
      ∃ r : Nat, r < 7 ∧ (e r + e 7) % 2 = 1 := by
    intro a b c d ha hb hc hd ho
    -- Since e 0 + ... + e 7 = 4 (even), if e 7 is odd then some r < 7 has e r even (sum odd);
    -- if e 7 is even, since OddMultiplicity4 holds, some r < 7 has e r odd (sum odd)!
    intro e
    -- Abstract f : Nat -> Nat so omega never unfolds `e` (instant, zero Classical.choice!).
    have habs : ∀ (f : Nat → Nat),
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 = 4 →
        (¬ (∀ r, r < 8 → f r % 2 = 0)) →
        ∃ r : Nat, r < 7 ∧ (f r + f 7) % 2 = 1 := by
      intro f hsum hnotall
      if h0 : (f 0 + f 7) % 2 = 1 then exact ⟨0, by omega, h0⟩
      else if h1 : (f 1 + f 7) % 2 = 1 then exact ⟨1, by omega, h1⟩
      else if h2 : (f 2 + f 7) % 2 = 1 then exact ⟨2, by omega, h2⟩
      else if h3 : (f 3 + f 7) % 2 = 1 then exact ⟨3, by omega, h3⟩
      else if h4 : (f 4 + f 7) % 2 = 1 then exact ⟨4, by omega, h4⟩
      else if h5 : (f 5 + f 7) % 2 = 1 then exact ⟨5, by omega, h5⟩
      else if h6 : (f 6 + f 7) % 2 = 1 then exact ⟨6, by omega, h6⟩
      else
        exfalso
        by_cases he7 : f 7 % 2 = 1
        · omega
        · apply hnotall
          intro r hr
          match r, hr with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => omega
          | _ + 8, hr => omega
    have hsum4 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 = 4 := by
      have h1' : ∀ t : Nat, t < 8 →
          (if t = 0 then 1 else 0) + (if t = 1 then 1 else 0) + (if t = 2 then 1 else 0) +
          (if t = 3 then 1 else 0) + (if t = 4 then 1 else 0) + (if t = 5 then 1 else 0) +
          (if t = 6 then 1 else 0) + (if t = 7 then 1 else 0) = 1 := by
        intro t ht
        match t, ht with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        | _ + 8, ht => omega
      have hsplit : ∀ (p0 p1 p2 p3 p4 p5 p6 p7 q0 q1 q2 q3 q4 q5 q6 q7
                       r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat),
          (p0 + q0 + r0 + s0) + (p1 + q1 + r1 + s1) + (p2 + q2 + r2 + s2) + (p3 + q3 + r3 + s3) +
          (p4 + q4 + r4 + s4) + (p5 + q5 + r5 + s5) + (p6 + q6 + r6 + s6) + (p7 + q7 + r7 + s7) =
          (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7) + (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7) +
          (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7) + (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7) := by
        intros; omega
      dsimp only [e]
      rw [hsplit, h1' a ha, h1' b hb, h1' c hc, h1' d hd]
    have hnotall : ¬ (∀ r, r < 8 → e r % 2 = 0) := by
      intro hev
      have hea := hev a ha; have heb := hev b hb; have hec := hev c hc; have hed := hev d hd
      dsimp only [e] at hea heb hec hed
      apply ho
      by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
      by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;>
      simp_all <;> omega
    exact habs e hsum4 hnotall
  -- Now since sum over {1, -1}^7 of s_0^{m_0} * ... * s_6^{m_6} factors as prod_{r<7} (1^{m_r} + (-1)^{m_r}),
  -- any odd exponent m_r = e r + e 7 makes factor (1 + (-1)) = 0!
  rcases hparity i.val j.val k.val l.val i.isLt j.isLt k.isLt l.isLt hodd with ⟨r, hr, hrodd⟩
  -- Factor the 7-fold sum explicitly!
  let e (t : Nat) : Nat := (if i.val = t then 1 else 0) + (if j.val = t then 1 else 0) +
                           (if k.val = t then 1 else 0) + (if l.val = t then 1 else 0)
  have hpow_sign : ∀ (s0 s1 s2 s3 s4 s5 s6 : Int),
      let v : Vec8Int := ⟨s0, s1, s2, s3, s4, s5, s6, s0 * s1 * s2 * s3 * s4 * s5 * s6⟩
      let ipow (x : Int) (m : Nat) : Int := if m % 2 = 0 then 1 else x
      (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
      (s4 = 1 ∨ s4 = -1) → (s5 = 1 ∨ s5 = -1) → (s6 = 1 ∨ s6 = -1) →
      v.coord i * v.coord j * v.coord k * v.coord l =
        ipow s0 (e 0 + e 7) * ipow s1 (e 1 + e 7) * ipow s2 (e 2 + e 7) * ipow s3 (e 3 + e 7) *
        ipow s4 (e 4 + e 7) * ipow s5 (e 5 + e 7) * ipow s6 (e 6 + e 7) := by
    intro s0 s1 s2 s3 s4 s5 s6 v ipow h0 h1 h2 h3 h4 h5 h6
    -- Evaluate coordinate-by-coordinate: each factor v.coord t is ipow s0 (dt0 + dt7) * ... * ipow s6 (dt6 + dt7)!
    have hcoord : ∀ (t : Fin 8),
        let d (m : Nat) : Nat := if t.val = m then 1 else 0
        v.coord t = ipow s0 (d 0 + d 7) * ipow s1 (d 1 + d 7) * ipow s2 (d 2 + d 7) *
                    ipow s3 (d 3 + d 7) * ipow s4 (d 4 + d 7) * ipow s5 (d 5 + d 7) * ipow s6 (d 6 + d 7) := by
      intro ⟨t, ht⟩
      match t, ht with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [v, Vec8Int.coord, ipow]
      | _ + 8, ht => omega
    have hipow_mul : ∀ (x : Int) (m1 m2 : Nat), (x = 1 ∨ x = -1) → ipow x m1 * ipow x m2 = ipow x (m1 + m2) := by
      intro x m1 m2 hx
      dsimp only [ipow]
      rcases hx with rfl | rfl <;>
      · by_cases h1' : m1 % 2 = 0 <;> by_cases h2' : m2 % 2 = 0
        · have hs : (m1 + m2) % 2 = 0 := by omega
          simp only [h1', h2', hs, ite_true]; rfl
        · have hs : ¬ ((m1 + m2) % 2 = 0) := by omega
          simp only [h1', h2', hs, ite_true, ite_false]; rfl
        · have hs : ¬ ((m1 + m2) % 2 = 0) := by omega
          simp only [h1', h2', hs, ite_true, ite_false]; rfl
        · have hs : (m1 + m2) % 2 = 0 := by omega
          simp only [h1', h2', hs, ite_true, ite_false]; rfl
    rw [hcoord i, hcoord j, hcoord k, hcoord l]
    dsimp only
    have hgroup4 : ∀ a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6 d0 d1 d2 d3 d4 d5 d6 : Int,
        (a0 * a1 * a2 * a3 * a4 * a5 * a6) * (b0 * b1 * b2 * b3 * b4 * b5 * b6) *
        (c0 * c1 * c2 * c3 * c4 * c5 * c6) * (d0 * d1 * d2 * d3 * d4 * d5 * d6) =
        (a0 * b0 * c0 * d0) * (a1 * b1 * c1 * d1) * (a2 * b2 * c2 * d2) *
        (a3 * b3 * c3 * d3) * (a4 * b4 * c4 * d4) * (a5 * b5 * c5 * d5) * (a6 * b6 * c6 * d6) := by
      intros; ac_rfl
    rw [hgroup4]
    repeat rw [hipow_mul s0 _ _ h0]
    repeat rw [hipow_mul s1 _ _ h1]
    repeat rw [hipow_mul s2 _ _ h2]
    repeat rw [hipow_mul s3 _ _ h3]
    repeat rw [hipow_mul s4 _ _ h4]
    repeat rw [hipow_mul s5 _ _ h5]
    repeat rw [hipow_mul s6 _ _ h6]
    have heq_exp : ∀ (m : Nat),
        (((if i.val = m then 1 else 0) + (if i.val = 7 then 1 else 0) +
          ((if j.val = m then 1 else 0) + (if j.val = 7 then 1 else 0))) +
         ((if k.val = m then 1 else 0) + (if k.val = 7 then 1 else 0))) +
        ((if l.val = m then 1 else 0) + (if l.val = 7 then 1 else 0)) = e m + e 7 := by
      intro m; dsimp only [e]; omega
    rw [heq_exp 0, heq_exp 1, heq_exp 2, heq_exp 3, heq_exp 4, heq_exp 5, heq_exp 6]
  -- Evaluate foldl over twoE8SpinorPart = prod_{m=0..6} (ipow 1 (e m + e 7) + ipow (-1) (e m + e 7))!
  let ipow (x : Int) (m : Nat) : Int := if m % 2 = 0 then 1 else x
  have hfact : ∀ (f : Int → Int → Int → Int → Int → Int → Int → Int),
      (twoE8SpinorPart.foldl (fun acc v => acc + f v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6) 0) =
      ([1, -1] : List Int).foldl (fun a0 s0 => a0 +
        ([1, -1] : List Int).foldl (fun a1 s1 => a1 +
          ([1, -1] : List Int).foldl (fun a2 s2 => a2 +
            ([1, -1] : List Int).foldl (fun a3 s3 => a3 +
              ([1, -1] : List Int).foldl (fun a4 s4 => a4 +
                ([1, -1] : List Int).foldl (fun a5 s5 => a5 +
                  ([1, -1] : List Int).foldl (fun a6 s6 => a6 + f s0 s1 s2 s3 s4 s5 s6) 0) 0) 0) 0) 0) 0) 0 := by
    intro f
    have hfl_add : ∀ (L : List Vec8Int) (init : Int) (g : Vec8Int → Int),
        L.foldl (fun acc v => acc + g v) init = init + L.foldl (fun acc v => acc + g v) 0 := by
      intro L; induction L with
      | nil => intro init g; simp
      | cons x xs ih =>
        intro init g; simp only [List.foldl_cons, Int.zero_add]
        rw [ih (init + g x) g, ih (g x) g]; omega
    have hfl_app : ∀ (A B : List Vec8Int) (g : Vec8Int → Int),
        (A ++ B).foldl (fun acc v => acc + g v) 0 =
        A.foldl (fun acc v => acc + g v) 0 + B.foldl (fun acc v => acc + g v) 0 := by
      intro A B g; rw [List.foldl_append, hfl_add]
    simp only [twoE8SpinorPart, List.flatMap_cons, List.flatMap_nil, List.append_nil, hfl_app,
               List.foldl_cons, List.foldl_nil, Int.zero_add]
  -- Use hpow_sign on each element of twoE8SpinorPart!
  have hsum_eq : twoE8SpinorPart.foldl (fun acc v => acc + v.coord i * v.coord j * v.coord k * v.coord l) 0 =
      twoE8SpinorPart.foldl (fun acc v => acc +
        ipow v.x0 (e 0 + e 7) * ipow v.x1 (e 1 + e 7) * ipow v.x2 (e 2 + e 7) * ipow v.x3 (e 3 + e 7) *
        ipow v.x4 (e 4 + e 7) * ipow v.x5 (e 5 + e 7) * ipow v.x6 (e 6 + e 7)) 0 := by
    have hcongr : ∀ (L : List Vec8Int) (init : Int) (f1 f2 : Vec8Int → Int),
        (∀ v ∈ L, f1 v = f2 v) →
        L.foldl (fun acc v => acc + f1 v) init = L.foldl (fun acc v => acc + f2 v) init := by
      intro L; induction L with
      | nil => intros; rfl
      | cons x xs ih =>
        intro init f1 f2 h; simp only [List.foldl_cons]
        rw [h x List.mem_cons_self]
        exact ih _ _ _ (fun v hv => h v (List.mem_cons_of_mem x hv))
    apply hcongr
    intro v hv
    simp only [twoE8SpinorPart, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨s0, h0, s1, h1, s2, h2, s3, h3, s4, h4, s5, h5, s6, h6, rfl⟩
    exact hpow_sign s0 s1 s2 s3 s4 s5 s6 h0 h1 h2 h3 h4 h5 h6
  rw [hsum_eq,
      hfact (fun x0 x1 x2 x3 x4 x5 x6 =>
        ipow x0 (e 0 + e 7) * ipow x1 (e 1 + e 7) * ipow x2 (e 2 + e 7) * ipow x3 (e 3 + e 7) *
        ipow x4 (e 4 + e 7) * ipow x5 (e 5 + e 7) * ipow x6 (e 6 + e 7))]
  -- Collapse the 7 nested 2-element sums to the product of 7 factors (ipow 1 m + ipow (-1) m)!
  have hfold_prod : ∀ (g0 g1 g2 g3 g4 g5 g6 : Int → Int),
      ([1, -1] : List Int).foldl (fun a0 s0 => a0 +
        ([1, -1] : List Int).foldl (fun a1 s1 => a1 +
          ([1, -1] : List Int).foldl (fun a2 s2 => a2 +
            ([1, -1] : List Int).foldl (fun a3 s3 => a3 +
              ([1, -1] : List Int).foldl (fun a4 s4 => a4 +
                ([1, -1] : List Int).foldl (fun a5 s5 => a5 +
                  ([1, -1] : List Int).foldl (fun a6 s6 => a6 +
                    g0 s0 * g1 s1 * g2 s2 * g3 s3 * g4 s4 * g5 s5 * g6 s6) 0) 0) 0) 0) 0) 0) 0 =
      (g0 1 + g0 (-1)) * (g1 1 + g1 (-1)) * (g2 1 + g2 (-1)) * (g3 1 + g3 (-1)) *
      (g4 1 + g4 (-1)) * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1)) := by
    intro g0 g1 g2 g3 g4 g5 g6
    have step : ∀ (c : Int) (g : Int → Int),
        ([1, -1] : List Int).foldl (fun a s => a + c * g s) 0 = c * (g 1 + g (-1)) := by
      intro c g; simp only [List.foldl_cons, List.foldl_nil, Int.zero_add, Int.mul_add]
    simp only [step]
    have s5 : ∀ c : Int, ([1, -1] : List Int).foldl (fun a s => a + c * g5 s * (g6 1 + g6 (-1))) 0 =
        c * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1)) := by
      intro c; simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
      rw [← Int.add_mul, ← Int.mul_add]
    have s4 : ∀ c : Int, ([1, -1] : List Int).foldl (fun a s => a + c * g4 s * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1))) 0 =
        c * (g4 1 + g4 (-1)) * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1)) := by
      intro c; simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
      rw [← Int.add_mul, ← Int.add_mul, ← Int.mul_add]
    have s3 : ∀ c : Int, ([1, -1] : List Int).foldl (fun a s => a + c * g3 s * (g4 1 + g4 (-1)) * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1))) 0 =
        c * (g3 1 + g3 (-1)) * (g4 1 + g4 (-1)) * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1)) := by
      intro c; simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
      rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.mul_add]
    have s2 : ∀ c : Int, ([1, -1] : List Int).foldl (fun a s => a + c * g2 s * (g3 1 + g3 (-1)) * (g4 1 + g4 (-1)) * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1))) 0 =
        c * (g2 1 + g2 (-1)) * (g3 1 + g3 (-1)) * (g4 1 + g4 (-1)) * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1)) := by
      intro c; simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
      rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.mul_add]
    have s1 : ∀ c : Int, ([1, -1] : List Int).foldl (fun a s => a + c * g1 s * (g2 1 + g2 (-1)) * (g3 1 + g3 (-1)) * (g4 1 + g4 (-1)) * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1))) 0 =
        c * (g1 1 + g1 (-1)) * (g2 1 + g2 (-1)) * (g3 1 + g3 (-1)) * (g4 1 + g4 (-1)) * (g5 1 + g5 (-1)) * (g6 1 + g6 (-1)) := by
      intro c; simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
      rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.mul_add]
    simp only [s5, s4, s3, s2, s1]
    simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
    rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul]
  have htop := hfold_prod (fun s => ipow s (e 0 + e 7)) (fun s => ipow s (e 1 + e 7))
                          (fun s => ipow s (e 2 + e 7)) (fun s => ipow s (e 3 + e 7))
                          (fun s => ipow s (e 4 + e 7)) (fun s => ipow s (e 5 + e 7))
                          (fun s => ipow s (e 6 + e 7))
  rw [htop]
  have hodd_zero : ∀ m, m % 2 = 1 → ipow 1 m + ipow (-1) m = 0 := by
    intro m hm; simp [ipow, show m % 2 ≠ 0 by omega]
  change (e r + e 7) % 2 = 1 at hrodd
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hodd_zero _ hrodd]

private theorem sumVec8Chunk_eq_listSumInt (f : Vec8Int → Int) (L : List Vec8Int) :
    sumVec8Chunk f L = listSumInt f L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumVec8Chunk, List.foldl_cons, Int.zero_add, listSumInt]
    rw [sumVec8_foldl_shift f xs (f x), ih]

private theorem mkPairVec8_coord (a b : Nat) (sa sb : Int) (t : Fin 8) :
    (mkPairVec8 a b sa sb).coord t = (if t.val = a then sa else 0) + (if t.val = b then sb else 0) := by
  rcases t with ⟨tv, htv⟩
  match tv, htv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- Complete combined odd 4th-moment vanishing on ALL 240 roots of `twoE8Shell = twoE8D8Part ++ twoE8SpinorPart`. -/
theorem e8_odd_moment_zero (i j k l : Fin 8)
    (hodd : OddMultiplicity4 i.val j.val k.val l.val) :
    twoE8Shell.foldl (fun acc v => acc + v.coord i * v.coord j * v.coord k * v.coord l) 0 = 0 := by
  change sumVec8Chunk (fun v => v.coord i * v.coord j * v.coord k * v.coord l) (twoE8D8Part ++ twoE8SpinorPart) = 0
  rw [sumVec8_append]
  have hspin : sumVec8Chunk (fun v => v.coord i * v.coord j * v.coord k * v.coord l) twoE8SpinorPart = 0 :=
    e8_spinor_odd_moment_zero i j k l hodd
  have hd8 : sumVec8Chunk (fun v => v.coord i * v.coord j * v.coord k * v.coord l) twoE8D8Part = 0 := by
    rw [sumVec8Chunk_eq_listSumInt]
    unfold twoE8D8Part
    rw [listSumInt_flatMap]
    have houter : ∀ a ∈ List.range 8,
        listSumInt (fun v => v.coord i * v.coord j * v.coord k * v.coord l)
          ((List.range 8).flatMap fun b =>
            if a < b then
              [mkPairVec8 a b 2 2, mkPairVec8 a b 2 (-2), mkPairVec8 a b (-2) 2, mkPairVec8 a b (-2) (-2)]
            else []) = 0 := by
      intro a _
      rw [listSumInt_flatMap]
      have hinner : ∀ b ∈ List.range 8,
          listSumInt (fun v => v.coord i * v.coord j * v.coord k * v.coord l)
            (if a < b then
              [mkPairVec8 a b 2 2, mkPairVec8 a b 2 (-2), mkPairVec8 a b (-2) 2, mkPairVec8 a b (-2) (-2)]
            else []) = 0 := by
        intro b _
        by_cases hab : a < b
        · simp only [hab, ite_true, listSumInt, mkPairVec8_coord]
          have hc2 : ∀ (sa sb : Int) (t : Fin 8),
              (if t.val = a then 2 * sa else 0) + (if t.val = b then 2 * sb else 0) =
              2 * ((if t.val = a then sa else 0) + (if t.val = b then sb else 0)) := by
            intro sa sb t
            split <;> split <;> omega
          have hpair := dnPairContrib_odd_zero a b i.val j.val k.val l.val hab hodd
          unfold dnPairContrib at hpair
          simp only [List.foldl_cons, List.foldl_nil, Int.zero_add] at hpair
          have hmul16 : ∀ (x y z w : Int),
              (2 * x) * (2 * y) * (2 * z) * (2 * w) = 16 * (x * y * z * w) := by
            intro x y z w
            have e : (2 * x) * (2 * y) * (2 * z) * (2 * w) = (2 * 2 * 2 * 2) * (x * y * z * w) := by ac_rfl
            rw [e]; rfl
          change
            ((if i.val = a then 2 * 1 else 0) + (if i.val = b then 2 * 1 else 0)) *
            ((if j.val = a then 2 * 1 else 0) + (if j.val = b then 2 * 1 else 0)) *
            ((if k.val = a then 2 * 1 else 0) + (if k.val = b then 2 * 1 else 0)) *
            ((if l.val = a then 2 * 1 else 0) + (if l.val = b then 2 * 1 else 0)) +
            (((if i.val = a then 2 * 1 else 0) + (if i.val = b then 2 * (-1) else 0)) *
             ((if j.val = a then 2 * 1 else 0) + (if j.val = b then 2 * (-1) else 0)) *
             ((if k.val = a then 2 * 1 else 0) + (if k.val = b then 2 * (-1) else 0)) *
             ((if l.val = a then 2 * 1 else 0) + (if l.val = b then 2 * (-1) else 0)) +
             (((if i.val = a then 2 * (-1) else 0) + (if i.val = b then 2 * 1 else 0)) *
              ((if j.val = a then 2 * (-1) else 0) + (if j.val = b then 2 * 1 else 0)) *
              ((if k.val = a then 2 * (-1) else 0) + (if k.val = b then 2 * 1 else 0)) *
              ((if l.val = a then 2 * (-1) else 0) + (if l.val = b then 2 * 1 else 0)) +
              (((if i.val = a then 2 * (-1) else 0) + (if i.val = b then 2 * (-1) else 0)) *
               ((if j.val = a then 2 * (-1) else 0) + (if j.val = b then 2 * (-1) else 0)) *
               ((if k.val = a then 2 * (-1) else 0) + (if k.val = b then 2 * (-1) else 0)) *
               ((if l.val = a then 2 * (-1) else 0) + (if l.val = b then 2 * (-1) else 0)) + 0))) = 0
          simp only [hc2, hmul16]
          omega
        · simp [hab, listSumInt]
      rw [listSumInt_congr hinner, listSumInt_range, sumFinInt_zero]
    rw [listSumInt_congr houter, listSumInt_range, sumFinInt_zero]
  rw [hd8, hspin]; rfl

/-- Coordinate list view of `Vec8Int` for bridging into `shellMoment4` and `shell_quartic_sum`. -/
def Vec8Int.toList (v : Vec8Int) : List Int :=
  [v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7]

private theorem vcoord_vec8_toList (v : Vec8Int) (i : Fin 8) :
    vcoord v.toList i.val = v.coord i := by
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- Full fourth-moment tensor equality on the explicit 240-vector `2 * E_8` root shell
    (all `8^4 = 4,096` index tuples discharged directly from `e8_240_four_design_zener_isotropic`
    and `e8_odd_moment_zero`). -/
theorem e8_shell_moments :
    ∀ i j k l, i < 8 → j < 8 → k < 8 → l < 8 →
      shellMoment4 (twoE8Shell.map Vec8Int.toList) i j k l = isoMoment4 576 192 i j k l := by
  intro i j k l hi hj hk hl
  let fi : Fin 8 := ⟨i, hi⟩
  let fj : Fin 8 := ⟨j, hj⟩
  let fk : Fin 8 := ⟨k, hk⟩
  let fl : Fin 8 := ⟨l, hl⟩
  have hbridge : shellMoment4 (twoE8Shell.map Vec8Int.toList) i j k l =
      sumVec8Chunk (fun v => v.coord fi * v.coord fj * v.coord fk * v.coord fl) twoE8Shell := by
    unfold shellMoment4
    rw [listSumInt_map, ← sumVec8Chunk_eq_listSumInt]
    congr 1; funext v
    rw [vcoord_vec8_toList v fi, vcoord_vec8_toList v fj, vcoord_vec8_toList v fk, vcoord_vec8_toList v fl]
  rw [hbridge]
  have hA := e8_240_four_design_zener_isotropic.2.2.1
  have hB := e8_240_four_design_zener_isotropic.2.2.2.1
  by_cases h1 : i = j ∧ k = l
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hik : i = k
    · subst hik
      rw [isoMoment4_iiii]; exact hA fi
    · have hne : fi ≠ fk := fun h => hik (congrArg Fin.val h)
      have hre : (fun v : Vec8Int => v.coord fi * v.coord fi * v.coord fk * v.coord fk) =
          (fun v : Vec8Int => let ci := v.coord fi; let cj := v.coord fk; ci * ci * cj * cj) := rfl
      rw [hre, isoMoment4_iijj _ _ i k hik]; exact hB fi fk hne
  · by_cases h2 : i = k ∧ j = l
    · rcases h2 with ⟨rfl, rfl⟩
      have hij : i ≠ j := fun h => h1 ⟨h, h⟩
      have hne : fi ≠ fj := fun h => hij (congrArg Fin.val h)
      have hre : (fun v : Vec8Int => v.coord fi * v.coord fj * v.coord fi * v.coord fj) =
          (fun v : Vec8Int => let ci := v.coord fi; let cj := v.coord fj; ci * ci * cj * cj) := by
        funext v; dsimp only; ac_rfl
      rw [hre]
      unfold isoMoment4 kron
      simp only [hij, Ne.symm hij, ite_true, ite_false, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
      exact hB fi fj hne
    · by_cases h3 : i = l ∧ j = k
      · rcases h3 with ⟨rfl, rfl⟩
        have hij : i ≠ j := fun h => h1 ⟨h, h.symm⟩
        have hne : fi ≠ fj := fun h => hij (congrArg Fin.val h)
        have hre : (fun v : Vec8Int => v.coord fi * v.coord fj * v.coord fj * v.coord fi) =
            (fun v : Vec8Int => let ci := v.coord fi; let cj := v.coord fj; ci * ci * cj * cj) := by
          funext v; dsimp only; ac_rfl
        rw [hre]
        unfold isoMoment4 kron
        simp only [hij, Ne.symm hij, ite_true, ite_false, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
        exact hB fi fj hne
      · have hodd : OddMultiplicity4 fi.val fj.val fk.val fl.val := by
          unfold OddMultiplicity4; intro h; rcases h with h | h | h
          · exact h1 h
          · exact h2 h
          · exact h3 h
        have hz := e8_odd_moment_zero fi fj fk fl hodd
        rw [show sumVec8Chunk (fun v => v.coord fi * v.coord fj * v.coord fk * v.coord fl) twoE8Shell = 0 from hz]
        unfold isoMoment4 kron
        by_cases hij : i = j <;> by_cases hkl : k = l <;>
        by_cases hik : i = k <;> by_cases hjl : j = l <;>
        by_cases hil : i = l <;> by_cases hjk : j = k <;>
        simp_all

/-- Full directional quartic rotational isotropy on the explicit 240-vector `2 * E_8` root shell:
    `sum_{v in 2 * E_8} <v, u>^4 = 576 * ||u||^4` for EVERY direction `u : Nat → Int`. -/
theorem e8_quartic_isotropic (u : Nat → Int) :
    listSumInt (fun v => dotN 8 v u * dotN 8 v u * dotN 8 v u * dotN 8 v u)
      (twoE8Shell.map Vec8Int.toList) = 576 * (sumSq 8 u * sumSq 8 u) := by
  rw [shell_quartic_sum 8 (twoE8Shell.map Vec8Int.toList) 576 192 e8_shell_moments u]
  have h1 : (3 : Int) * 192 = 576 := rfl
  have h2 : (576 : Int) - 576 = 0 := rfl
  rw [h1, h2, Int.zero_mul, Int.add_zero]

/-- Degrees 1, 2, and 3 on the explicit 240-vector `2 * E_8` root shell:
    degrees 1 and 3 vanish by central negation symmetry (`v ↦ -v`), and degree 2 is isotropic
    (`240 * ||u||^2`) for EVERY direction `u : Nat → Int`. -/
theorem e8_degrees_1_2_3 (u : Nat → Int) :
    listSumInt (fun v => dotN 8 v u) (twoE8Shell.map Vec8Int.toList) = 0 ∧
    listSumInt (fun v => dotN 8 v u * dotN 8 v u) (twoE8Shell.map Vec8Int.toList) = 240 * sumSq 8 u ∧
    listSumInt (fun v => dotN 8 v u * dotN 8 v u * dotN 8 v u) (twoE8Shell.map Vec8Int.toList) = 0 := by
  let negV (v : Vec8Int) : Vec8Int := ⟨-v.x0, -v.x1, -v.x2, -v.x3, -v.x4, -v.x5, -v.x6, -v.x7⟩
  have hneg_dot : ∀ v : Vec8Int, dotN 8 (negV v).toList u = -dotN 8 v.toList u := by
    intro v
    have h0 : vcoord (negV v).toList 0 = -v.x0 := rfl
    have h1 : vcoord (negV v).toList 1 = -v.x1 := rfl
    have h2 : vcoord (negV v).toList 2 = -v.x2 := rfl
    have h3 : vcoord (negV v).toList 3 = -v.x3 := rfl
    have h4 : vcoord (negV v).toList 4 = -v.x4 := rfl
    have h5 : vcoord (negV v).toList 5 = -v.x5 := rfl
    have h6 : vcoord (negV v).toList 6 = -v.x6 := rfl
    have h7 : vcoord (negV v).toList 7 = -v.x7 := rfl
    have g0 : vcoord v.toList 0 = v.x0 := rfl
    have g1 : vcoord v.toList 1 = v.x1 := rfl
    have g2 : vcoord v.toList 2 = v.x2 := rfl
    have g3 : vcoord v.toList 3 = v.x3 := rfl
    have g4 : vcoord v.toList 4 = v.x4 := rfl
    have g5 : vcoord v.toList 5 = v.x5 := rfl
    have g6 : vcoord v.toList 6 = v.x6 := rfl
    have g7 : vcoord v.toList 7 = v.x7 := rfl
    simp only [dotN, sumFinInt, h0, h1, h2, h3, h4, h5, h6, h7,
               g0, g1, g2, g3, g4, g5, g6, g7, Int.neg_mul]
    omega
  have hneg_symm : ∀ f : Vec8Int → Int,
      listSumInt (fun v => f (negV v)) twoE8Shell = listSumInt f twoE8Shell := by
    intro f
    unfold twoE8Shell
    rw [listSumInt_append, listSumInt_append]
    have hd8 : listSumInt (fun v => f (negV v)) twoE8D8Part = listSumInt f twoE8D8Part := by
      unfold twoE8D8Part
      rw [listSumInt_flatMap, listSumInt_flatMap]
      apply listSumInt_congr; intro a _
      rw [listSumInt_flatMap, listSumInt_flatMap]
      apply listSumInt_congr; intro b _
      by_cases hab : a < b
      · simp only [hab, ite_true, listSumInt]
        have hmk : ∀ sa sb : Int, negV (mkPairVec8 a b sa sb) = mkPairVec8 a b (-sa) (-sb) := by
          intro sa sb
          unfold negV mkPairVec8
          have hc : ∀ t : Nat, -((if t = a then sa else 0) + (if t = b then sb else 0)) =
              (if t = a then -sa else 0) + (if t = b then -sb else 0) := by
            intro t
            split <;> split <;> omega
          simp only [hc]
        rw [hmk 2 2, hmk 2 (-2), hmk (-2) 2, hmk (-2) (-2)]
        simp only [Int.neg_neg]; omega
      · simp [hab, listSumInt]
    have hspin : listSumInt (fun v => f (negV v)) twoE8SpinorPart = listSumInt f twoE8SpinorPart := by
      have hflip : ∀ (g : Int → Int), listSumInt (fun s => g (-s)) [1, -1] = listSumInt g [1, -1] := by
        intro g; simp only [listSumInt, Int.neg_neg]; omega
      have hsing : ∀ (g : Vec8Int → Int) (v : Vec8Int), listSumInt g [v] = g v := by
        intro g v; simp [listSumInt]
      unfold twoE8SpinorPart
      simp only [listSumInt_flatMap, hsing]
      have hprod_neg : ∀ s0 s1 s2 s3 s4 s5 s6 : Int,
          (-s0) * (-s1) * (-s2) * (-s3) * (-s4) * (-s5) * (-s6) =
          -(s0 * s1 * s2 * s3 * s4 * s5 * s6) := by
        intro s0 s1 s2 s3 s4 s5 s6
        simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have h7 : ∀ s0 s1 s2 s3 s4 s5 : Int,
          listSumInt (fun s6 => f (negV ⟨s0, s1, s2, s3, s4, s5, s6, s0 * s1 * s2 * s3 * s4 * s5 * s6⟩)) [1, -1] =
          listSumInt (fun s6 => f ⟨-s0, -s1, -s2, -s3, -s4, -s5, s6, (-s0) * (-s1) * (-s2) * (-s3) * (-s4) * (-s5) * s6⟩) [1, -1] := by
        intro s0 s1 s2 s3 s4 s5
        rw [← hflip (fun s6 => f ⟨-s0, -s1, -s2, -s3, -s4, -s5, s6, (-s0) * (-s1) * (-s2) * (-s3) * (-s4) * (-s5) * s6⟩)]
        apply listSumInt_congr; intro s6 _
        dsimp only [negV]; rw [hprod_neg]
      have h6 : ∀ s0 s1 s2 s3 s4 : Int,
          listSumInt (fun s5 => listSumInt (fun s6 => f (negV ⟨s0, s1, s2, s3, s4, s5, s6, s0 * s1 * s2 * s3 * s4 * s5 * s6⟩)) [1, -1]) [1, -1] =
          listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, -s1, -s2, -s3, -s4, s5, s6, (-s0) * (-s1) * (-s2) * (-s3) * (-s4) * s5 * s6⟩) [1, -1]) [1, -1] := by
        intro s0 s1 s2 s3 s4
        rw [listSumInt_congr (fun s5 _ => h7 s0 s1 s2 s3 s4 s5)]
        exact hflip (fun s5 => listSumInt (fun s6 => f ⟨-s0, -s1, -s2, -s3, -s4, s5, s6, (-s0) * (-s1) * (-s2) * (-s3) * (-s4) * s5 * s6⟩) [1, -1])
      have h5 : ∀ s0 s1 s2 s3 : Int,
          listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f (negV ⟨s0, s1, s2, s3, s4, s5, s6, s0 * s1 * s2 * s3 * s4 * s5 * s6⟩)) [1, -1]) [1, -1]) [1, -1] =
          listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, -s1, -s2, -s3, s4, s5, s6, (-s0) * (-s1) * (-s2) * (-s3) * s4 * s5 * s6⟩) [1, -1]) [1, -1]) [1, -1] := by
        intro s0 s1 s2 s3
        rw [listSumInt_congr (fun s4 _ => h6 s0 s1 s2 s3 s4)]
        exact hflip (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, -s1, -s2, -s3, s4, s5, s6, (-s0) * (-s1) * (-s2) * (-s3) * s4 * s5 * s6⟩) [1, -1]) [1, -1])
      have h4 : ∀ s0 s1 s2 : Int,
          listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f (negV ⟨s0, s1, s2, s3, s4, s5, s6, s0 * s1 * s2 * s3 * s4 * s5 * s6⟩)) [1, -1]) [1, -1]) [1, -1]) [1, -1] =
          listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, -s1, -s2, s3, s4, s5, s6, (-s0) * (-s1) * (-s2) * s3 * s4 * s5 * s6⟩) [1, -1]) [1, -1]) [1, -1]) [1, -1] := by
        intro s0 s1 s2
        rw [listSumInt_congr (fun s3 _ => h5 s0 s1 s2 s3)]
        exact hflip (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, -s1, -s2, s3, s4, s5, s6, (-s0) * (-s1) * (-s2) * s3 * s4 * s5 * s6⟩) [1, -1]) [1, -1]) [1, -1])
      have h3 : ∀ s0 s1 : Int,
          listSumInt (fun s2 => listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f (negV ⟨s0, s1, s2, s3, s4, s5, s6, s0 * s1 * s2 * s3 * s4 * s5 * s6⟩)) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1] =
          listSumInt (fun s2 => listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, -s1, s2, s3, s4, s5, s6, (-s0) * (-s1) * s2 * s3 * s4 * s5 * s6⟩) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1] := by
        intro s0 s1
        rw [listSumInt_congr (fun s2 _ => h4 s0 s1 s2)]
        exact hflip (fun s2 => listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, -s1, s2, s3, s4, s5, s6, (-s0) * (-s1) * s2 * s3 * s4 * s5 * s6⟩) [1, -1]) [1, -1]) [1, -1]) [1, -1])
      have h2 : ∀ s0 : Int,
          listSumInt (fun s1 => listSumInt (fun s2 => listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f (negV ⟨s0, s1, s2, s3, s4, s5, s6, s0 * s1 * s2 * s3 * s4 * s5 * s6⟩)) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1] =
          listSumInt (fun s1 => listSumInt (fun s2 => listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, s1, s2, s3, s4, s5, s6, (-s0) * s1 * s2 * s3 * s4 * s5 * s6⟩) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1] := by
        intro s0
        rw [listSumInt_congr (fun s1 _ => h3 s0 s1)]
        exact hflip (fun s1 => listSumInt (fun s2 => listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨-s0, s1, s2, s3, s4, s5, s6, (-s0) * s1 * s2 * s3 * s4 * s5 * s6⟩) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1])
      rw [listSumInt_congr (fun s0 _ => h2 s0)]
      exact hflip (fun s0 => listSumInt (fun s1 => listSumInt (fun s2 => listSumInt (fun s3 => listSumInt (fun s4 => listSumInt (fun s5 => listSumInt (fun s6 => f ⟨s0, s1, s2, s3, s4, s5, s6, s0 * s1 * s2 * s3 * s4 * s5 * s6⟩) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1]) [1, -1])
    rw [hd8, hspin]
  have hm2 : ∀ i j : Fin 8,
      sumVec8Split4 (fun v => v.coord i * v.coord j) 28 twoE8D8Part +
      sumVec8Split4 (fun v => v.coord i * v.coord j) 32 twoE8SpinorPart =
      if i = j then 240 else 0 := by decide
  have hm2_all : ∀ i j : Nat, i < 8 → j < 8 →
      listSumInt (fun v => vcoord v.toList i * vcoord v.toList j) twoE8Shell = 240 * kron i j := by
    intro i j hi hj
    rw [← sumVec8Chunk_eq_listSumInt]
    have hre : (fun v : Vec8Int => vcoord v.toList i * vcoord v.toList j) =
        (fun v : Vec8Int => v.coord ⟨i, hi⟩ * v.coord ⟨j, hj⟩) := by
      funext v; rw [vcoord_vec8_toList v ⟨i, hi⟩, vcoord_vec8_toList v ⟨j, hj⟩]
    rw [hre]
    change sumVec8Chunk (fun v : Vec8Int => v.coord ⟨i, hi⟩ * v.coord ⟨j, hj⟩) (twoE8D8Part ++ twoE8SpinorPart) = _
    rw [sumVec8_append, sumVec8_eq_split4 _ 28, sumVec8_eq_split4 _ 32, hm2 ⟨i, hi⟩ ⟨j, hj⟩]
    unfold kron
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i, hi⟩ : Fin 8) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
      simp [hij, hne]
  refine ⟨?_, ?_, ?_⟩
  · rw [listSumInt_map]
    apply listSumInt_eq_zero_of_neg_self
    have h1 := hneg_symm (fun v => dotN 8 v.toList u)
    simpa only [hneg_dot] using h1
  · rw [listSumInt_map]
    have hexp : ∀ v : Vec8Int, dotN 8 v.toList u * dotN 8 v.toList u =
        sumFinInt 8 (fun i => u i * sumFinInt 8 (fun j => u j * (vcoord v.toList i * vcoord v.toList j))) := by
      intro v
      have hp : ∀ c : Int, c * dotN 8 v.toList u = sumFinInt 8 (fun j => u j * (c * vcoord v.toList j)) := by
        intro c; unfold dotN; rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro j _; ac_rfl
      have hsq : dotN 8 v.toList u * dotN 8 v.toList u =
          sumFinInt 8 (fun i => u i * (vcoord v.toList i * dotN 8 v.toList u)) := by
        have hdot : dotN 8 v.toList u * dotN 8 v.toList u =
            sumFinInt 8 (fun i => vcoord v.toList i * u i * dotN 8 v.toList u) := by
          unfold dotN; rw [← sumFinInt_mul_right]
        rw [hdot]; apply sumFinInt_congr; intro i _; ac_rfl
      rw [hsq]; apply sumFinInt_congr; intro i _; rw [hp (vcoord v.toList i)]
    have hfun : (fun v : Vec8Int => dotN 8 v.toList u * dotN 8 v.toList u) =
        (fun v : Vec8Int => sumFinInt 8 (fun i => u i * sumFinInt 8 (fun j =>
          u j * (vcoord v.toList i * vcoord v.toList j)))) := funext hexp
    rw [hfun, listSumInt_sumFinInt]
    have hpull : sumFinInt 8 (fun i => listSumInt (fun v => u i * sumFinInt 8 (fun j =>
        u j * (vcoord v.toList i * vcoord v.toList j))) twoE8Shell) =
        sumFinInt 8 (fun i => 240 * (u i * u i)) := by
      apply sumFinInt_congr; intro i hi
      rw [listSumInt_mul_left, listSumInt_sumFinInt]
      have hj : sumFinInt 8 (fun j => listSumInt (fun v => u j * (vcoord v.toList i * vcoord v.toList j)) twoE8Shell) =
          sumFinInt 8 (fun j => kron i j * (240 * u j)) := by
        apply sumFinInt_congr; intro j hj
        rw [listSumInt_mul_left, hm2_all i j hi hj]
        unfold kron
        by_cases hij : i = j
        · subst hij; simp; ac_rfl
        · simp [hij]
      rw [hj, sumFinInt_kron]; simp [hi]; ac_rfl
    rw [hpull, sumFinInt_mul_left]; rfl
  · rw [listSumInt_map]
    apply listSumInt_eq_zero_of_neg_self
    have h3 := hneg_symm (fun v => dotN 8 v.toList u * dotN 8 v.toList u * dotN 8 v.toList u)
    have hneg3 : ∀ v : Vec8Int,
        dotN 8 (negV v).toList u * dotN 8 (negV v).toList u * dotN 8 (negV v).toList u =
        -(dotN 8 v.toList u * dotN 8 v.toList u * dotN 8 v.toList u) := by
      intro v; rw [hneg_dot]; simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simpa only [hneg3] using h3

/-! ## Section 6: Concrete `[24, 12, 8]` Golay Code `G_24` & Conway-Sloane `Lambda_24` Shape Formula Evaluation -/

/-- 24-bit codeword as a flat 24-Bool inductive for blazing-fast axiom-free kernel reduction. -/
inductive W24 where
  | mk (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : Bool)
  deriving DecidableEq

def W24.zero : W24 :=
  .mk false false false false false false false false false false false false
      false false false false false false false false false false false false

def W24.xor : W24 → W24 → W24
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23,
    .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 =>
    .mk (a0 != c0) (a1 != c1) (a2 != c2) (a3 != c3) (a4 != c4) (a5 != c5)
        (a6 != c6) (a7 != c7) (a8 != c8) (a9 != c9) (a10 != c10) (a11 != c11)
        (a12 != c12) (a13 != c13) (a14 != c14) (a15 != c15) (a16 != c16) (a17 != c17)
        (a18 != c18) (a19 != c19) (a20 != c20) (a21 != c21) (a22 != c22) (a23 != c23)

def W24.and : W24 → W24 → W24
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23,
    .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 =>
    .mk (a0 && c0) (a1 && c1) (a2 && c2) (a3 && c3) (a4 && c4) (a5 && c5)
        (a6 && c6) (a7 && c7) (a8 && c8) (a9 && c9) (a10 && c10) (a11 && c11)
        (a12 && c12) (a13 && c13) (a14 && c14) (a15 && c15) (a16 && c16) (a17 && c17)
        (a18 && c18) (a19 && c19) (a20 && c20) (a21 && c21) (a22 && c22) (a23 && c23)

@[inline] private def b2n (b : Bool) : Nat := if b then 1 else 0

def W24.wt : W24 → Nat
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
    b2n a0 + b2n a1 + b2n a2 + b2n a3 + b2n a4 + b2n a5 +
    b2n a6 + b2n a7 + b2n a8 + b2n a9 + b2n a10 + b2n a11 +
    b2n a12 + b2n a13 + b2n a14 + b2n a15 + b2n a16 + b2n a17 +
    b2n a18 + b2n a19 + b2n a20 + b2n a21 + b2n a22 + b2n a23

def W24.bit (x : W24) (i : Fin 24) : Bool :=
  match x, i.val with
  | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23, k =>
    match k with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5
    | 6 => b6 | 7 => b7 | 8 => b8 | 9 => b9 | 10 => b10 | 11 => b11
    | 12 => b12 | 13 => b13 | 14 => b14 | 15 => b15 | 16 => b16 | 17 => b17
    | 18 => b18 | 19 => b19 | 20 => b20 | 21 => b21 | 22 => b22 | _ => b23

/-- Order-11 cyclic shift automorphism `sigma` of `[I_12 | B]`: fixes bits 0 and 12,
    shifts `1 -> 2 -> ... -> 11 -> 1` and `13 -> 14 -> ... -> 23 -> 13`. -/
def W24.shift11 : W24 → W24
  | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 =>
    .mk b0 b11 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b12 b23 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22

def shift11Idx (i : Fin 24) : Fin 24 :=
  match i.val with
  | 0  => ⟨0, by omega⟩  | 1  => ⟨2, by omega⟩  | 2  => ⟨3, by omega⟩  | 3  => ⟨4, by omega⟩
  | 4  => ⟨5, by omega⟩  | 5  => ⟨6, by omega⟩  | 6  => ⟨7, by omega⟩  | 7  => ⟨8, by omega⟩
  | 8  => ⟨9, by omega⟩  | 9  => ⟨10, by omega⟩ | 10 => ⟨11, by omega⟩ | 11 => ⟨1, by omega⟩
  | 12 => ⟨12, by omega⟩ | 13 => ⟨14, by omega⟩ | 14 => ⟨15, by omega⟩ | 15 => ⟨16, by omega⟩
  | 16 => ⟨17, by omega⟩ | 17 => ⟨18, by omega⟩ | 18 => ⟨19, by omega⟩ | 19 => ⟨20, by omega⟩
  | 20 => ⟨21, by omega⟩ | 21 => ⟨22, by omega⟩ | 22 => ⟨23, by omega⟩ | _  => ⟨13, by omega⟩

theorem W24.bit_shift11 (x : W24) (i : Fin 24) : x.shift11.bit (shift11Idx i) = x.bit i := by
  cases x
  rcases i with ⟨k, hk⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ => rfl
  | _ + 24, hk => omega

theorem W24.shift11_xor (x y : W24) : (x.xor y).shift11 = x.shift11.xor y.shift11 := by
  cases x; cases y; rfl

theorem W24.wt_shift11 (x : W24) : x.shift11.wt = x.wt := by
  cases x; simp only [W24.shift11, W24.wt]; omega

/-- Explicit 12 generator rows of the Extended Binary Golay Code `G_24 = [I_12 | B]` (`0+QR` Paley border). -/
def golayRow : Nat → W24
  | 0  => .mk true  false false false false false false false false false false false false true  true  true  true  true  true  true  true  true  true  true
  | 1  => .mk false true  false false false false false false false false false false true  true  true  false true  true  true  false false false true  false
  | 2  => .mk false false true  false false false false false false false false false true  false true  true  false true  true  true  false false false true
  | 3  => .mk false false false true  false false false false false false false false true  true  false true  true  false true  true  true  false false false
  | 4  => .mk false false false false true  false false false false false false false true  false true  false true  true  false true  true  true  false false
  | 5  => .mk false false false false false true  false false false false false false true  false false true  false true  true  false true  true  true  false
  | 6  => .mk false false false false false false true  false false false false false true  false false false true  false true  true  false true  true  true
  | 7  => .mk false false false false false false false true  false false false false true  true  false false false true  false true  true  false true  true
  | 8  => .mk false false false false false false false false true  false false false true  true  true  false false false true  false true  true  false true
  | 9  => .mk false false false false false false false false false true  false false true  true  true  true  false false false true  false true  true  false
  | 10 => .mk false false false false false false false false false false true  false true  false true  true  true  false false false true  false true  true
  | _  => .mk false false false false false false false false false false false true  true  true  false true  true  true  false false false true  false true

/-- Exact self-duality of `G_24`: `G * G^T = 0 (mod 2)` across all `12 * 12` row pairs. -/
theorem golay_self_dual :
    ∀ a b : Fin 12, ((golayRow a.val).and (golayRow b.val)).wt % 2 = 0 := by decide

/-- `shift11` literally permutes the 12 generator rows of `G_24`! -/
theorem golayRow_shift11 :
    (golayRow 0).shift11 = golayRow 0 ∧
    (golayRow 1).shift11 = golayRow 2 ∧ (golayRow 2).shift11 = golayRow 3 ∧
    (golayRow 3).shift11 = golayRow 4 ∧ (golayRow 4).shift11 = golayRow 5 ∧
    (golayRow 5).shift11 = golayRow 6 ∧ (golayRow 6).shift11 = golayRow 7 ∧
    (golayRow 7).shift11 = golayRow 8 ∧ (golayRow 8).shift11 = golayRow 9 ∧
    (golayRow 9).shift11 = golayRow 10 ∧ (golayRow 10).shift11 = golayRow 11 ∧
    (golayRow 11).shift11 = golayRow 1 := by decide

/-- Depth-12 binary-tree sum over all `2^12 = 4096` codewords of `G_24`. -/
def golayTreeSum (leaf : W24 → Nat) : Nat → W24 → Nat
  | 0, c => leaf c
  | k + 1, c => golayTreeSum leaf k c + golayTreeSum leaf k (c.xor (golayRow k))

/-- `shift11` preserves `golayTreeSum` for ANY leaf function invariant under `shift11`!
    Proof: splitting off `golayRow 0` (fixed by `shift11`) and using the 11-row cyclic permutation
    `golayRow 1 -> ... -> golayRow 11 -> golayRow 1` commutes with the 11-level XOR tree! -/
private theorem bool_bne_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private theorem bool_bne_assoc (a b c : Bool) : ((a != b) != c) = (a != (b != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem W24.xor_assoc (x y z : W24) : (x.xor y).xor z = x.xor (y.xor z) := by
  cases x; cases y; cases z; simp only [W24.xor, bool_bne_assoc]

private theorem W24.xor_comm (x y : W24) : x.xor y = y.xor x := by
  cases x; cases y; simp only [W24.xor, bool_bne_comm]

/-- Generalized depth-`k` XOR tree over an arbitrary list of basis vectors. -/
private def xorTreeSum (leaf : W24 → Nat) : List W24 → W24 → Nat
  | [], c => leaf c
  | g :: gs, c => xorTreeSum leaf gs c + xorTreeSum leaf gs (c.xor g)

private theorem xorTreeSum_swap (leaf : W24 → Nat) (g1 g2 : W24) (gs : List W24) (c : W24) :
    xorTreeSum leaf (g1 :: g2 :: gs) c = xorTreeSum leaf (g2 :: g1 :: gs) c := by
  simp only [xorTreeSum]
  have h : (c.xor g1).xor g2 = (c.xor g2).xor g1 := by
    rw [W24.xor_assoc, W24.xor_comm g1 g2, ← W24.xor_assoc]
  rw [h]; omega

private theorem xorTreeSum_append_singleton (leaf : W24 → Nat) (g : W24) :
    ∀ (gs : List W24) (c : W24), xorTreeSum leaf (g :: gs) c = xorTreeSum leaf (gs ++ [g]) c := by
  intro gs
  induction gs with
  | nil => intro c; rfl
  | cons h hs ih =>
    intro c
    rw [xorTreeSum_swap, List.cons_append]
    change xorTreeSum leaf (g :: hs) c + xorTreeSum leaf (g :: hs) (c.xor h) =
           xorTreeSum leaf (hs ++ [g]) c + xorTreeSum leaf (hs ++ [g]) (c.xor h)
    rw [ih c, ih (c.xor h)]

private theorem xorTreeSum_map_shift11 (leaf : W24 → Nat) :
    ∀ (gs : List W24) (c : W24),
      xorTreeSum (fun x => leaf x.shift11) gs c = xorTreeSum leaf (gs.map W24.shift11) c.shift11 := by
  intro gs
  induction gs with
  | nil => intro c; rfl
  | cons g gs ih =>
    intro c
    simp only [List.map_cons, xorTreeSum, ← W24.shift11_xor, ih c, ih (c.xor g)]

private theorem golayTreeSum_eq_xorTreeSum (leaf : W24 → Nat) (c : W24) :
    golayTreeSum leaf 12 c =
      xorTreeSum leaf [golayRow 11, golayRow 10, golayRow 9, golayRow 8, golayRow 7, golayRow 6,
                       golayRow 5, golayRow 4, golayRow 3, golayRow 2, golayRow 1, golayRow 0] c := rfl

/-- Exact `shift11` invariance of `golayTreeSum`: summing `leaf (shift11 c)` over all 4096 codewords
    equals summing `leaf c` over all 4096 codewords! -/
theorem golayTreeSum_shift11 (leaf : W24 → Nat) :
    golayTreeSum (fun c => leaf c.shift11) 12 W24.zero = golayTreeSum leaf 12 W24.zero := by
  rw [golayTreeSum_eq_xorTreeSum, golayTreeSum_eq_xorTreeSum, xorTreeSum_map_shift11]
  have h0 : W24.zero.shift11 = W24.zero := rfl
  rw [h0]
  simp only [List.map_cons, List.map_nil, golayRow_shift11.1, golayRow_shift11.2.1,
             golayRow_shift11.2.2.1, golayRow_shift11.2.2.2.1, golayRow_shift11.2.2.2.2.1,
             golayRow_shift11.2.2.2.2.2.1, golayRow_shift11.2.2.2.2.2.2.1,
             golayRow_shift11.2.2.2.2.2.2.2.1, golayRow_shift11.2.2.2.2.2.2.2.2.1,
             golayRow_shift11.2.2.2.2.2.2.2.2.2.1, golayRow_shift11.2.2.2.2.2.2.2.2.2.2.1,
             golayRow_shift11.2.2.2.2.2.2.2.2.2.2.2]
  have hrot : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b : W24) (c : W24),
      xorTreeSum leaf [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b] c =
      xorTreeSum leaf [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a0, b] c := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b c
    have hcons : ∀ (h : W24) (L1 L2 : List W24),
        (∀ c0, xorTreeSum leaf L1 c0 = xorTreeSum leaf L2 c0) →
        ∀ c0, xorTreeSum leaf (h :: L1) c0 = xorTreeSum leaf (h :: L2) c0 := by
      intro h L1 L2 heq c0; simp only [xorTreeSum, heq]
    have hpull : ∀ (L : List W24) (c0 : W24), xorTreeSum leaf (L ++ [b]) c0 = xorTreeSum leaf (b :: L) c0 :=
      fun L c0 => (xorTreeSum_append_singleton leaf b L c0).symm
    change xorTreeSum leaf ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] ++ [b]) c =
           xorTreeSum leaf ([a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a0] ++ [b]) c
    rw [hpull, hpull]
    apply hcons b
    intro c0
    exact xorTreeSum_append_singleton leaf a0 [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] c0
  exact hrot (golayRow 1) (golayRow 11) (golayRow 10) (golayRow 9) (golayRow 8) (golayRow 7)
             (golayRow 6) (golayRow 5) (golayRow 4) (golayRow 3) (golayRow 2) (golayRow 0) W24.zero

/-- Single-pass accumulator holding all 6 weight counts + 4 single-coord octad counts + 26 pair octad counts! -/
structure GolayAcc where
  w0 : Nat
  w8 : Nat
  w12 : Nat
  w16 : Nat
  w24 : Nat
  wOther : Nat
  s0 : Nat
  s1 : Nat
  s12 : Nat
  s13 : Nat
  p0_12 : Nat
  p0_1 : Nat
  p0_13 : Nat
  p12_1 : Nat
  p12_13 : Nat
  p1_2 : Nat
  p1_3 : Nat
  p1_4 : Nat
  p1_5 : Nat
  p1_6 : Nat
  p13_14 : Nat
  p13_15 : Nat
  p13_16 : Nat
  p13_17 : Nat
  p13_18 : Nat
  p1_13 : Nat
  p1_14 : Nat
  p1_15 : Nat
  p1_16 : Nat
  p1_17 : Nat
  p1_18 : Nat
  p1_19 : Nat
  p1_20 : Nat
  p1_21 : Nat
  p1_22 : Nat
  p1_23 : Nat
  deriving DecidableEq

def GolayAcc.add (x y : GolayAcc) : GolayAcc :=
  ⟨x.w0 + y.w0, x.w8 + y.w8, x.w12 + y.w12, x.w16 + y.w16, x.w24 + y.w24, x.wOther + y.wOther,
   x.s0 + y.s0, x.s1 + y.s1, x.s12 + y.s12, x.s13 + y.s13,
   x.p0_12 + y.p0_12, x.p0_1 + y.p0_1, x.p0_13 + y.p0_13, x.p12_1 + y.p12_1, x.p12_13 + y.p12_13,
   x.p1_2 + y.p1_2, x.p1_3 + y.p1_3, x.p1_4 + y.p1_4, x.p1_5 + y.p1_5, x.p1_6 + y.p1_6,
   x.p13_14 + y.p13_14, x.p13_15 + y.p13_15, x.p13_16 + y.p13_16, x.p13_17 + y.p13_17, x.p13_18 + y.p13_18,
   x.p1_13 + y.p1_13, x.p1_14 + y.p1_14, x.p1_15 + y.p1_15, x.p1_16 + y.p1_16, x.p1_17 + y.p1_17, x.p1_18 + y.p1_18,
   x.p1_19 + y.p1_19, x.p1_20 + y.p1_20, x.p1_21 + y.p1_21, x.p1_22 + y.p1_22, x.p1_23 + y.p1_23⟩

def golayAccLeaf : W24 → GolayAcc
  | c@(.mk b0 b1 b2 b3 b4 b5 b6 _ _ _ _ _ b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23) =>
    match c.wt with
    | 0  => ⟨1,0,0,0,0,0, 0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0⟩
    | 8  => ⟨0,1,0,0,0,0,
             b2n b0, b2n b1, b2n b12, b2n b13,
             b2n (b0 && b12), b2n (b0 && b1), b2n (b0 && b13), b2n (b12 && b1), b2n (b12 && b13),
             b2n (b1 && b2), b2n (b1 && b3), b2n (b1 && b4), b2n (b1 && b5), b2n (b1 && b6),
             b2n (b13 && b14), b2n (b13 && b15), b2n (b13 && b16), b2n (b13 && b17), b2n (b13 && b18),
             b2n (b1 && b13), b2n (b1 && b14), b2n (b1 && b15), b2n (b1 && b16), b2n (b1 && b17), b2n (b1 && b18),
             b2n (b1 && b19), b2n (b1 && b20), b2n (b1 && b21), b2n (b1 && b22), b2n (b1 && b23)⟩
    | 12 => ⟨0,0,1,0,0,0, 0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0⟩
    | 16 => ⟨0,0,0,1,0,0, 0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0⟩
    | 24 => ⟨0,0,0,0,1,0, 0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0⟩
    | _  => ⟨0,0,0,0,0,1, 0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0⟩

def golayTreeAcc : Nat → W24 → GolayAcc
  | 0, c => golayAccLeaf c
  | k + 1, c => (golayTreeAcc k c).add (golayTreeAcc k (c.xor (golayRow k)))

def golayExpectedAcc : GolayAcc :=
  ⟨1, 759, 2576, 759, 1, 0,
   253, 253, 253, 253,
   77, 77, 77, 77, 77,
   77, 77, 77, 77, 77,
   77, 77, 77, 77, 77,
   77, 77, 77, 77, 77, 77,
   77, 77, 77, 77, 77⟩

/-- Single-pass kernel verification of the entire 4,096-codeword Extended Binary Golay Code `G_24`:
    weight enumerator `(1, 759, 2576, 759, 1, 0)`, all 4 single-coord `sigma`-reps `= 253`,
    and all 26 pair `sigma`-reps `= 77`! -/
theorem golay_full_spectrum_and_design_reps :
    golayTreeAcc 12 W24.zero = golayExpectedAcc := by decide

/-- Projection of `golayTreeAcc` to `golayTreeSum` for any additive projection `proj`. -/
private theorem golayTreeAcc_proj (proj : GolayAcc → Nat)
    (hadd : ∀ x y, proj (x.add y) = proj x + proj y) :
    ∀ (k : Nat) (c : W24), proj (golayTreeAcc k c) = golayTreeSum (fun w => proj (golayAccLeaf w)) k c
  | 0, _ => rfl
  | m + 1, c => by
    simp only [golayTreeAcc, golayTreeSum, hadd]
    rw [golayTreeAcc_proj proj hadd m c, golayTreeAcc_proj proj hadd m (c.xor (golayRow m))]

def octadLam1 (i : Fin 24) : Nat :=
  golayTreeSum (fun c => if c.wt == 8 && c.bit i then 1 else 0) 12 W24.zero

def octadLam2 (i j : Fin 24) : Nat :=
  golayTreeSum (fun c => if c.wt == 8 && c.bit i && c.bit j then 1 else 0) 12 W24.zero

theorem octadLam1_shift11 (i : Fin 24) : octadLam1 (shift11Idx i) = octadLam1 i := by
  unfold octadLam1
  rw [← golayTreeSum_shift11]
  congr 1; funext c
  rw [W24.wt_shift11, W24.bit_shift11]

theorem octadLam2_shift11 (i j : Fin 24) : octadLam2 (shift11Idx i) (shift11Idx j) = octadLam2 i j := by
  unfold octadLam2
  rw [← golayTreeSum_shift11]
  congr 1; funext c
  rw [W24.wt_shift11, W24.bit_shift11, W24.bit_shift11]

theorem octadLam2_comm (i j : Fin 24) : octadLam2 i j = octadLam2 j i := by
  unfold octadLam2
  congr 1; funext c
  cases c.wt == 8 <;> cases c.bit i <;> cases c.bit j <;> rfl

private theorem proj_match_wt (proj : GolayAcc → Nat) (n : Nat)
    (a0 a8 a12 a16 a24 aO : GolayAcc) (b : Bool)
    (h0 : proj a0 = 0) (h8 : proj a8 = b2n b) (h12 : proj a12 = 0)
    (h16 : proj a16 = 0) (h24 : proj a24 = 0) (hO : proj aO = 0) :
    proj (match n with | 0 => a0 | 8 => a8 | 12 => a12 | 16 => a16 | 24 => a24 | _ => aO) =
    if n == 8 && b then 1 else 0 := by
  match n with
  | 0 => exact h0
  | 8 => cases b <;> exact h8
  | 12 => exact h12
  | 16 => exact h16
  | 24 => exact h24
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | _ + 25 =>
    exact hO

private theorem proj_match_wt2 (proj : GolayAcc → Nat) (n : Nat)
    (a0 a8 a12 a16 a24 aO : GolayAcc) (b1 b2 : Bool)
    (h0 : proj a0 = 0) (h8 : proj a8 = b2n (b1 && b2)) (h12 : proj a12 = 0)
    (h16 : proj a16 = 0) (h24 : proj a24 = 0) (hO : proj aO = 0) :
    proj (match n with | 0 => a0 | 8 => a8 | 12 => a12 | 16 => a16 | 24 => a24 | _ => aO) =
    if n == 8 && b1 && b2 then 1 else 0 := by
  rw [Bool.and_assoc]
  exact proj_match_wt proj n a0 a8 a12 a16 a24 aO (b1 && b2) h0 h8 h12 h16 h24 hO

/-- Exact 1-design regularity of the 759 Golay octads: EVERY coordinate `i : Fin 24` lies in `253` octads! -/
theorem golay_octads_1_design_all_24 : ∀ i : Fin 24, octadLam1 i = 253 := by
  have hrep : ∀ (proj : GolayAcc → Nat) (i : Fin 24),
      (∀ x y, proj (x.add y) = proj x + proj y) →
      (∀ c, proj (golayAccLeaf c) = if c.wt == 8 && c.bit i then 1 else 0) →
      proj golayExpectedAcc = 253 → octadLam1 i = 253 := by
    intro proj i hadd hleaf hval
    unfold octadLam1
    have h1 := golayTreeAcc_proj proj hadd 12 W24.zero
    rw [golay_full_spectrum_and_design_reps, hval] at h1
    have h2 : golayTreeSum (fun w => proj (golayAccLeaf w)) 12 W24.zero =
              golayTreeSum (fun w => if w.wt == 8 && w.bit i then 1 else 0) 12 W24.zero := by
      congr 1; funext w; exact hleaf w
    rw [← h2, ← h1]
  have h0 : octadLam1 ⟨0, by omega⟩ = 253 :=
    hrep GolayAcc.s0 ⟨0, by omega⟩ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt GolayAcc.s0 _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have h1 : octadLam1 ⟨1, by omega⟩ = 253 :=
    hrep GolayAcc.s1 ⟨1, by omega⟩ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt GolayAcc.s1 _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have h12 : octadLam1 ⟨12, by omega⟩ = 253 :=
    hrep GolayAcc.s12 ⟨12, by omega⟩ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt GolayAcc.s12 _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have h13 : octadLam1 ⟨13, by omega⟩ = 253 :=
    hrep GolayAcc.s13 ⟨13, by omega⟩ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt GolayAcc.s13 _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  -- Transport h1 across 1..11 and h13 across 13..23 via octadLam1_shift11!
  have hstep : ∀ i : Fin 24, octadLam1 i = 253 → octadLam1 (shift11Idx i) = 253 :=
    fun i hi => (octadLam1_shift11 i).trans hi
  have h2 := hstep ⟨1, by omega⟩ h1
  have h3 := hstep ⟨2, by omega⟩ h2
  have h4 := hstep ⟨3, by omega⟩ h3
  have h5 := hstep ⟨4, by omega⟩ h4
  have h6 := hstep ⟨5, by omega⟩ h5
  have h7 := hstep ⟨6, by omega⟩ h6
  have h8 := hstep ⟨7, by omega⟩ h7
  have h9 := hstep ⟨8, by omega⟩ h8
  have h10 := hstep ⟨9, by omega⟩ h9
  have h11 := hstep ⟨10, by omega⟩ h10
  have h14 := hstep ⟨13, by omega⟩ h13
  have h15 := hstep ⟨14, by omega⟩ h14
  have h16 := hstep ⟨15, by omega⟩ h15
  have h17 := hstep ⟨16, by omega⟩ h16
  have h18 := hstep ⟨17, by omega⟩ h17
  have h19 := hstep ⟨18, by omega⟩ h18
  have h20 := hstep ⟨19, by omega⟩ h19
  have h21 := hstep ⟨20, by omega⟩ h20
  have h22 := hstep ⟨21, by omega⟩ h21
  have h23 := hstep ⟨22, by omega⟩ h22
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | 16, _ => exact h16 | 17, _ => exact h17 | 18, _ => exact h18 | 19, _ => exact h19
  | 20, _ => exact h20 | 21, _ => exact h21 | 22, _ => exact h22 | 23, _ => exact h23
  | _ + 24, hk => omega

private def shiftN : Nat → Fin 24 → Fin 24
  | 0, x => x
  | k + 1, x => shift11Idx (shiftN k x)

private theorem octadLam2_shiftN (k : Nat) (a b : Fin 24) :
    octadLam2 (shiftN k a) (shiftN k b) = octadLam2 a b := by
  induction k with
  | zero => rfl
  | succ m ih => exact (octadLam2_shift11 _ _).trans ih

private def isGolayPairRep (a b : Fin 24) : Bool :=
  (decide (a.val = 0) && (decide (b.val = 12) || decide (b.val = 1) || decide (b.val = 13))) ||
  (decide (a.val = 12) && (decide (b.val = 1) || decide (b.val = 13))) ||
  (decide (a.val = 1) && (decide (b.val = 2) || decide (b.val = 3) || decide (b.val = 4) || decide (b.val = 5) || decide (b.val = 6) ||
                  decide (b.val = 13) || decide (b.val = 14) || decide (b.val = 15) || decide (b.val = 16) || decide (b.val = 17) ||
                  decide (b.val = 18) || decide (b.val = 19) || decide (b.val = 20) || decide (b.val = 21) || decide (b.val = 22) || decide (b.val = 23))) ||
  (decide (a.val = 13) && (decide (b.val = 14) || decide (b.val = 15) || decide (b.val = 16) || decide (b.val = 17) || decide (b.val = 18)))

private def findShiftK (i j : Fin 24) : Nat :=
  let a := i.val; let b := j.val
  if (a == 0 || a == 12) then
    if b == 0 || b == 12 then 0
    else if b ≤ 11 then (12 - b) % 11
    else (24 - b) % 11
  else if (b == 0 || b == 12) then
    if a ≤ 11 then (12 - a) % 11
    else (24 - a) % 11
  else if a ≤ 11 && b ≤ 11 then
    if (b + 11 - a) % 11 ≤ 5 then (12 - a) % 11 else (12 - b) % 11
  else if a ≥ 13 && b ≥ 13 then
    if (b + 11 - a) % 11 ≤ 5 then (24 - a) % 11 else (24 - b) % 11
  else if a ≤ 11 then (12 - a) % 11
  else (12 - b) % 11

private theorem golay_pair_orbit_cover :
    ∀ i j : Fin 24, i ≠ j →
      isGolayPairRep (shiftN (findShiftK i j) i) (shiftN (findShiftK i j) j) = true ∨
      isGolayPairRep (shiftN (findShiftK i j) j) (shiftN (findShiftK i j) i) = true := by
  decide

/-- Exact 2-design regularity of the 759 Golay octads: EVERY distinct pair `i != j : Fin 24` lies in `77` octads! -/
theorem golay_octads_2_design_all_pairs : ∀ i j : Fin 24, i ≠ j → octadLam2 i j = 77 := by
  have hrep : ∀ (proj : GolayAcc → Nat) (i j : Fin 24),
      (∀ x y, proj (x.add y) = proj x + proj y) →
      (∀ c, proj (golayAccLeaf c) = if c.wt == 8 && c.bit i && c.bit j then 1 else 0) →
      proj golayExpectedAcc = 77 → octadLam2 i j = 77 := by
    intro proj i j hadd hleaf hval
    unfold octadLam2
    have h1 := golayTreeAcc_proj proj hadd 12 W24.zero
    rw [golay_full_spectrum_and_design_reps, hval] at h1
    have h2 : golayTreeSum (fun w => proj (golayAccLeaf w)) 12 W24.zero =
              golayTreeSum (fun w => if w.wt == 8 && w.bit i && w.bit j then 1 else 0) 12 W24.zero := by
      congr 1; funext w; exact hleaf w
    rw [← h2, ← h1]
  have r0_12  : octadLam2 ⟨0,by omega⟩  ⟨12,by omega⟩ = 77 := hrep GolayAcc.p0_12  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p0_12  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r0_1   : octadLam2 ⟨0,by omega⟩  ⟨1,by omega⟩  = 77 := hrep GolayAcc.p0_1   _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p0_1   _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r0_13  : octadLam2 ⟨0,by omega⟩  ⟨13,by omega⟩ = 77 := hrep GolayAcc.p0_13  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p0_13  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r12_1  : octadLam2 ⟨12,by omega⟩ ⟨1,by omega⟩  = 77 := hrep GolayAcc.p12_1  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p12_1  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r12_13 : octadLam2 ⟨12,by omega⟩ ⟨13,by omega⟩ = 77 := hrep GolayAcc.p12_13 _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p12_13 _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_2   : octadLam2 ⟨1,by omega⟩  ⟨2,by omega⟩  = 77 := hrep GolayAcc.p1_2   _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_2   _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_3   : octadLam2 ⟨1,by omega⟩  ⟨3,by omega⟩  = 77 := hrep GolayAcc.p1_3   _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_3   _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_4   : octadLam2 ⟨1,by omega⟩  ⟨4,by omega⟩  = 77 := hrep GolayAcc.p1_4   _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_4   _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_5   : octadLam2 ⟨1,by omega⟩  ⟨5,by omega⟩  = 77 := hrep GolayAcc.p1_5   _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_5   _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_6   : octadLam2 ⟨1,by omega⟩  ⟨6,by omega⟩  = 77 := hrep GolayAcc.p1_6   _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_6   _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r13_14 : octadLam2 ⟨13,by omega⟩ ⟨14,by omega⟩ = 77 := hrep GolayAcc.p13_14 _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p13_14 _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r13_15 : octadLam2 ⟨13,by omega⟩ ⟨15,by omega⟩ = 77 := hrep GolayAcc.p13_15 _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p13_15 _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r13_16 : octadLam2 ⟨13,by omega⟩ ⟨16,by omega⟩ = 77 := hrep GolayAcc.p13_16 _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p13_16 _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r13_17 : octadLam2 ⟨13,by omega⟩ ⟨17,by omega⟩ = 77 := hrep GolayAcc.p13_17 _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p13_17 _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r13_18 : octadLam2 ⟨13,by omega⟩ ⟨18,by omega⟩ = 77 := hrep GolayAcc.p13_18 _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p13_18 _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_13  : octadLam2 ⟨1,by omega⟩  ⟨13,by omega⟩ = 77 := hrep GolayAcc.p1_13  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_13  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_14  : octadLam2 ⟨1,by omega⟩  ⟨14,by omega⟩ = 77 := hrep GolayAcc.p1_14  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_14  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_15  : octadLam2 ⟨1,by omega⟩  ⟨15,by omega⟩ = 77 := hrep GolayAcc.p1_15  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_15  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_16  : octadLam2 ⟨1,by omega⟩  ⟨16,by omega⟩ = 77 := hrep GolayAcc.p1_16  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_16  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_17  : octadLam2 ⟨1,by omega⟩  ⟨17,by omega⟩ = 77 := hrep GolayAcc.p1_17  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_17  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_18  : octadLam2 ⟨1,by omega⟩  ⟨18,by omega⟩ = 77 := hrep GolayAcc.p1_18  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_18  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_19  : octadLam2 ⟨1,by omega⟩  ⟨19,by omega⟩ = 77 := hrep GolayAcc.p1_19  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_19  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_20  : octadLam2 ⟨1,by omega⟩  ⟨20,by omega⟩ = 77 := hrep GolayAcc.p1_20  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_20  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_21  : octadLam2 ⟨1,by omega⟩  ⟨21,by omega⟩ = 77 := hrep GolayAcc.p1_21  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_21  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_22  : octadLam2 ⟨1,by omega⟩  ⟨22,by omega⟩ = 77 := hrep GolayAcc.p1_22  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_22  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have r1_23  : octadLam2 ⟨1,by omega⟩  ⟨23,by omega⟩ = 77 := hrep GolayAcc.p1_23  _ _ (fun _ _ => rfl) (fun c => by cases c; exact proj_match_wt2 GolayAcc.p1_23  _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) rfl
  have hrep_ok : ∀ a b : Fin 24, isGolayPairRep a b = true → octadLam2 a b = 77 := by
    intro ⟨av, ha⟩ ⟨bv, hb⟩ hr
    simp only [isGolayPairRep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with (((⟨rfl, (rfl | rfl) | rfl⟩ | ⟨rfl, rfl | rfl⟩) |
      ⟨rfl, ((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl⟩) |
      ⟨rfl, (((rfl | rfl) | rfl) | rfl) | rfl⟩)
    · exact r0_12
    · exact r0_1
    · exact r0_13
    · exact r12_1
    · exact r12_13
    · exact r1_2
    · exact r1_3
    · exact r1_4
    · exact r1_5
    · exact r1_6
    · exact r1_13
    · exact r1_14
    · exact r1_15
    · exact r1_16
    · exact r1_17
    · exact r1_18
    · exact r1_19
    · exact r1_20
    · exact r1_21
    · exact r1_22
    · exact r1_23
    · exact r13_14
    · exact r13_15
    · exact r13_16
    · exact r13_17
    · exact r13_18
  intro i j hij
  rcases golay_pair_orbit_cover i j hij with h1 | h2
  · rw [← octadLam2_shiftN (findShiftK i j) i j]; exact hrep_ok _ _ h1
  · rw [octadLam2_comm, ← octadLam2_shiftN (findShiftK i j) j i]; exact hrep_ok _ _ h2

/-- Exact 3-shape partition of the 196,560 minimal vectors of `sqrt(8) * Lambda_24` (`R^2 = 32`, `n = 24`),
    parametrized directly by the verified `G_24` invariants (`|G_24| = 4096`, `|octads| = 759`,
    `lambda_1(i) = 253`, `lambda_2(i, j) = 77`)! -/
def leechShape1Card : Nat := 4 * (24 * 23 / 2)
def leechShape2Card (numOctads : Nat) : Nat := numOctads * 128
def leechShape3Card (codeSize : Nat) : Nat := codeSize * 24

def leechAlpha (lam1 codeSize : Nat) : Nat :=
  23 * 4 * 256 + lam1 * 128 * 16 + codeSize * (81 + 23)

def leechBeta (lam2 codeSize : Nat) : Nat :=
  4 * 256 + lam2 * 128 * 16 + codeSize * (18 + 22)

/-- Leech Lattice `Lambda_24` Conway-Sloane 3-Shape Formula Evaluation from `G_24`:
    proves exact weight enumerator and 1-design/2-design regularities (`lambda_1 = 253`,
    `lambda_2 = 77`) on the concrete 4,096-codeword Golay code `G_24`, and evaluates the
    Conway-Sloane 3-shape formulas to `196,560` and `alpha = 967,680 = 3 * 322,560 = 3 * beta`
    (explicit 196,560-vector enumeration and moment verification live in `verify_lattice_isotropy.py`). -/
theorem leech24_conway_sloane_shape_eval_from_golay :
    let acc := golayTreeAcc 12 W24.zero
    let codeSize := acc.w0 + acc.w8 + acc.w12 + acc.w16 + acc.w24
    acc.wOther = 0 ∧
    codeSize = 4096 ∧
    acc.w8 = 759 ∧
    (∀ i : Fin 24, octadLam1 i = 253) ∧
    (∀ i j : Fin 24, i ≠ j → octadLam2 i j = 77) ∧
    (leechShape1Card + leechShape2Card acc.w8 + leechShape3Card codeSize = 196560) ∧
    (∀ i : Fin 24, ∀ j : Fin 24, i ≠ j →
      let alpha := leechAlpha (octadLam1 i) codeSize
      let beta := leechBeta (octadLam2 i j) codeSize
      alpha = 967680 ∧ beta = 322560 ∧ alpha = 3 * beta ∧
      FourthMomentBalance 24 196560 32 alpha beta) := by
  have hacc := golay_full_spectrum_and_design_reps
  refine ⟨by rw [hacc]; rfl, by rw [hacc]; rfl, by rw [hacc]; rfl,
          golay_octads_1_design_all_24, golay_octads_2_design_all_pairs,
          by rw [hacc]; decide, ?_⟩
  intro i j hij
  rw [golay_octads_1_design_all_24 i, golay_octads_2_design_all_pairs i j hij, hacc]
  exact ⟨by decide, by decide, by decide, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Combined Part B summary across concrete shells (`D_n` for all `n >= 3`, `V120`, `2 * E_8`
    including `twoE8Shell_nodup` and `e8_odd_moment_zero`) plus the `G_24`-parametrized
    Conway-Sloane `Lambda_24` 3-shape formula evaluation (explicit 196,560-vector enumeration
    and odd-moment verification live in `verify_lattice_isotropy.py`). -/
theorem partB_shell_balance_and_finite_checks :
    (∀ n ≥ 3, FourthMomentBalance n (2 * n * (n - 1)) 2 (dnAlpha n) dnBeta ∧
              (dnAlpha n = 3 * dnBeta ↔ n = 4)) ∧
    FourthMomentBalance 4 120 4 240 80 ∧
    (∀ i j : Fin 4, i ≠ j → v120Moment4 i i i i = ZPhi.ofInt 3 * v120Moment4 i i j j) ∧
    (twoE8Shell.Nodup ∧ FourthMomentBalance 8 240 8 576 192 ∧
     (∀ i j : Fin 8, i ≠ j → twoE8Alpha i = 3 * twoE8Beta i j) ∧
     (∀ i j k l : Fin 8, OddMultiplicity4 i.val j.val k.val l.val →
       twoE8Shell.foldl (fun acc v => acc + v.coord i * v.coord j * v.coord k * v.coord l) 0 = 0)) ∧
    (∀ i j : Fin 24, i ≠ j →
      leechAlpha (octadLam1 i) 4096 = 3 * leechBeta (octadLam2 i j) 4096 ∧
      FourthMomentBalance 24 196560 32 (leechAlpha (octadLam1 i) 4096) (leechBeta (octadLam2 i j) 4096)) := by
  refine ⟨fun n hn => ⟨(dn_all_n_zener_and_uniqueness_d4 n hn).2.2.1, (dn_all_n_zener_and_uniqueness_d4 n hn).2.2.2.2⟩,
          v120_four_design_zener_isotropic.2.2.2.1, v120_four_design_zener_isotropic.2.2.2.2,
          ⟨twoE8Shell_nodup, e8_240_four_design_zener_isotropic.2.2.2.2.1,
           e8_240_four_design_zener_isotropic.2.2.2.2.2, e8_odd_moment_zero⟩, ?_⟩
  intro i j hij
  rw [golay_octads_1_design_all_24 i, golay_octads_2_design_all_pairs i j hij]
  exact ⟨by decide, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

end LatticeIsotropy
