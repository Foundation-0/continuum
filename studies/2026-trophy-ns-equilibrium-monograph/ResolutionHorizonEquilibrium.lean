import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact finite certificates for the resolution horizon. Status: uncompiled_source. -/
namespace ResolutionHorizonEquilibrium

section Dwell

def shape (c z : ℚ) := z^2 - c*z^5

private theorem shape_mono {c x y : ℚ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (h : x ≤ y) (hy : 5*c*y^3 ≤ 2) : shape c x ≤ shape c y := by
  have hp : 0 ≤ y := hx.trans h
  have h1 : 0 ≤ y^2 - x^2 := sub_nonneg.mpr (by gcongr)
  have h2 : 0 ≤ 2 - 5*c*y^3 := sub_nonneg.mpr hy
  have h3 : 0 ≤ c*(y-x)^2*(3*y^3+6*x*y^2+4*x^2*y+2*x^3) := by positivity
  unfold shape
  linarith only [mul_nonneg h1 h2, h3]

private theorem shape_small {c x y : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1/2) : shape c x ≤ shape c y := by
  have hp := hx.trans h
  apply shape_mono hc hx h
  calc
    _ ≤ 5*(2:ℚ)*(1/2)^3 := by gcongr
    _ ≤ 2 := by norm_num

private theorem shape_nn {c z : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hz : 0 ≤ z) (ht : z ≤ 1/2) : 0 ≤ shape c z := by
  simpa [shape] using shape_small hc hc' le_rfl hz ht

-- The actual upper entries are -a, -b, c in positions 12, 23, 13.
def a (z : ℚ) := 7/3*(z^8 - z^15)
def b (z : ℚ) := 7/3*shape 1 z
def c (z : ℚ) := 49/18*(shape 2 z + z^12)
def lastCol (z : ℚ) := (c z)^2 + (b z)^2 + (z^2)^2
def frob (z : ℚ) := (z^22)^2 + (a z)^2 + (z^8)^2 + lastCol z
def energy (z u v w : ℚ) :=
  (z^22*u - a z*v + c z*w)^2 + (z^8*v - b z*w)^2 + (z^2*w)^2

private theorem upper {z : ℚ} (hz : 0 ≤ z) (ht : z ≤ 3/8) : 4*frob z < 1 := by
  have hs : z ≤ 1/2 := by linarith
  have ha : 0 ≤ a z := by
    unfold a
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (pow_le_pow_of_le_one hz (by linarith) (by decide : 8 ≤ 15)))
  have ha' : a z ≤ 7/3*(3/8)^8 := by
    unfold a
    have he : z^8 ≤ (3/8:ℚ)^8 := by gcongr
    linarith [pow_nonneg hz 15]
  have hb : 0 ≤ b z := mul_nonneg (by norm_num)
    (shape_nn (by norm_num) (by norm_num) hz hs)
  have hc : 0 ≤ c z := mul_nonneg (by norm_num)
    (add_nonneg (shape_nn (by norm_num) (by norm_num) hz hs) (by positivity))
  have hb' : b z ≤ b (3/8) := by
    unfold b
    exact mul_le_mul_of_nonneg_left
      (shape_small (by norm_num) (by norm_num) hz ht (by norm_num)) (by norm_num)
  have hc' : c z ≤ c (3/8) := by
    unfold c
    exact mul_le_mul_of_nonneg_left (add_le_add
      (shape_small (by norm_num) (by norm_num) hz ht (by norm_num)) (by gcongr)) (by norm_num)
  unfold frob lastCol
  calc
    _ ≤ 4*(((3/8:ℚ)^22)^2 + (7/3*(3/8)^8)^2 + ((3/8)^8)^2 +
        ((c (3/8))^2 + (b (3/8))^2 + ((3/8)^2)^2)) := by gcongr
    _ < 1 := by norm_num [b, c, shape]

private theorem lower {z : ℚ} (hz : 48/125 ≤ z) : 1 < 4*lastCol z := by
  have hp : 0 ≤ z := by linarith
  unfold lastCol
  by_cases h : z ≤ 1/2
  · have h1 : 7/3*shape 1 (48/125) ≤ b z :=
      mul_le_mul_of_nonneg_left (shape_small (by norm_num) (by norm_num)
        (by norm_num) hz h) (by norm_num)
    have h2 : 49/18*shape 2 (48/125) ≤ c z := by
      unfold c
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (shape_small (by norm_num) (by norm_num) (by norm_num) hz h).trans
        (le_add_of_nonneg_right (by positivity))
    have h3 : 0 ≤ (7/3:ℚ)*shape 1 (48/125) := by norm_num [shape]
    have h4 : 0 ≤ (49/18:ℚ)*shape 2 (48/125) := by norm_num [shape]
    calc
      1 < 4*((49/18*shape 2 (48/125))^2 + (7/3*shape 1 (48/125))^2 +
          (((48/125:ℚ)^2)^2)) := by norm_num [shape]
      _ ≤ _ := by gcongr
  by_cases h' : z ≤ 5/7
  · have hv : 5*1*z^3 ≤ 2 := by
      calc
        _ ≤ 5*1*(5/7:ℚ)^3 := by gcongr
        _ ≤ 2 := by norm_num
    have hb : 49/96 ≤ b z := by
      have hh := shape_mono (by norm_num : (0:ℚ) ≤ 1) (by norm_num : (0:ℚ) ≤ 1/2)
        (le_of_not_ge h) hv
      norm_num [shape] at hh
      unfold b shape
      linarith
    have hh : (49/96:ℚ)^2 ≤ (b z)^2 := by gcongr
    linarith only [hh, sq_nonneg (c z), sq_nonneg (z^2)]
  have hh : ((5/7:ℚ)^2)^2 ≤ (z^2)^2 := by gcongr; linarith
  linarith only [hh, sq_nonneg (c z), sq_nonneg (b z)]

private theorem row (d e f u v w : ℚ) :
    (d*u+e*v+f*w)^2 ≤ (d^2+e^2+f^2)*(u^2+v^2+w^2) := by
  linarith only [sq_nonneg (d*v-e*u), sq_nonneg (d*w-f*u), sq_nonneg (e*w-f*v)]

theorem energy_bound (z u v w : ℚ) :
    energy z u v w ≤ frob z*(u^2+v^2+w^2) := by
  unfold energy frob lastCol
  linarith only [row (z^22) (-a z) (c z) u v w, row 0 (z^8) (-b z) u v w,
    row 0 0 (z^2) u v w]

def scale (n : ℕ) : ℚ := (32/33)^n

def contracts (n : ℕ) : Prop := ∀ u v w : ℚ, 0 < u^2+v^2+w^2 →
  4 * energy (scale n) u v w < u^2+v^2+w^2

theorem early_gain {n : ℕ} (hn : n < 32) : 1 < 4*energy (scale n) 0 0 1 := by
  have hz : 48/125 ≤ scale n := by
    calc
      _ ≤ scale 31 := by norm_num [scale]
      _ ≤ scale n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  simpa [energy, lastCol] using lower hz

theorem dwell_threshold (n : ℕ) : contracts n ↔ 32 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    have ht := h 0 0 1 (by norm_num)
    linarith [early_gain hn]
  · intro hn u v w hv
    have hz : scale n ≤ 3/8 := by
      calc
        scale n ≤ scale 32 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ ≤ _ := by norm_num [scale]
    have hp : 0 ≤ scale n := by unfold scale; positivity
    linarith only [energy_bound (scale n) u v w,
      mul_lt_mul_of_pos_right (upper hp hz) hv]

theorem weight_five : 1 < 5*lastCol (scale 32) := by
  norm_num [lastCol, b, c, shape, scale]

end Dwell

section Ratio

-- Square of the global threshold divided by the j-th pair threshold squared.
def score (m x j : ℚ) : ℚ := (j+1)*(m-j)*x*(x+m)/(m^2*(x+j)*(x+j+1))

theorem ratio_witness {m : ℕ} (hm : 2 ≤ m) {x : ℚ} (hx : 0 < x) :
    ∃ j : ℕ, j < m ∧ (1/2:ℚ)^2 < score m x j := by
  have h : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  let t : ℚ := m*x/(m+2*x)
  have ht : 0 ≤ t := by unfold t; positivity
  have htm : t < m := by
    unfold t
    apply (div_lt_iff₀ (by positivity : 0 < (m:ℚ)+2*x)).mpr
    nlinarith
  let j := ⌊t⌋₊
  have hj : (j:ℚ) ≤ t := Nat.floor_le ht
  have hk : t < (j:ℚ)+1 := Nat.lt_floor_add_one t
  have hmj := hj.trans_lt htm
  refine ⟨j, by exact_mod_cast hmj, ?_⟩
  have hj' := (le_div_iff₀ (by positivity : 0 < (m:ℚ)+2*x)).mp hj
  have hk' := (div_lt_iff₀ (by positivity : 0 < (m:ℚ)+2*x)).mp hk
  have hu : (m:ℚ)*(x+j+1) < 2*(x+m)*(j+1) := by linarith
  have hv : (m:ℚ)*(x+j) ≤ 2*x*(m-j) := by linarith
  have hp : (0:ℚ) < (m:ℚ)-j := sub_pos.mpr hmj
  have hprod := mul_lt_mul_of_pos_right hu (show (0:ℚ) < (m:ℚ)*(x+j) by positivity)
  have hprod' := mul_le_mul_of_nonneg_left hv (show (0:ℚ) ≤ 2*(x+m)*(j+1) by positivity)
  unfold score
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [hprod, hprod']

theorem ratio_approach {m j : ℚ} (hm : 2 ≤ m) (hj : 0 ≤ j) (hjm : j < m) :
    score m (m^2) j < (1/2+1/m)^2 := by
  have hp : 0 < m := by linarith
  have hq : 0 < m-j := sub_pos.mpr hjm
  have he : (j+1)*(m-j) ≤ (m+1)^2/4 := by nlinarith [sq_nonneg (m-2*j-1)]
  unfold score
  calc
    _ ≤ (m+1)^2/4*m^2*(m^2+m)/(m^2*m^2*m^2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) _
      · gcongr
      · gcongr <;> linarith
    _ = (m+1)^3/(4*m^3) := by field_simp
    _ < (1/2+1/m)^2 := by
      field_simp
      nlinarith

-- Lower bounds on the unsquared ratio, expressed without extracting a root.
def ratioBounds : Set ℚ := {q | 0 ≤ q ∧ ∀ m : ℕ, 2 ≤ m → ∀ x : ℚ, 0 < x →
  ∃ j : ℕ, j < m ∧ q^2 ≤ score m x j}

theorem ratio_infimum : IsGreatest ratioBounds (1/2) := by
  constructor
  · refine ⟨by norm_num, fun m hm x hx => ?_⟩
    obtain ⟨j,hj,he⟩ := ratio_witness hm hx
    exact ⟨j,hj,he.le⟩
  · intro q hq
    by_contra! h
    have hp : 0 < q-1/2 := by linarith
    let m := ⌊2 + 1/(q-1/2)⌋₊ + 1
    have hm : 2 + 1/(q-1/2) < (m:ℚ) := by
      simpa [m] using Nat.lt_floor_add_one (2 + 1/(q-1/2))
    have hi : 1/(q-1/2) < (m:ℚ) := by linarith
    have hm' : (2:ℚ) ≤ m := by linarith [show 0 < 1/(q-1/2) by positivity]
    have hm0 : (0:ℚ) < m := by linarith
    have hinv : 1/(m:ℚ) < q-1/2 := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hp] at hi
      linarith
    obtain ⟨j,hj,he⟩ := hq.2 m (by exact_mod_cast hm') ((m:ℚ)^2) (by positivity)
    have ha := ratio_approach (j := (j:ℚ)) hm' (by positivity) (by exact_mod_cast hj)
    have hb : (1/2+1/(m:ℚ))^2 < q^2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    exact (not_lt_of_ge he) (ha.trans hb)

end Ratio

section Barrier

def budget (r : ℚ) := 4/5*r - (9/5*r)^2

def radiusTest (δ r : ℚ) : Prop :=
  0 < r ∧ r + δ < 1/4 ∧ δ ≤ budget r

theorem budget_identity (r : ℚ) :
    4/81 - budget r = (9/5*r-2/9)^2 := by unfold budget; ring

theorem endpoint_ceiling (δ : ℚ) : (∃ r, radiusTest δ r) ↔ δ ≤ 4/81 := by
  constructor
  · rintro ⟨r,_,_,hr⟩
    linarith [budget_identity r, sq_nonneg (9/5*r-2/9)]
  · intro h
    refine ⟨10/81, by norm_num, by linarith, ?_⟩
    unfold budget
    linarith

theorem unique_radius {r : ℚ} (hr : radiusTest (4/81) r) : r = 10/81 := by
  have hs : (9/5*r-2/9)^2 = 0 := by
    linarith [hr.2.2, budget_identity r, sq_nonneg (9/5*r-2/9)]
  have hz := sq_eq_zero_iff.mp hs
  linarith

theorem endpoint_invariant {x z y δ : ℚ} (hx : x ≤ 10/81) (hd : δ ≤ 4/81)
    (hz : 0 ≤ z) (hbranch : z ≤ 1/2) (hpeak : z ≤ x+δ+z^2)
    (hend : y ≤ x/5+δ+z^2) : z ≤ 2/9 ∧ y ≤ 10/81 := by
  have hu : z ≤ 2/9 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (by linarith : (0:ℚ) < 7/9-z)
    linarith
  exact ⟨hu, by nlinarith⟩

theorem noise_escape :
    (2/9:ℚ) ≤ 10/81+5/81+(2/9)^2 ∧
    (11/81:ℚ) = (10/81)/5+5/81+(2/9)^2 ∧ (10/81:ℚ) < 11/81 := by norm_num

end Barrier

section Horizon

def need (m valuation : ℕ) := m - valuation

-- v records the clipped valuations of the successive letters.
def path (m : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (path m v n) (need m (v n))

def loss (p r : ℕ) := p-r
def hidden (m p r : ℕ) := m-max p r

theorem path_le (m : ℕ) (v : ℕ → ℕ) (n : ℕ) : path m v n ≤ m := by
  induction n with
  | zero => simp [path]
  | succ n ih => rw [path]; unfold need; omega

theorem path_monotone (m : ℕ) (v : ℕ → ℕ) : Monotone (path m v) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [path]
  exact le_max_left _ _

theorem horizon_monotonicity (m : ℕ) (v : ℕ → ℕ) {i j r s : ℕ}
    (hij : i ≤ j) (hrs : r ≤ s) : loss (path m v i) s ≤ loss (path m v j) r := by
  have := path_monotone m v hij
  unfold loss
  omega

theorem path_resolution (m : ℕ) (v : ℕ → ℕ) (n r : ℕ) :
    loss (path m v n) r = 0 ↔ ∀ j < n, m ≤ r + v j := by
  induction n with
  | zero => simp [path, loss]
  | succ n ih =>
    rw [path, Nat.forall_lt_succ_right, ← ih]
    unfold loss need
    omega

theorem information_conservation (m : ℕ) (v : ℕ → ℕ) (n r : ℕ) :
    loss (path m v n) r + hidden m (path m v n) r = m-r := by
  have := path_le m v n
  unfold loss hidden
  omega

def shear {m : ℕ} (s : ZMod (2^m)) :
    Equiv.Perm (ZMod (2^m) × ZMod (2^m)) where
  toFun z := (z.1 + s*z.2, z.2)
  invFun z := (z.1 - s*z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem shear_invariant {m : ℕ} (s : ZMod (2^m)) (z : ZMod (2^m) × ZMod (2^m)) :
    (shear s z).2 = z.2 ∧ (shear s).symm (shear s z) = z :=
  ⟨rfl, (shear s).symm_apply_apply z⟩

-- All representatives of one low-bit cell must give the same new first component.
def tracks {m : ℕ} (s : ZMod (2^m)) (r : ℕ) : Prop :=
  ∀ x y d : ZMod (2^m), (shear s (x, y+2^r*d)).1 = (shear s (x,y)).1

theorem tracks_iff {m : ℕ} (s : ZMod (2^m)) (r : ℕ) :
    tracks s r ↔ s*2^r = 0 := by
  constructor
  · intro h
    simpa [shear] using h 0 0 1
  · intro h x y d
    change x + s * (y + 2^r*d) = x + s*y
    rw [mul_add, ← mul_assoc, h, zero_mul, add_zero]

theorem tracks_refine {m r t : ℕ} {s : ZMod (2^m)} (h : tracks s r)
    (hrt : r ≤ t) : tracks s t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hrt
  rw [tracks_iff, pow_add, ← mul_assoc, (tracks_iff s r).mp h, zero_mul]

def cumulative {m : ℕ} (s : ℕ → ZMod (2^m)) : ℕ → ZMod (2^m)
  | 0 => 0
  | n+1 => cumulative s n + s n

theorem path_kernel {m : ℕ} (s : ℕ → ZMod (2^m)) (n r : ℕ) :
    (∀ k ≤ n, tracks (cumulative s k) r) ↔ ∀ j < n, tracks (s j) r := by
  simp only [tracks_iff]
  constructor
  · intro h j hj
    have he := h (j+1) hj
    rw [cumulative, add_mul, h j hj.le, zero_add] at he
    exact he
  · intro h k hk
    induction k with
    | zero => simp [cumulative]
    | succ k ih =>
      rw [cumulative, add_mul, ih (by omega), h k hk, zero_add]

-- The valuation interface is exactly the power-of-two annihilation test.
theorem reversible_path {m : ℕ} (s : ℕ → ZMod (2^m)) (v : ℕ → ℕ)
    (hv : ∀ j r : ℕ, s j*2^r = 0 ↔ m ≤ r + v j) (n r : ℕ) :
    (∀ k ≤ n, tracks (cumulative s k) r) ↔ loss (path m v n) r = 0 := by
  rw [path_kernel, path_resolution]
  simp only [tracks_iff, hv]


private theorem at_full {m : ℕ} (s : ZMod (2^m)) : s * 2^m = 0 := by
  have he : (2 : ZMod (2^m))^m = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^m)
  rw [he, mul_zero]

private theorem has_width {m : ℕ} (s : ZMod (2^m)) : ∃ r : ℕ, s*2^r = 0 :=
  ⟨m, at_full s⟩

-- The least annihilating exponent equals m minus the clipped valuation.
noncomputable def valuation {m : ℕ} (s : ZMod (2^m)) : ℕ := m - Nat.find (has_width s)

theorem valuation_spec {m : ℕ} (s : ZMod (2^m)) (r : ℕ) :
    s*2^r = 0 ↔ m ≤ r + valuation s := by
  have hb : Nat.find (has_width s) ≤ m := Nat.find_min' (has_width s) (at_full s)
  unfold valuation
  constructor
  · intro hr
    have := Nat.find_min' (has_width s) hr
    omega
  · intro hr
    have he : Nat.find (has_width s) ≤ r := by omega
    exact (tracks_iff s r).mp (tracks_refine
      ((tracks_iff s _).mpr (Nat.find_spec (has_width s))) he)

theorem exact_horizon {m : ℕ} (s : ℕ → ZMod (2^m)) (n r : ℕ) :
    (∀ k ≤ n, tracks (cumulative s k) r) ↔ path m (fun i => valuation (s i)) n ≤ r := by
  rw [reversible_path s (fun i => valuation (s i)) (fun i => valuation_spec (s i))]
  exact Nat.sub_eq_zero_iff_le

theorem transfer_conservation {g : ℚ} (hg : 0 < g) (A J : ℚ) :
    (g*A)*(J/g) = A*J := by field_simp

theorem signed_balance {A J : ℚ} (h : A*J = 1) (e : ℚ) :
    e + A^2 - (J⁻¹)^2 = e := by
  rw [← eq_inv_of_mul_eq_one_left h]
  ring

end Horizon
end ResolutionHorizonEquilibrium
