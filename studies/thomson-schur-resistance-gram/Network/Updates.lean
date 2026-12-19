import Network.Energy
namespace Network

-- Systems in weak form, tested against every vector.
def System (n : Nat) (M : Mat) (v b : Vec) :=
  ∀ z, dot n z (matVec n M v) = dot n z b

def Updated (n : Nat) (M : Mat) (u b a : Vec) (c : Int) :=
  ∀ z, dot n z (matVec n M u) + c * dot n a u * dot n z a = dot n z b

theorem reciprocity (n : Nat) (M : Mat) (s : ∀ i j, M i j = M j i) (z u : Vec) :
    dot n z (matVec n M u) = dot n u (matVec n M z) := by
  rw [dot_comm, dot_matVec_transpose]
  apply finSum_ext
  intro i _
  apply congrArg (fun t => u i * t)
  apply finSum_ext
  intro j _
  exact congrArg (· * z j) (s j i)

theorem updateScalar (r t p q c g : Int)
    (a : t + c*q*p = r) (b : q + c*q*g = p) :
    (1+c*g)*(r-t) = c*(p*p) := by
  have h : r-t = c*q*p := by
    rw [← a, isub_eq, iadd_comm t, iadd_assoc, iadd_neg_right, iadd_zero]
  have k : (1+c*g)*q = p := by
    rw [iadd_mul, ione_mul, imul_assoc, imul_comm g, ← imul_assoc, b]
  rw [h, ← imul_assoc, ← imul_assoc, imul_comm (1+c*g) c, imul_assoc c, k, imul_assoc]

theorem shermanMorrison (n : Nat) (M : Mat) (v w u b a : Vec) (c : Int)
    (s : ∀ i j, M i j = M j i) (hv : System n M v b) (hw : System n M w a)
    (hu : Updated n M u b a c) :
    (1+c*dot n a w)*(dot n b v-dot n b u) = c*(dot n a v*dot n a v) := by
  have h := hu v
  have k := hu w
  rw [reciprocity n M s v u, hv, dot_comm n u b, dot_comm n v a, dot_comm n v b] at h
  rw [reciprocity n M s w u, hw, dot_comm n u a, dot_comm n w a, ← hv w,
      reciprocity n M s w v, hw, dot_comm n v a] at k
  exact updateScalar _ _ _ _ _ _ h k

theorem rayleigh (c g p r t : Int) (hc : 1 ≤ c) (hg : 0 ≤ g)
    (h : (1+c*g)*(r-t) = c*(p*p)) : t ≤ r ∧ (t = r ↔ p = 0) := by
  have hd := iadd_le_iadd_af (ile_refl_af 1) (imul_nonneg_af (nonnegWeight hc) hg)
  rw [iadd_zero] at hd
  constructor
  · apply ile_of_sub_nonneg
    apply int_nonneg_of_mul_pos_left hd
    rw [h]
    exact imul_nonneg_af (nonnegWeight hc) (isq_nonneg_af _)
  · constructor
    · intro e
      rw [e, isub_self, imul_zero] at h
      exact int_eq_zero_of_sq_zero (cancelPositive hc h.symm)
    · intro e
      rw [e, imul_zero, imul_zero] at h
      exact (isub_eq_zero_iff.mp (cancelPositive hd h)).symm

def perturb (M : Mat) (a : Vec) (c : Int) : Mat :=
  fun i j => M i j + c * a i * a j

theorem weakSystem {n : Nat} {M : Mat} {v b : Vec}
    (h : ∀ i, i < n → matVec n M v i = b i) : System n M v b := by
  intro z
  exact finSum_ext n _ _ fun i hi => congrArg (z i * ·) (h i hi)

theorem weakUpdate {n : Nat} {M : Mat} {a u b : Vec} {c : Int}
    (h : ∀ i, i < n → matVec n (perturb M a c) u i = b i) : Updated n M u b a c := by
  intro z
  rw [← weakSystem h z, ← dot_scale_right, ← dot_add_right]
  apply finSum_ext
  intro i _
  apply congrArg (z i * ·)
  change matVec n M u i + c * dot n a u * a i =
    finSum n (fun j => (M i j + c * a i * a j) * u j)
  rw [imul_assoc c, imul_comm (dot n a u), ← imul_assoc]
  unfold dot matVec
  rw [← finSum_scale, ← finSum_add]
  apply finSum_ext
  intro j _
  rw [iadd_mul, imul_assoc (c * a i)]

theorem rankOne (n : Nat) (M : Mat) (v w u b a : Vec) (c : Int)
    (s : ∀ i j, M i j = M j i)
    (hv : ∀ i, i < n → matVec n M v i = b i)
    (hw : ∀ i, i < n → matVec n M w i = a i)
    (hu : ∀ i, i < n → matVec n (perturb M a c) u i = b i) :
    (1+c*dot n a w)*(dot n b v-dot n b u) = c*(dot n a v*dot n a v) :=
  shermanMorrison n M v w u b a c s (weakSystem hv) (weakSystem hw) (weakUpdate hu)

theorem strictRayleigh (c g p r t : Int) (hc : 1 ≤ c) (hg : 0 ≤ g) (hp : p ≠ 0)
    (h : (1+c*g)*(r-t) = c*(p*p)) : t < r := by
  have a := rayleigh c g p r t hc hg h
  obtain ⟨k,hk⟩ := (izdiff_le_iff_nonneg t r).mp a.1
  cases k with
  | zero =>
    exact False.elim (hp (a.2.mp (hk.trans (iadd_zero t)).symm))
  | succ k =>
    change t + 1 ≤ r
    apply (izdiff_le_iff_nonneg _ _).mpr
    refine ⟨k, ?_⟩
    rw [hk, iadd_assoc, Nat.add_comm k 1]
    rfl
end Network
