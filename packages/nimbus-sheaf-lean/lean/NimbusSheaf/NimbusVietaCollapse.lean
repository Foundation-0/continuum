/-
SPDX-License-Identifier: Apache-2.0
NimbusSheaf/NimbusVietaCollapse.lean

Clean-room Pure-Init Lean 4.36.0 formalization of the Exact Vieta Collapse Theorem
for shared-control-point Bernstein-Bezier simplex manifolds over `RatQ`.

Main theorems:
  1. Exact duplicate-free combinatorial enumeration of all `binom n r` binary
     multi-indices `alpha : Fin n -> Bool` with Hamming weight `r` (`chooseMasks`).
  2. Peak normalization (`normalizedFaceBezier_peak_one`): `r^r * prod_{alpha_i} w_i = 1`
     at the face centroid `w_i = 1/r`.
  3. Exact Vieta Collapse (`vieta_collapse_general`, `vieta_collapse_r1`,
     `vieta_collapse_r2`, `vieta_collapse_r3`): summing normalized degree-r face
     polynomials with shared control point `P_r` over all `binom n r` faces collapses
     identically to `r^r * elemSymm n r w * P_r`.
  4. Vieta generating polynomial identity `prod_i (1 + t * w_i) = sum_r e_r(w) t^r`
     and Newton O(N) power-sum identities for r = 1, 2, 3.
  5. Rank-<=3 subspace collapse (`bezierManifold3_eq_vieta`), exact vertex
     interpolation (`elemSymm_basis_eq_zero_of_ge_two`, `bezierManifold3_vertex_exact`),
     and strict non-linearity / curved-simplex witnesses (`curved_simplex_not_affine`,
     `curved_simplex_delta2_witness`).

Zero Mathlib, zero Float, zero Classical.choice, zero sorryAx, zero native_decide.
-/

import NimbusSheaf.RatQ

namespace NimbusSheaf

-- ============================================================================
-- 1. Simplex Predicate & Exact Binomial Face Mask Enumeration
-- ============================================================================

def IsSimplex (n : Nat) (w : Vec n) : Prop :=
  (∀ i : Fin n, (0 : RatQ) ≤ w i) ∧ finSum n w = 1

theorem vecBasis_isSimplex (n : Nat) (k : Fin n) : IsSimplex n (vecBasis n k) := by
  constructor
  · intro i
    unfold vecBasis
    by_cases h : i = k
    · rw [ite_eq_left h]; exact RatQ.zero_le_one
    · rw [ite_eq_right h]; exact RatQ.le_refl 0
  · unfold vecBasis
    exact finSum_ite_eq n k (fun _ => (1 : RatQ))

abbrev FaceMask (n : Nat) : Type := Fin n → Bool

def faceDegree : (n : Nat) → FaceMask n → Nat
  | 0, _ => 0
  | n + 1, α => faceDegree n (fun i => α i.castSucc) + (if α (Fin.last n) then 1 else 0)

def extendMask {n : Nat} (α : FaceMask n) (b : Bool) : FaceMask (n + 1) :=
  fun i => if h : i.val < n then α ⟨i.val, h⟩ else b

theorem extendMask_castSucc {n : Nat} (α : FaceMask n) (b : Bool) (i : Fin n) :
    extendMask α b i.castSucc = α i := by
  unfold extendMask
  have hlt : i.castSucc.val < n := i.isLt
  rw [dite_eq_left hlt]
  rfl

theorem extendMask_last {n : Nat} (α : FaceMask n) (b : Bool) :
    extendMask α b (Fin.last n) = b := by
  unfold extendMask
  have hnot : ¬ ((Fin.last n).val < n) := by
    change ¬ (n < n)
    omega
  rw [dite_eq_right hnot]

theorem extendMask_inj {n : Nat} {α β : FaceMask n} {b1 b2 : Bool}
    (h : extendMask α b1 = extendMask β b2) : α = β ∧ b1 = b2 := by
  constructor
  · funext i
    have hi := congrFun h i.castSucc
    rw [extendMask_castSucc, extendMask_castSucc] at hi
    exact hi
  · have hl := congrFun h (Fin.last n)
    rw [extendMask_last, extendMask_last] at hl
    exact hl

theorem extendMask_eta {n : Nat} (α : FaceMask (n + 1)) :
    extendMask (fun i => α i.castSucc) (α (Fin.last n)) = α := by
  funext i
  unfold extendMask
  by_cases h : i.val < n
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    have hl : i = Fin.last n := Fin.ext (by have := i.isLt; change i.val = n; omega)
    rw [hl]

theorem faceDegree_extendMask {n : Nat} (α : FaceMask n) (b : Bool) :
    faceDegree (n + 1) (extendMask α b) = faceDegree n α + (if b then 1 else 0) := by
  change faceDegree n (fun i => extendMask α b i.castSucc) + (if extendMask α b (Fin.last n) then 1 else 0) = _
  have h1 : (fun i : Fin n => extendMask α b i.castSucc) = α := by
    funext i
    exact extendMask_castSucc α b i
  rw [h1, extendMask_last]

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => binom n (r + 1) + binom n r

def chooseMasks : (n r : Nat) → List (FaceMask n)
  | _, 0 => [fun _ => false]
  | 0, _ + 1 => []
  | n + 1, r + 1 =>
      (chooseMasks n (r + 1)).map (fun α => extendMask α false)
      ++ (chooseMasks n r).map (fun α => extendMask α true)

theorem chooseMasks_length (n r : Nat) : (chooseMasks n r).length = binom n r := by
  induction n generalizing r with
  | zero =>
      cases r with
      | zero => rfl
      | succ k => rfl
  | succ m ih =>
      cases r with
      | zero => rfl
      | succ k =>
          unfold chooseMasks binom
          rw [List.length_append, List.length_map, List.length_map, ih (k + 1), ih k]

private theorem faceDegree_false (n : Nat) : faceDegree n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold faceDegree
      rw [ih]
      rfl

private theorem faceDegree_eq_zero_iff (n : Nat) (α : FaceMask n) :
    faceDegree n α = 0 ↔ α = (fun _ => false) := by
  constructor
  · induction n with
    | zero =>
        intro _
        funext i
        exact Fin.elim0 i
    | succ k ih =>
        intro h
        unfold faceDegree at h
        have hlast : α (Fin.last k) = false := by
          cases hb : α (Fin.last k) with
          | false => rfl
          | true =>
              rw [hb] at h
              change faceDegree k (fun i => α i.castSucc) + 1 = 0 at h
              omega
        rw [hlast] at h
        change faceDegree k (fun i => α i.castSucc) + 0 = 0 at h
        have hprev := ih (fun i => α i.castSucc) (by omega)
        funext i
        by_cases hlt : i.val < k
        · have hi := congrFun hprev ⟨i.val, hlt⟩
          exact hi
        · have hl : i = Fin.last k := Fin.ext (by have := i.isLt; change i.val = k; omega)
          rw [hl, hlast]
  · intro h
    rw [h]
    exact faceDegree_false n

theorem mem_chooseMasks_iff (n r : Nat) (α : FaceMask n) :
    α ∈ chooseMasks n r ↔ faceDegree n α = r := by
  induction n generalizing r with
  | zero =>
      cases r with
      | zero =>
          unfold chooseMasks faceDegree
          constructor
          · intro _; rfl
          · intro _
            have hα : α = (fun _ => false) := funext (fun i => Fin.elim0 i)
            rw [hα]
            exact List.mem_singleton.mpr rfl
      | succ k =>
          unfold chooseMasks faceDegree
          constructor
          · intro h; exact absurd h List.not_mem_nil
          · intro h; exact Nat.noConfusion h
  | succ m ih =>
      cases r with
      | zero =>
          unfold chooseMasks
          rw [List.mem_singleton, faceDegree_eq_zero_iff]
      | succ k =>
          unfold chooseMasks
          rw [List.mem_append, List.mem_map, List.mem_map]
          constructor
          · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩)
            · rw [faceDegree_extendMask, (ih (k + 1) β).mp hβ]
              rfl
            · rw [faceDegree_extendMask, (ih k β).mp hβ]
              rfl
          · intro hdeg
            have heta := extendMask_eta α
            rw [← heta] at hdeg ⊢
            rw [faceDegree_extendMask] at hdeg
            cases hb : α (Fin.last m) with
            | false =>
                rw [hb] at hdeg
                left
                refine ⟨fun i => α i.castSucc, (ih (k + 1) (fun i => α i.castSucc)).mpr ?_, rfl⟩
                change faceDegree m (fun i => α i.castSucc) + 0 = k + 1 at hdeg
                exact hdeg
            | true =>
                rw [hb] at hdeg
                right
                refine ⟨fun i => α i.castSucc, (ih k (fun i => α i.castSucc)).mpr ?_, rfl⟩
                change faceDegree m (fun i => α i.castSucc) + 1 = k + 1 at hdeg
                exact Nat.succ.inj hdeg

private theorem pairwise_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {xs : List α} (hp : List.Pairwise (· ≠ ·) xs) : List.Pairwise (· ≠ ·) (xs.map f) := by
  induction hp with
  | nil => exact List.Pairwise.nil
  | @cons a l hall _ ih =>
      rw [List.map_cons]
      refine List.Pairwise.cons ?_ ih
      intro b hb heq
      rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      exact hall x hx (hinj a x heq)

private theorem pairwise_append_ne {α : Type} {xs ys : List α}
    (hx : List.Pairwise (· ≠ ·) xs) (hy : List.Pairwise (· ≠ ·) ys)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :
    List.Pairwise (· ≠ ·) (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons a l hall _ ih =>
      rw [List.cons_append]
      refine List.Pairwise.cons ?_ (ih (fun x hx' y hy' => hdisj x (List.mem_cons_of_mem a hx') y hy'))
      intro b hb
      rcases List.mem_append.mp hb with hbl | hby
      · exact hall b hbl
      · exact hdisj a (List.mem_cons_self) b hby

/-- Every binary multi-index in `chooseMasks n r` is pairwise distinct (zero duplicate faces). -/
theorem chooseMasks_nodup (n r : Nat) : List.Pairwise (· ≠ ·) (chooseMasks n r) := by
  induction n generalizing r with
  | zero =>
      cases r with
      | zero => exact List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil
      | succ _ => exact List.Pairwise.nil
  | succ m ih =>
      cases r with
      | zero => exact List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil
      | succ k =>
          unfold chooseMasks
          have h1 := @pairwise_map_of_inj (FaceMask m) (FaceMask (m + 1))
            (fun α => extendMask α false) (fun _ _ h => (extendMask_inj h).1) _ (ih (k + 1))
          have h2 := @pairwise_map_of_inj (FaceMask m) (FaceMask (m + 1))
            (fun α => extendMask α true) (fun _ _ h => (extendMask_inj h).1) _ (ih k)
          refine pairwise_append_ne h1 h2 ?_
          intro x hx y hy heq
          rcases List.mem_map.mp hx with ⟨α, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨β, _, rfl⟩
          have hb := (extendMask_inj heq).2
          exact Bool.noConfusion hb

-- ============================================================================
-- 2. Face Monomials, Normalized Bezier Basis, and Centroid Peak Normalization
-- ============================================================================

def faceProd : (n : Nat) → FaceMask n → Vec n → RatQ
  | 0, _, _ => 1
  | n + 1, α, w =>
      let tail := faceProd n (fun i => α i.castSucc) (fun i => w i.castSucc)
      if α (Fin.last n) then tail * w (Fin.last n) else tail

theorem faceProd_extendMask_false {n : Nat} (α : FaceMask n) (w : Vec (n + 1)) :
    faceProd (n + 1) (extendMask α false) w = faceProd n α (fun i => w i.castSucc) := by
  change (if extendMask α false (Fin.last n) then
      faceProd n (fun i => extendMask α false i.castSucc) (fun i => w i.castSucc) * w (Fin.last n)
    else faceProd n (fun i => extendMask α false i.castSucc) (fun i => w i.castSucc)) = _
  have h1 : (fun i : Fin n => extendMask α false i.castSucc) = α := by
    funext i; exact extendMask_castSucc α false i
  rw [h1, extendMask_last]
  rfl

theorem faceProd_extendMask_true {n : Nat} (α : FaceMask n) (w : Vec (n + 1)) :
    faceProd (n + 1) (extendMask α true) w = faceProd n α (fun i => w i.castSucc) * w (Fin.last n) := by
  change (if extendMask α true (Fin.last n) then
      faceProd n (fun i => extendMask α true i.castSucc) (fun i => w i.castSucc) * w (Fin.last n)
    else faceProd n (fun i => extendMask α true i.castSucc) (fun i => w i.castSucc)) = _
  have h1 : (fun i : Fin n => extendMask α true i.castSucc) = α := by
    funext i; exact extendMask_castSucc α true i
  rw [h1, extendMask_last]
  rfl

def normalizedFaceBezier (n r : Nat) (α : FaceMask n) (w : Vec n) : RatQ :=
  (RatQ.ofNat r ^ r) * faceProd n α w

theorem faceProd_const_on_support (n : Nat) (α : FaceMask n) (c : RatQ) (w : Vec n)
    (hw : ∀ i : Fin n, α i = true → w i = c) :
    faceProd n α w = c ^ (faceDegree n α) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have hih := ih (fun i => α i.castSucc) (fun i => w i.castSucc) (fun i hi => hw i.castSucc hi)
      change (if α (Fin.last m) then
          faceProd m (fun i => α i.castSucc) (fun i => w i.castSucc) * w (Fin.last m)
        else faceProd m (fun i => α i.castSucc) (fun i => w i.castSucc))
        = c ^ (faceDegree m (fun i => α i.castSucc) + (if α (Fin.last m) then 1 else 0))
      cases hb : α (Fin.last m) with
      | false =>
          change faceProd m (fun i => α i.castSucc) (fun i => w i.castSucc)
              = c ^ (faceDegree m (fun i => α i.castSucc) + 0)
          rw [hih, Nat.add_zero]
      | true =>
          change faceProd m (fun i => α i.castSucc) (fun i => w i.castSucc) * w (Fin.last m)
              = c ^ (faceDegree m (fun i => α i.castSucc) + 1)
          rw [hih, hw (Fin.last m) hb]
          rfl

/-- Peak normalization theorem: at the degree-r face centroid (`w_i = 1/r` for `alpha i = true`),
the normalized degree-r Bezier basis polynomial equals `1` identically. -/
theorem normalizedFaceBezier_peak_one (n r : Nat) (hr : 0 < r) (α : FaceMask n)
    (hdeg : faceDegree n α = r) (w : Vec n)
    (hw : ∀ i : Fin n, α i = true → w i = RatQ.inv (RatQ.ofNat r)) :
    normalizedFaceBezier n r α w = 1 := by
  unfold normalizedFaceBezier
  rw [faceProd_const_on_support n α (RatQ.inv (RatQ.ofNat r)) w hw, hdeg]
  rw [← RatQ.mul_pow, RatQ.mul_inv_cancel (RatQ.ofNat_ne_zero (by omega)), RatQ.one_pow]

-- ============================================================================
-- 3. Inductive Elementary Symmetric Polynomials & Exact Vieta Collapse
-- ============================================================================

def elemSymm : (n r : Nat) → Vec n → RatQ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | n + 1, r + 1, w =>
      elemSymm n (r + 1) (fun i => w i.castSucc)
      + elemSymm n r (fun i => w i.castSucc) * w (Fin.last n)

theorem elemSymm_zero (n : Nat) (w : Vec n) : elemSymm n 0 w = 1 := by
  cases n <;> rfl

/-- Exact combinatorial identity: summing `faceProd n alpha w` over all `binom n r` binary
face masks equals `elemSymm n r w` for arbitrary dimension `n` and degree `r`. -/
theorem faceProd_sum_eq_elemSymm (n r : Nat) (w : Vec n) :
    listSum ((chooseMasks n r).map (fun α => faceProd n α w)) = elemSymm n r w := by
  induction n generalizing r with
  | zero =>
      cases r with
      | zero =>
          unfold chooseMasks elemSymm faceProd
          rw [List.map_cons, List.map_nil, listSum_cons, listSum_nil, RatQ.add_zero]
      | succ k =>
          rfl
  | succ m ih =>
      cases r with
      | zero =>
          unfold chooseMasks elemSymm
          rw [List.map_cons, List.map_nil, listSum_cons, listSum_nil, RatQ.add_zero]
          have hfp : ∀ k : Nat, ∀ v : Vec k, faceProd k (fun _ => false) v = 1 := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ p ihp =>
                intro v
                unfold faceProd
                exact ihp (fun i => v i.castSucc)
          exact hfp (m + 1) w
      | succ k =>
          unfold chooseMasks elemSymm
          rw [List.map_append, listSum_append, List.map_map, List.map_map]
          have hleft : ((chooseMasks m (k + 1)).map ((fun α => faceProd (m + 1) α w) ∘ (fun α => extendMask α false)))
              = (chooseMasks m (k + 1)).map (fun α => faceProd m α (fun i => w i.castSucc)) := by
            apply List.map_congr_left
            intro α _
            exact faceProd_extendMask_false α w
          have hright : ((chooseMasks m k).map ((fun α => faceProd (m + 1) α w) ∘ (fun α => extendMask α true)))
              = (chooseMasks m k).map (fun α => faceProd m α (fun i => w i.castSucc) * w (Fin.last m)) := by
            apply List.map_congr_left
            intro α _
            exact faceProd_extendMask_true α w
          rw [hleft, hright, listSum_map_mul_right, ih (k + 1), ih k]

def bezierSharedFaceSum {d : Nat} (n r : Nat) (w : Vec n) (P : Vec d) : Vec d :=
  fun c => listSum ((chooseMasks n r).map (fun α => normalizedFaceBezier n r α w * P c))

/-- Exact Vieta Collapse Theorem (arbitrary dimension `n` and degree `r`):
summing the normalized degree-r face Bezier polynomials with shared control vector `P`
over all `binom n r` faces collapses identically to `(r^r * elemSymm n r w) * P`. -/
theorem vieta_collapse_general {d : Nat} (n r : Nat) (w : Vec n) (P : Vec d) (c : Fin d) :
    bezierSharedFaceSum n r w P c = ((RatQ.ofNat r ^ r) * elemSymm n r w) * P c := by
  unfold bezierSharedFaceSum normalizedFaceBezier
  rw [listSum_map_mul_right (P c) (chooseMasks n r) (fun α => (RatQ.ofNat r ^ r) * faceProd n α w)]
  rw [listSum_map_mul_left (RatQ.ofNat r ^ r) (chooseMasks n r) (fun α => faceProd n α w)]
  rw [faceProd_sum_eq_elemSymm n r w]

-- ============================================================================
-- 4. Explicit Ordered-Index Sums for r = 1, 2, 3 and Newton O(N) Identities
-- ============================================================================

def orderedSum1 (n : Nat) (w : Vec n) : RatQ :=
  finSum n w

def orderedSum2 (n : Nat) (w : Vec n) : RatQ :=
  finSum n (fun i => finSum n (fun j => if i.val < j.val then w i * w j else 0))

def orderedSum3 (n : Nat) (w : Vec n) : RatQ :=
  finSum n (fun i => finSum n (fun j => finSum n (fun k =>
    if i.val < j.val ∧ j.val < k.val then w i * w j * w k else 0)))

theorem elemSymm_one_eq_orderedSum1 (n : Nat) (w : Vec n) :
    elemSymm n 1 w = orderedSum1 n w := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change elemSymm m 1 (fun i => w i.castSucc) + elemSymm m 0 (fun i => w i.castSucc) * w (Fin.last m)
          = finSum (m + 1) w
      rw [finSum_succ, ih (fun i => w i.castSucc), elemSymm_zero, RatQ.one_mul]
      rfl

theorem elemSymm_two_eq_orderedSum2 (n : Nat) (w : Vec n) :
    elemSymm n 2 w = orderedSum2 n w := by
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold orderedSum2
      rw [finSum_succ]
      have hlast_zero : finSum (m + 1) (fun j => if (Fin.last m).val < j.val then w (Fin.last m) * w j else 0) = 0 := by
        have hz : finSum (m + 1) (fun j => if (Fin.last m).val < j.val then w (Fin.last m) * w j else 0)
            = finSum (m + 1) (fun _ => (0 : RatQ)) := by
          apply finSum_congr (m + 1)
          intro j
          have hnot : ¬ ((Fin.last m).val < j.val) := by
            have := j.isLt; change ¬ (m < j.val); omega
          rw [ite_eq_right hnot]
        rw [hz, finSum_const_zero]
      rw [hlast_zero, RatQ.add_zero]
      have hsplit : finSum m (fun i => finSum (m + 1) (fun j => if i.castSucc.val < j.val then w i.castSucc * w j else 0))
          = finSum m (fun i =>
              finSum m (fun j => if i.val < j.val then w i.castSucc * w j.castSucc else 0)
              + w i.castSucc * w (Fin.last m)) := by
        apply finSum_congr m
        intro i
        rw [finSum_succ]
        have hlt : i.castSucc.val < (Fin.last m).val := i.isLt
        rw [ite_eq_left hlt]
        rfl
      rw [hsplit, finSum_add, ← finSum_mul_right m (w (Fin.last m)) (fun i => w i.castSucc)]
      have h1 : elemSymm m 1 (fun i => w i.castSucc) = finSum m (fun i => w i.castSucc) :=
        elemSymm_one_eq_orderedSum1 m (fun i => w i.castSucc)
      have h2 : elemSymm m 2 (fun i => w i.castSucc) = orderedSum2 m (fun i => w i.castSucc) :=
        ih (fun i => w i.castSucc)
      unfold elemSymm
      rw [h2, h1]
      rfl

theorem elemSymm_three_eq_orderedSum3 (n : Nat) (w : Vec n) :
    elemSymm n 3 w = orderedSum3 n w := by
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold orderedSum3
      rw [finSum_succ]
      have hlast_i : finSum (m + 1) (fun j => finSum (m + 1) (fun k =>
          if (Fin.last m).val < j.val ∧ j.val < k.val then w (Fin.last m) * w j * w k else 0)) = 0 := by
        rw [finSum_congr (m + 1) (fun j => by
          rw [finSum_congr (m + 1) (fun k => by
            have hnot : ¬ ((Fin.last m).val < j.val ∧ j.val < k.val) := by
              have := j.isLt; change ¬ (m < j.val ∧ j.val < k.val); omega
            exact ite_eq_right hnot), finSum_const_zero]), finSum_const_zero]
      rw [hlast_i, RatQ.add_zero]
      have hsplit_j : finSum m (fun i => finSum (m + 1) (fun j => finSum (m + 1) (fun k =>
          if i.castSucc.val < j.val ∧ j.val < k.val then w i.castSucc * w j * w k else 0)))
          = finSum m (fun i => finSum m (fun j =>
              finSum m (fun k => if i.val < j.val ∧ j.val < k.val then w i.castSucc * w j.castSucc * w k.castSucc else 0)
              + (if i.val < j.val then w i.castSucc * w j.castSucc * w (Fin.last m) else 0))) := by
        apply finSum_congr m
        intro i
        rw [finSum_succ]
        have hlast_j : finSum (m + 1) (fun k =>
            if i.castSucc.val < (Fin.last m).val ∧ (Fin.last m).val < k.val then
              w i.castSucc * w (Fin.last m) * w k else 0) = 0 := by
          rw [finSum_congr (m + 1) (fun k => by
            have hnot : ¬ (i.castSucc.val < (Fin.last m).val ∧ (Fin.last m).val < k.val) := by
              have := k.isLt; change ¬ (i.val < m ∧ m < k.val); omega
            exact ite_eq_right hnot), finSum_const_zero]
        rw [hlast_j, RatQ.add_zero]
        apply finSum_congr m
        intro j
        rw [finSum_succ]
        have hjlt : j.castSucc.val < (Fin.last m).val := j.isLt
        by_cases hij : i.val < j.val
        · have hboth : i.castSucc.val < j.castSucc.val ∧ j.castSucc.val < (Fin.last m).val := ⟨hij, hjlt⟩
          rw [ite_eq_left hboth, ite_eq_left hij]
          rfl
        · have hnot : ¬ (i.castSucc.val < j.castSucc.val ∧ j.castSucc.val < (Fin.last m).val) :=
            fun h => hij h.1
          rw [ite_eq_right hnot, ite_eq_right hij]
          rfl
      rw [hsplit_j]
      rw [finSum_congr m (fun i => finSum_add m _ _), finSum_add]
      have htail : finSum m (fun i => finSum m (fun j =>
          if i.val < j.val then w i.castSucc * w j.castSucc * w (Fin.last m) else 0))
          = orderedSum2 m (fun i => w i.castSucc) * w (Fin.last m) := by
        unfold orderedSum2
        rw [finSum_mul_right]
        apply finSum_congr m
        intro i
        rw [finSum_mul_right]
        apply finSum_congr m
        intro j
        by_cases hij : i.val < j.val
        · rw [ite_eq_left hij, ite_eq_left hij]
        · rw [ite_eq_right hij, ite_eq_right hij, RatQ.zero_mul]
      rw [htail]
      have h2 := elemSymm_two_eq_orderedSum2 m (fun i => w i.castSucc)
      have h3 := ih (fun i => w i.castSucc)
      unfold elemSymm
      rw [h3, h2]
      rfl

theorem vieta_collapse_r1 {d : Nat} (n : Nat) (w : Vec n) (P : Vec d) (c : Fin d) :
    bezierSharedFaceSum n 1 w P c = orderedSum1 n w * P c := by
  rw [vieta_collapse_general, RatQ.pow_one, RatQ.ofNat_one, RatQ.one_mul, elemSymm_one_eq_orderedSum1]

theorem vieta_collapse_r2 {d : Nat} (n : Nat) (w : Vec n) (P : Vec d) (c : Fin d) :
    bezierSharedFaceSum n 2 w P c = ((4 : RatQ) * orderedSum2 n w) * P c := by
  rw [vieta_collapse_general, elemSymm_two_eq_orderedSum2]
  have h4 : RatQ.ofNat 2 ^ (2 : Nat) = (4 : RatQ) := by decide
  rw [h4]

theorem vieta_collapse_r3 {d : Nat} (n : Nat) (w : Vec n) (P : Vec d) (c : Fin d) :
    bezierSharedFaceSum n 3 w P c = ((27 : RatQ) * orderedSum3 n w) * P c := by
  rw [vieta_collapse_general, elemSymm_three_eq_orderedSum3]
  have h27 : RatQ.ofNat 3 ^ (3 : Nat) = (27 : RatQ) := by decide
  rw [h27]

theorem elemSymm_gt_eq_zero (n r : Nat) (h : n < r) (w : Vec n) :
    elemSymm n r w = 0 := by
  induction n generalizing r with
  | zero =>
      cases r with
      | zero => omega
      | succ _ => rfl
  | succ m ih =>
      cases r with
      | zero => omega
      | succ k =>
          unfold elemSymm
          rw [ih (k + 1) (by omega), ih k (by omega), RatQ.zero_mul, RatQ.add_zero]

theorem elemSymm_top_eq_finProd (n : Nat) (w : Vec n) :
    elemSymm n n w = finProd n w := by
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold elemSymm
      rw [finProd_succ, elemSymm_gt_eq_zero m (m + 1) (Nat.lt_succ_self m), RatQ.zero_add, ih]

/-- Vieta's Generating Polynomial Identity: for arbitrary `n`, `w : Vec n`, and `t : RatQ`,
`prod_{i=0}^{n-1} (1 + t * w_i) = sum_{r=0}^{n} elemSymm n r w * t^r`. -/
theorem vieta_generating_identity (n : Nat) (w : Vec n) (t : RatQ) :
    finProd n (fun i => (1 : RatQ) + t * w i) =
    finSum (n + 1) (fun r => elemSymm n r.val w * (t ^ r.val)) := by
  induction n with
  | zero =>
      rw [finProd_zero, finSum_succ, finSum_zero, RatQ.zero_add]
      change (1 : RatQ) = (1 : RatQ) * (1 : RatQ)
      rw [RatQ.one_mul]
  | succ m ih =>
      rw [finProd_succ, ih (fun i => w i.castSucc)]
      rw [RatQ.left_distrib, RatQ.mul_one, finSum_mul_right]
      have hterm1 : finSum (m + 1) (fun r => elemSymm m r.val (fun i => w i.castSucc) * t ^ r.val)
          = finSum (m + 2) (fun r => elemSymm m r.val (fun i => w i.castSucc) * t ^ r.val) := by
        rw [finSum_succ (m + 1)]
        have hz : elemSymm m (Fin.last (m + 1)).val (fun i => w i.castSucc) = 0 :=
          elemSymm_gt_eq_zero m (m + 1) (Nat.lt_succ_self m) (fun i => w i.castSucc)
        rw [hz, RatQ.zero_mul, RatQ.add_zero]
        rfl
      have hterm2 : finSum (m + 1) (fun r => elemSymm m r.val (fun i => w i.castSucc) * t ^ r.val * (t * w (Fin.last m)))
          = finSum (m + 2) (fun r =>
              match r.val with
              | 0 => (0 : RatQ)
              | k + 1 => (elemSymm m k (fun i => w i.castSucc) * w (Fin.last m)) * t ^ (k + 1)) := by
        have hshift : ∀ (p : Nat) (g : Nat → RatQ),
            finSum (p + 1) (fun r => match r.val with | 0 => (0 : RatQ) | k + 1 => g k)
            = finSum p (fun r => g r.val) := by
          intro p g
          induction p with
          | zero =>
              rw [finSum_succ, finSum_zero, finSum_zero, RatQ.zero_add]
              rfl
          | succ q ihq =>
              rw [finSum_succ (q + 1)]
              have hcast : finSum (q + 1) (fun r : Fin (q + 1) =>
                  match r.castSucc.val with | 0 => (0 : RatQ) | k + 1 => g k)
                  = finSum (q + 1) (fun r : Fin (q + 1) =>
                  match r.val with | 0 => (0 : RatQ) | k + 1 => g k) :=
                finSum_congr (q + 1) (fun _ => rfl)
              rw [hcast, ihq, finSum_succ q]
              rfl
        rw [hshift (m + 1) (fun k => (elemSymm m k (fun i => w i.castSucc) * w (Fin.last m)) * t ^ (k + 1))]
        apply finSum_congr (m + 1)
        intro r
        rw [RatQ.pow_succ]
        calc elemSymm m r.val (fun i => w i.castSucc) * t ^ r.val * (t * w (Fin.last m))
            = elemSymm m r.val (fun i => w i.castSucc) * (t ^ r.val * (t * w (Fin.last m))) := RatQ.mul_assoc _ _ _
          _ = elemSymm m r.val (fun i => w i.castSucc) * ((t ^ r.val * t) * w (Fin.last m)) := by
                rw [RatQ.mul_assoc (t ^ r.val) t (w (Fin.last m))]
          _ = elemSymm m r.val (fun i => w i.castSucc) * (w (Fin.last m) * (t ^ r.val * t)) := by
                rw [RatQ.mul_comm (t ^ r.val * t) (w (Fin.last m))]
          _ = (elemSymm m r.val (fun i => w i.castSucc) * w (Fin.last m)) * (t ^ r.val * t) := (RatQ.mul_assoc _ _ _).symm
      rw [hterm1, hterm2, ← finSum_add]
      apply finSum_congr (m + 2)
      intro r
      cases hr : r.val with
      | zero =>
          change elemSymm m 0 (fun i => w i.castSucc) * t ^ 0 + 0 = elemSymm (m + 1) 0 w * t ^ 0
          rw [RatQ.add_zero, elemSymm_zero, elemSymm_zero]
      | succ k =>
          change elemSymm m (k + 1) (fun i => w i.castSucc) * t ^ (k + 1)
              + (elemSymm m k (fun i => w i.castSucc) * w (Fin.last m)) * t ^ (k + 1)
              = elemSymm (m + 1) (k + 1) w * t ^ (k + 1)
          rw [← RatQ.right_distrib]
          rfl

-- Newton O(N) Power-Sum Identities

def powerSum (n k : Nat) (w : Vec n) : RatQ :=
  finSum n (fun i => w i ^ k)

theorem newton_identity_e1 (n : Nat) (w : Vec n) :
    elemSymm n 1 w = powerSum n 1 w := by
  rw [elemSymm_one_eq_orderedSum1]
  unfold orderedSum1 powerSum
  exact finSum_congr n (fun i => (RatQ.pow_one (w i)).symm)

theorem newton_identity_e2 (n : Nat) (w : Vec n) :
    (2 : RatQ) * elemSymm n 2 w = powerSum n 1 w * powerSum n 1 w - powerSum n 2 w := by
  induction n with
  | zero =>
      change (2 : RatQ) * (0 : RatQ) = (0 : RatQ) * (0 : RatQ) - (0 : RatQ)
      decide
  | succ m ih =>
      unfold elemSymm powerSum
      rw [finSum_succ, finSum_succ, RatQ.left_distrib, ih (fun i => w i.castSucc)]
      unfold powerSum
      rw [newton_identity_e1 m (fun i => w i.castSucc)]
      unfold powerSum
      have htwo : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
      have hpow1 : w (Fin.last m) ^ (1 : Nat) = w (Fin.last m) := RatQ.pow_one _
      have hpow2 : w (Fin.last m) ^ (2 : Nat) = w (Fin.last m) * w (Fin.last m) := RatQ.pow_two _
      rw [hpow1, hpow2]
      generalize finSum m (fun i => w i.castSucc ^ 1) = s1
      generalize finSum m (fun i => w i.castSucc ^ 2) = s2
      generalize w (Fin.last m) = a
      rw [RatQ.right_distrib s1 a (s1 + a), RatQ.left_distrib s1 s1 a, RatQ.left_distrib a s1 a]
      rw [RatQ.mul_comm a s1, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
      rw [htwo, RatQ.right_distrib (1 : RatQ) (1 : RatQ) (s1 * a), RatQ.one_mul]
      calc (s1 * s1 + (-s2)) + (s1 * a + s1 * a)
          = ((s1 * s1 + s1 * a) + s1 * a) + (-s2) := by
              rw [RatQ.add_right_comm (s1 * s1) (-s2) (s1 * a + s1 * a), ← RatQ.add_assoc (s1 * s1) (s1 * a)]
        _ = ((s1 * s1 + s1 * a) + (s1 * a + a * a)) + ((-s2) + (-(a * a))) := by
              rw [← RatQ.add_assoc (s1 * s1 + s1 * a) (s1 * a) (a * a),
                  RatQ.add_assoc ((s1 * s1 + s1 * a) + s1 * a) (a * a) ((-s2) + (-(a * a))),
                  RatQ.add_left_comm (a * a) (-s2) (-(a * a)),
                  RatQ.add_neg_cancel (a * a), RatQ.add_zero]

theorem newton_identity_e3 (n : Nat) (w : Vec n) :
    (6 : RatQ) * elemSymm n 3 w
      = powerSum n 1 w * powerSum n 1 w * powerSum n 1 w
        - (3 : RatQ) * powerSum n 1 w * powerSum n 2 w
        + (2 : RatQ) * powerSum n 3 w := by
  induction n with
  | zero =>
      change (6 : RatQ) * (0 : RatQ)
          = (0 : RatQ) * (0 : RatQ) * (0 : RatQ) - (3 : RatQ) * (0 : RatQ) * (0 : RatQ) + (2 : RatQ) * (0 : RatQ)
      decide
  | succ m ih =>
      unfold elemSymm powerSum
      rw [finSum_succ, finSum_succ, finSum_succ, RatQ.left_distrib, ih (fun i => w i.castSucc)]
      have h6 : (6 : RatQ) * (elemSymm m 2 (fun i => w i.castSucc) * w (Fin.last m))
          = (3 : RatQ) * ((2 : RatQ) * elemSymm m 2 (fun i => w i.castSucc)) * w (Fin.last m) := by
        have h32 : (6 : RatQ) = (3 : RatQ) * (2 : RatQ) := by decide
        rw [h32, ← RatQ.mul_assoc, RatQ.mul_assoc (3 : RatQ) (2 : RatQ)]
      rw [h6, newton_identity_e2 m (fun i => w i.castSucc)]
      unfold powerSum
      have hp1 : w (Fin.last m) ^ (1 : Nat) = w (Fin.last m) := RatQ.pow_one _
      have hp2 : w (Fin.last m) ^ (2 : Nat) = w (Fin.last m) * w (Fin.last m) := RatQ.pow_two _
      have hp3 : w (Fin.last m) ^ (3 : Nat) = w (Fin.last m) * w (Fin.last m) * w (Fin.last m) := by
        change ((1 * w (Fin.last m)) * w (Fin.last m)) * w (Fin.last m) = _
        rw [RatQ.one_mul]
      rw [hp1, hp2, hp3]
      generalize finSum m (fun i => w i.castSucc ^ 1) = s1
      generalize finSum m (fun i => w i.castSucc ^ 2) = s2
      generalize finSum m (fun i => w i.castSucc ^ 3) = s3
      generalize w (Fin.last m) = a
      -- Pure ring identity in (s1, s2, s3, a):
      -- (s1^3 - 3 s1 s2 + 2 s3) + 3 (s1^2 - s2) a
      -- = (s1 + a)^3 - 3 (s1 + a)(s2 + a^2) + 2 (s3 + a^3)
      have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
      have h3 : (3 : RatQ) = (1 : RatQ) + (1 : RatQ) + (1 : RatQ) := by decide
      -- Show difference RHS - LHS = 0 by expanding both in s1, s2, s3, a
      apply RatQ.eq_of_sub_eq_zero
      have hcube : (s1 + a) * (s1 + a) * (s1 + a)
          = s1 * s1 * s1 + (3 : RatQ) * (s1 * s1 * a) + (3 : RatQ) * (s1 * (a * a)) + a * a * a := by
        rw [RatQ.right_distrib s1 a (s1 + a), RatQ.left_distrib s1 s1 a, RatQ.left_distrib a s1 a]
        rw [RatQ.mul_comm a s1]
        rw [RatQ.right_distrib (s1 * s1 + s1 * a) (s1 * a + a * a) (s1 + a)]
        rw [RatQ.right_distrib (s1 * s1) (s1 * a) (s1 + a), RatQ.right_distrib (s1 * a) (a * a) (s1 + a)]
        rw [RatQ.left_distrib (s1 * s1) s1 a, RatQ.left_distrib (s1 * a) s1 a,
            RatQ.left_distrib (a * a) s1 a]
        have c1 : s1 * a * s1 = s1 * s1 * a := RatQ.mul_right_comm s1 a s1
        have c2 : s1 * a * a = s1 * (a * a) := RatQ.mul_assoc s1 a a
        have c3 : a * a * s1 = s1 * (a * a) := RatQ.mul_comm (a * a) s1
        rw [c1, c2, c3, h3]
        rw [RatQ.right_distrib, RatQ.right_distrib, RatQ.right_distrib, RatQ.right_distrib,
            RatQ.one_mul, RatQ.one_mul]
        -- Both sides are sums of s1^3, three (s1^2 a), three (s1 a^2), a^3
        generalize s1 * s1 * s1 = u0
        generalize s1 * s1 * a = u1
        generalize s1 * (a * a) = u2
        generalize a * a * a = u3
        calc ((u0 + u1) + (u1 + u2)) + ((u1 + u2) + (u2 + u3))
            = (u0 + (u1 + u1) + u2) + (u1 + (u2 + u2) + u3) := by
                rw [RatQ.add_assoc u0 u1 (u1 + u2), ← RatQ.add_assoc u1 u1 u2, ← RatQ.add_assoc u0 (u1 + u1) u2,
                    RatQ.add_assoc u1 u2 (u2 + u3), ← RatQ.add_assoc u2 u2 u3, ← RatQ.add_assoc u1 (u2 + u2) u3]
          _ = ((u0 + (u1 + u1 + u1)) + (u2 + u2 + u2)) + u3 := by
                rw [← RatQ.add_assoc (u0 + (u1 + u1) + u2) (u1 + (u2 + u2)) u3]
                congr 1
                calc (u0 + (u1 + u1) + u2) + (u1 + (u2 + u2))
                    = (u0 + (u1 + u1)) + (u2 + (u1 + (u2 + u2))) := RatQ.add_assoc _ _ _
                  _ = (u0 + (u1 + u1)) + (u1 + (u2 + (u2 + u2))) := by
                        rw [RatQ.add_left_comm u2 u1 (u2 + u2)]
                  _ = ((u0 + (u1 + u1)) + u1) + (u2 + (u2 + u2)) := (RatQ.add_assoc _ _ _).symm
                  _ = (u0 + (u1 + u1 + u1)) + (u2 + u2 + u2) := by
                        rw [RatQ.add_assoc u0 (u1 + u1) u1, RatQ.add_assoc u2 u2 u2]
      have hmid : (3 : RatQ) * (s1 + a) * (s2 + a * a)
          = (3 : RatQ) * s1 * s2 + (3 : RatQ) * (s1 * (a * a))
            + (3 : RatQ) * (s2 * a) + (3 : RatQ) * (a * a * a) := by
        rw [RatQ.left_distrib (3 : RatQ) s1 a, RatQ.right_distrib ((3 : RatQ) * s1) ((3 : RatQ) * a) (s2 + a * a)]
        rw [RatQ.left_distrib ((3 : RatQ) * s1) s2 (a * a), RatQ.left_distrib ((3 : RatQ) * a) s2 (a * a)]
        rw [RatQ.mul_assoc (3 : RatQ) s1 (a * a), RatQ.mul_assoc (3 : RatQ) a s2, RatQ.mul_comm a s2,
            RatQ.mul_assoc (3 : RatQ) a (a * a), ← RatQ.mul_assoc a a a,
            ← RatQ.add_assoc]
      have h2s : (2 : RatQ) * (s3 + a * a * a) = (2 : RatQ) * s3 + (2 : RatQ) * (a * a * a) :=
        RatQ.left_distrib _ _ _
      have h3a : (3 : RatQ) * (s1 * s1 - s2) * a = (3 : RatQ) * (s1 * s1 * a) - (3 : RatQ) * (s2 * a) := by
        rw [RatQ.mul_sub, RatQ.sub_mul, RatQ.mul_assoc (3 : RatQ) (s1 * s1) a, RatQ.mul_assoc (3 : RatQ) s2 a]
      rw [hcube, hmid, h2s, h3a]
      -- Now all terms are linear combinations of u0..u5; cancel pairwise!
      generalize s1 * s1 * s1 = u0
      generalize (3 : RatQ) * s1 * s2 = u1
      generalize (2 : RatQ) * s3 = u2
      generalize (3 : RatQ) * (s1 * s1 * a) = u3
      generalize (3 : RatQ) * (s2 * a) = u4
      generalize (3 : RatQ) * (s1 * (a * a)) = u5
      generalize a * a * a = u6
      have hu6 : u6 + (2 : RatQ) * u6 = (3 : RatQ) * u6 := by
        rw [h2, h3, RatQ.right_distrib, RatQ.right_distrib, RatQ.right_distrib, RatQ.one_mul, RatQ.add_assoc]
      -- Prove LHS = RHS directly by cancelling u5 and u6, then sub_self
      have heq : (u0 - u1 + u2) + (u3 - u4)
          = (u0 + u3 + u5 + u6) - (u1 + u5 + u4 + (3 : RatQ) * u6) + (u2 + (2 : RatQ) * u6) := by
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
        rw [RatQ.neg_add, RatQ.neg_add, RatQ.neg_add]
        -- Group u5 + (-u5) = 0 and (u6 + 2*u6) + (-(3*u6)) = 0
        have hrhs : ((u0 + u3 + u5 + u6) + (((-u1) + (-u5)) + (-u4) + (-((3 : RatQ) * u6)))) + (u2 + (2 : RatQ) * u6)
            = ((u0 + (-u1) + u2) + (u3 + (-u4))) + ((u5 + (-u5)) + ((u6 + (2 : RatQ) * u6) + (-((3 : RatQ) * u6)))) := by
          -- Normalize both sides by pulling each variable out via add_assoc / add_comm
          have step1 : (u0 + u3 + u5 + u6) + (((-u1) + (-u5)) + (-u4) + (-((3 : RatQ) * u6)))
              = (u0 + (-u1) + u3 + (-u4)) + (u5 + (-u5)) + (u6 + (-((3 : RatQ) * u6))) := by
            calc (u0 + u3 + u5 + u6) + (((-u1) + (-u5)) + (-u4) + (-((3 : RatQ) * u6)))
                = ((u0 + u3 + u5) + u6) + ((((-u1) + (-u5)) + (-u4)) + (-((3 : RatQ) * u6))) := rfl
              _ = ((u0 + u3 + u5) + (((-u1) + (-u5)) + (-u4))) + (u6 + (-((3 : RatQ) * u6))) := by
                    rw [RatQ.add_assoc (u0 + u3 + u5) u6,
                        RatQ.add_left_comm u6 (((-u1) + (-u5)) + (-u4)) (-((3 : RatQ) * u6)),
                        ← RatQ.add_assoc (u0 + u3 + u5)]
              _ = (u0 + (-u1) + u3 + (-u4)) + (u5 + (-u5)) + (u6 + (-((3 : RatQ) * u6))) := by
                    congr 1
                    calc (u0 + u3 + u5) + (((-u1) + (-u5)) + (-u4))
                        = (u0 + u3 + u5) + (((-u1) + (-u4)) + (-u5)) := by
                            rw [RatQ.add_right_comm (-u1) (-u5) (-u4)]
                      _ = ((u0 + u3) + ((-u1) + (-u4))) + (u5 + (-u5)) := by
                            rw [RatQ.add_assoc (u0 + u3) u5,
                                RatQ.add_left_comm u5 ((-u1) + (-u4)) (-u5),
                                ← RatQ.add_assoc (u0 + u3)]
                      _ = (u0 + (-u1) + u3 + (-u4)) + (u5 + (-u5)) := by
                            congr 1
                            rw [RatQ.add_assoc u0 u3 ((-u1) + (-u4)),
                                RatQ.add_left_comm u3 (-u1) (-u4),
                                ← RatQ.add_assoc u0 (-u1),
                                ← RatQ.add_assoc (u0 + (-u1)) u3 (-u4)]
          rw [step1]
          calc ((u0 + (-u1) + u3 + (-u4)) + (u5 + (-u5)) + (u6 + (-((3 : RatQ) * u6)))) + (u2 + (2 : RatQ) * u6)
              = ((u0 + (-u1) + u3 + (-u4)) + u2) + ((u5 + (-u5)) + ((u6 + (-((3 : RatQ) * u6))) + (2 : RatQ) * u6)) := by
                  rw [RatQ.add_assoc (u0 + (-u1) + u3 + (-u4)) (u5 + (-u5)) (u6 + (-((3 : RatQ) * u6))),
                      RatQ.add_assoc (u0 + (-u1) + u3 + (-u4)) ((u5 + (-u5)) + (u6 + (-((3 : RatQ) * u6)))) (u2 + (2 : RatQ) * u6),
                      RatQ.add_left_comm ((u5 + (-u5)) + (u6 + (-((3 : RatQ) * u6)))) u2 ((2 : RatQ) * u6),
                      ← RatQ.add_assoc (u0 + (-u1) + u3 + (-u4)) u2,
                      RatQ.add_assoc (u5 + (-u5)) (u6 + (-((3 : RatQ) * u6))) ((2 : RatQ) * u6)]
            _ = ((u0 + (-u1) + u2) + (u3 + (-u4))) + ((u5 + (-u5)) + ((u6 + (2 : RatQ) * u6) + (-((3 : RatQ) * u6)))) := by
                  congr 1
                  · rw [RatQ.add_assoc (u0 + (-u1)) u3 (-u4),
                        RatQ.add_right_comm (u0 + (-u1)) (u3 + (-u4)) u2]
                  · congr 1
                    rw [RatQ.add_right_comm u6 (-((3 : RatQ) * u6)) ((2 : RatQ) * u6)]
        rw [hrhs, RatQ.add_neg_cancel u5, hu6, RatQ.add_neg_cancel ((3 : RatQ) * u6),
            RatQ.add_zero, RatQ.add_zero]
      rw [heq, RatQ.sub_self]

theorem elemSymm_two_on_simplex (n : Nat) (w : Vec n) (hw : IsSimplex n w) :
    elemSymm n 2 w = ((1 : RatQ) - powerSum n 2 w) / (2 : RatQ) := by
  have h1 : powerSum n 1 w = 1 := by
    rw [← newton_identity_e1, elemSymm_one_eq_orderedSum1]
    exact hw.2
  have h2 := newton_identity_e2 n w
  rw [h1, RatQ.one_mul] at h2
  have hne : (2 : RatQ) ≠ 0 := by decide
  rw [← h2, RatQ.mul_comm (2 : RatQ) (elemSymm n 2 w), RatQ.mul_div_cancel _ hne]

theorem elemSymm_three_on_simplex (n : Nat) (w : Vec n) (hw : IsSimplex n w) :
    elemSymm n 3 w = ((1 : RatQ) - (3 : RatQ) * powerSum n 2 w + (2 : RatQ) * powerSum n 3 w) / (6 : RatQ) := by
  have h1 : powerSum n 1 w = 1 := by
    rw [← newton_identity_e1, elemSymm_one_eq_orderedSum1]
    exact hw.2
  have h3 := newton_identity_e3 n w
  rw [h1, RatQ.one_mul, RatQ.one_mul, RatQ.mul_one] at h3
  have hne : (6 : RatQ) ≠ 0 := by decide
  rw [← h3, RatQ.mul_comm (6 : RatQ) (elemSymm n 3 w), RatQ.mul_div_cancel _ hne]

-- ============================================================================
-- 5. Full Rank-<=3 Shared-Control-Point Bezier Manifold & Vertex Exactness
-- ============================================================================

def affineCombination {d : Nat} (n : Nat) (w : Vec n) (verts : Fin n → Vec d) : Vec d :=
  fun c => finSum n (fun i => w i * verts i c)

def bezierManifold3 {d : Nat} (n : Nat) (verts : Fin n → Vec d)
    (r1 r2 r3 : Nat) (g1 g2 g3 : RatQ) (P1 P2 P3 : Vec d) (w : Vec n) : Vec d :=
  vecAdd (affineCombination n w verts)
    (vecAdd (vecScale g1 (bezierSharedFaceSum n r1 w P1))
      (vecAdd (vecScale g2 (bezierSharedFaceSum n r2 w P2))
        (vecScale g3 (bezierSharedFaceSum n r3 w P3))))

def vietaManifold3 {d : Nat} (n : Nat) (verts : Fin n → Vec d)
    (r1 r2 r3 : Nat) (g1 g2 g3 : RatQ) (P1 P2 P3 : Vec d) (w : Vec n) : Vec d :=
  vecAdd (affineCombination n w verts)
    (vecAdd (vecScale (g1 * (RatQ.ofNat r1 ^ r1) * elemSymm n r1 w) P1)
      (vecAdd (vecScale (g2 * (RatQ.ofNat r2 ^ r2) * elemSymm n r2 w) P2)
        (vecScale (g3 * (RatQ.ofNat r3 ^ r3) * elemSymm n r3 w) P3)))

/-- Exact Rank-<=3 Vieta Equivalence Theorem: the 3-order shared-control-point Bezier
simplex manifold (e.g., D = {2, N-1, N}) equals identically a 3-term elementary-symmetric
Vieta combination computable in O(N). -/
theorem bezierManifold3_eq_vieta {d : Nat} (n : Nat) (verts : Fin n → Vec d)
    (r1 r2 r3 : Nat) (g1 g2 g3 : RatQ) (P1 P2 P3 : Vec d) (w : Vec n) :
    bezierManifold3 n verts r1 r2 r3 g1 g2 g3 P1 P2 P3 w
      = vietaManifold3 n verts r1 r2 r3 g1 g2 g3 P1 P2 P3 w := by
  funext c
  unfold bezierManifold3 vietaManifold3 vecAdd vecScale
  rw [vieta_collapse_general n r1 w P1 c,
      vieta_collapse_general n r2 w P2 c,
      vieta_collapse_general n r3 w P3 c,
      RatQ.mul_assoc g1, RatQ.mul_assoc g2, RatQ.mul_assoc g3,
      RatQ.mul_assoc g1, RatQ.mul_assoc g2, RatQ.mul_assoc g3]

/-- Nonlinear residual subspace bound: the nonlinear residual
`theta(w) - affineCombination(w)` lies identically inside `span {P1, P2, P3}`. -/
theorem bezierManifold3_residual_in_span3 {d : Nat} (n : Nat) (verts : Fin n → Vec d)
    (r1 r2 r3 : Nat) (g1 g2 g3 : RatQ) (P1 P2 P3 : Vec d) (w : Vec n) :
    ∃ (c1 c2 c3 : RatQ),
      vecSub (bezierManifold3 n verts r1 r2 r3 g1 g2 g3 P1 P2 P3 w) (affineCombination n w verts)
        = vecAdd (vecScale c1 P1) (vecAdd (vecScale c2 P2) (vecScale c3 P3)) := by
  refine ⟨g1 * (RatQ.ofNat r1 ^ r1) * elemSymm n r1 w,
          g2 * (RatQ.ofNat r2 ^ r2) * elemSymm n r2 w,
          g3 * (RatQ.ofNat r3 ^ r3) * elemSymm n r3 w, ?_⟩
  rw [bezierManifold3_eq_vieta]
  funext c
  unfold vecSub vietaManifold3 vecAdd
  rw [RatQ.add_comm (affineCombination n w verts c), RatQ.add_sub_cancel]

theorem elemSymm_nonneg_on_simplex (n r : Nat) (w : Vec n) (hw : ∀ i : Fin n, (0 : RatQ) ≤ w i) :
    (0 : RatQ) ≤ elemSymm n r w := by
  induction n generalizing r with
  | zero =>
      cases r with
      | zero => exact RatQ.zero_le_one
      | succ _ => exact RatQ.le_refl 0
  | succ m ih =>
      cases r with
      | zero => exact RatQ.zero_le_one
      | succ k =>
          unfold elemSymm
          exact RatQ.add_nonneg
            (ih (k + 1) (fun i => w i.castSucc) (fun i => hw i.castSucc))
            (RatQ.mul_nonneg (ih k (fun i => w i.castSucc) (fun i => hw i.castSucc)) (hw (Fin.last m)))

theorem elemSymm_const_zero (n r : Nat) (hr : 1 ≤ r) :
    elemSymm n r (vecZero n) = 0 := by
  induction n generalizing r with
  | zero =>
      cases r with
      | zero => omega
      | succ _ => rfl
  | succ m ih =>
      cases r with
      | zero => omega
      | succ k =>
          unfold elemSymm vecZero
          rw [RatQ.mul_zero, RatQ.add_zero]
          exact ih (k + 1) (by omega)

/-- Vertex vanishing theorem: for every simplex vertex `e_k` and every degree `r >= 2`,
`elemSymm n r (vecBasis n k) = 0`. -/
theorem elemSymm_basis_eq_zero_of_ge_two (n : Nat) (k : Fin n) (r : Nat) (hr : 2 ≤ r) :
    elemSymm n r (vecBasis n k) = 0 := by
  induction n generalizing r with
  | zero => exact Fin.elim0 k
  | succ m ih =>
      cases r with
      | zero => omega
      | succ r' =>
          unfold elemSymm
          by_cases hk : k.val < m
          · have hlast : vecBasis (m + 1) k (Fin.last m) = 0 := by
              unfold vecBasis
              have hne : Fin.last m ≠ k := by
                intro hc
                have hv := congrArg Fin.val hc
                change m = k.val at hv
                omega
              exact ite_eq_right hne
            have hprefix : (fun i : Fin m => vecBasis (m + 1) k i.castSucc) = vecBasis m ⟨k.val, hk⟩ := by
              funext i
              unfold vecBasis
              have hiff : i.castSucc = k ↔ i = ⟨k.val, hk⟩ := by
                constructor
                · intro h1; exact Fin.ext (by have hv := congrArg Fin.val h1; exact hv)
                · intro h1; exact Fin.ext (by have hv := congrArg Fin.val h1; exact hv)
              by_cases hi : i = ⟨k.val, hk⟩
              · rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi]
              · rw [ite_eq_right (fun h => hi (hiff.mp h)), ite_eq_right hi]
            rw [hlast, RatQ.mul_zero, RatQ.add_zero, hprefix]
            exact ih ⟨k.val, hk⟩ (r' + 1) hr
          · have hkeq : k = Fin.last m := Fin.ext (by have := k.isLt; change k.val = m; omega)
            have hprefix : (fun i : Fin m => vecBasis (m + 1) k i.castSucc) = vecZero m := by
              funext i
              unfold vecBasis vecZero
              have hne : i.castSucc ≠ k := by
                rw [hkeq]
                intro hc
                have hv := congrArg Fin.val hc
                have hi := i.isLt
                change i.val = m at hv
                omega
              exact ite_eq_right hne
            rw [hprefix, elemSymm_const_zero m (r' + 1) (by omega),
                elemSymm_const_zero m r' (by omega), RatQ.zero_mul, RatQ.add_zero]

theorem affineCombination_vertex {d : Nat} (n : Nat) (verts : Fin n → Vec d) (k : Fin n) :
    affineCombination n (vecBasis n k) verts = verts k := by
  funext c
  unfold affineCombination vecBasis
  have h : finSum n (fun i => (if i = k then (1 : RatQ) else 0) * verts i c)
      = finSum n (fun i => if i = k then verts i c else 0) := by
    apply finSum_congr n
    intro i
    by_cases hi : i = k
    · rw [ite_eq_left hi, ite_eq_left hi, RatQ.one_mul]
    · rw [ite_eq_right hi, ite_eq_right hi, RatQ.zero_mul]
  rw [h, finSum_ite_eq n k (fun i => verts i c)]

/-- Exact Boundary / Vertex Interpolation Theorem: whenever `r1, r2, r3 >= 2`,
the Bezier manifold interpolates every vertex control vector `verts k` identically. -/
theorem bezierManifold3_vertex_exact {d : Nat} (n : Nat) (verts : Fin n → Vec d)
    (r1 r2 r3 : Nat) (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hr3 : 2 ≤ r3)
    (g1 g2 g3 : RatQ) (P1 P2 P3 : Vec d) (k : Fin n) :
    bezierManifold3 n verts r1 r2 r3 g1 g2 g3 P1 P2 P3 (vecBasis n k) = verts k := by
  rw [bezierManifold3_eq_vieta]
  funext c
  unfold vietaManifold3 vecAdd vecScale
  rw [affineCombination_vertex,
      elemSymm_basis_eq_zero_of_ge_two n k r1 hr1,
      elemSymm_basis_eq_zero_of_ge_two n k r2 hr2,
      elemSymm_basis_eq_zero_of_ge_two n k r3 hr3,
      RatQ.mul_zero, RatQ.mul_zero, RatQ.mul_zero,
      RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul,
      RatQ.add_zero, RatQ.add_zero, RatQ.add_zero]

-- ============================================================================
-- 6. Strict Non-Linearity / Curved-Simplex Witness on Delta^2
-- ============================================================================

def delta2EdgeMid : Vec 3 := fun i =>
  match i.val with
  | 0 => RatQ.half
  | 1 => RatQ.half
  | _ => 0

def delta2Centroid : Vec 3 := fun _ => RatQ.mkFrac 1 3 (by omega)

theorem delta2EdgeMid_isSimplex : IsSimplex 3 delta2EdgeMid := by
  constructor
  · intro i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => change (0 : RatQ) ≤ RatQ.half; decide
    | 1 => change (0 : RatQ) ≤ RatQ.half; decide
    | 2 => change (0 : RatQ) ≤ 0; exact RatQ.le_refl 0
    | _ + 3 => omega
  · change (((0 : RatQ) + RatQ.half) + RatQ.half) + 0 = 1
    decide

theorem delta2Centroid_isSimplex : IsSimplex 3 delta2Centroid := by
  constructor
  · intro _
    change (0 : RatQ) ≤ RatQ.mkFrac 1 3 (by omega)
    decide
  · change (((0 : RatQ) + RatQ.mkFrac 1 3 (by omega)) + RatQ.mkFrac 1 3 (by omega))
        + RatQ.mkFrac 1 3 (by omega) = 1
    decide

theorem delta2EdgeMid_elemSymm :
    elemSymm 3 1 delta2EdgeMid = 1
    ∧ elemSymm 3 2 delta2EdgeMid = RatQ.mkFrac 1 4 (by omega)
    ∧ elemSymm 3 3 delta2EdgeMid = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem delta2Centroid_elemSymm :
    elemSymm 3 1 delta2Centroid = 1
    ∧ elemSymm 3 2 delta2Centroid = RatQ.mkFrac 1 3 (by omega)
    ∧ elemSymm 3 3 delta2Centroid = RatQ.mkFrac 1 27 (by omega) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Exact midpoint curvature deviation on `Delta^2`:
for `D = {2, 3}` (repeated degree-3 slot with gate `0`), evaluating at the edge midpoint
`(1/2, 1/2, 0)` gives `theta(m) - (1/2)*(theta(e_0) + theta(e_1)) = g2 * P2`. -/
theorem delta2_midpoint_curvature_exact {d : Nat} (verts : Fin 3 → Vec d)
    (g2 g3 : RatQ) (P2 P3 : Vec d) (c : Fin d) :
    bezierManifold3 3 verts 2 3 3 g2 g3 0 P2 P3 P3 delta2EdgeMid c
      - RatQ.half * (bezierManifold3 3 verts 2 3 3 g2 g3 0 P2 P3 P3 (vecBasis 3 ⟨0, by omega⟩) c
                   + bezierManifold3 3 verts 2 3 3 g2 g3 0 P2 P3 P3 (vecBasis 3 ⟨1, by omega⟩) c)
      = g2 * P2 c := by
  rw [bezierManifold3_vertex_exact 3 verts 2 3 3 (by omega) (by omega) (by omega),
      bezierManifold3_vertex_exact 3 verts 2 3 3 (by omega) (by omega) (by omega),
      bezierManifold3_eq_vieta]
  unfold vietaManifold3 vecAdd vecScale affineCombination
  rcases delta2EdgeMid_elemSymm with ⟨_, he2, he3⟩
  rw [he2, he3, RatQ.mul_zero, RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul,
      RatQ.add_zero, RatQ.add_zero]
  have h4q : (RatQ.ofNat 2 ^ (2 : Nat)) * RatQ.mkFrac 1 4 (by omega) = 1 := by decide
  rw [RatQ.mul_assoc g2, h4q, RatQ.mul_one]
  have haff : finSum 3 (fun i => delta2EdgeMid i * verts i c)
      = RatQ.half * (verts ⟨0, by omega⟩ c + verts ⟨1, by omega⟩ c) := by
    change (((0 : RatQ) + RatQ.half * verts ⟨0, by omega⟩ c) + RatQ.half * verts ⟨1, by omega⟩ c)
        + (0 : RatQ) * verts ⟨2, by omega⟩ c = _
    rw [RatQ.zero_add, RatQ.zero_mul, RatQ.add_zero, RatQ.left_distrib]
  rw [haff, RatQ.add_comm (RatQ.half * _), RatQ.add_sub_cancel]

/-- Strict non-affineness theorem: no affine map `L(w) = b + sum_i w_i * v_i` can agree with
the curved degree-2 Bezier manifold on `Delta^2` when `g2 * P2 c ≠ 0`. -/
theorem curved_simplex_not_affine {d : Nat} (verts : Fin 3 → Vec d)
    (g2 g3 : RatQ) (P2 P3 : Vec d) (c : Fin d) (hcurv : g2 * P2 c ≠ 0) :
    ¬ ∃ (b : RatQ) (v : Fin 3 → RatQ),
        (∀ w : Vec 3, IsSimplex 3 w →
          bezierManifold3 3 verts 2 3 3 g2 g3 0 P2 P3 P3 w c = b + finSum 3 (fun i => w i * v i)) := by
  rintro ⟨b, v, hL⟩
  have h0 := hL (vecBasis 3 ⟨0, by omega⟩) (vecBasis_isSimplex 3 ⟨0, by omega⟩)
  have h1 := hL (vecBasis 3 ⟨1, by omega⟩) (vecBasis_isSimplex 3 ⟨1, by omega⟩)
  have hm := hL delta2EdgeMid delta2EdgeMid_isSimplex
  have hmid := delta2_midpoint_curvature_exact verts g2 g3 P2 P3 c
  rw [h0, h1, hm] at hmid
  have heval0 : finSum 3 (fun i => vecBasis 3 ⟨0, by omega⟩ i * v i) = v ⟨0, by omega⟩ := by
    change (((0 : RatQ) + (1 : RatQ) * v ⟨0, by omega⟩) + (0 : RatQ) * v ⟨1, by omega⟩)
        + (0 : RatQ) * v ⟨2, by omega⟩ = v ⟨0, by omega⟩
    rw [RatQ.zero_add, RatQ.one_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero, RatQ.add_zero]
  have heval1 : finSum 3 (fun i => vecBasis 3 ⟨1, by omega⟩ i * v i) = v ⟨1, by omega⟩ := by
    change (((0 : RatQ) + (0 : RatQ) * v ⟨0, by omega⟩) + (1 : RatQ) * v ⟨1, by omega⟩)
        + (0 : RatQ) * v ⟨2, by omega⟩ = v ⟨1, by omega⟩
    rw [RatQ.zero_mul, RatQ.zero_add, RatQ.one_mul, RatQ.zero_add, RatQ.zero_mul, RatQ.add_zero]
  have hevalm : finSum 3 (fun i => delta2EdgeMid i * v i)
      = RatQ.half * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) := by
    change (((0 : RatQ) + RatQ.half * v ⟨0, by omega⟩) + RatQ.half * v ⟨1, by omega⟩)
        + (0 : RatQ) * v ⟨2, by omega⟩ = _
    rw [RatQ.zero_add, RatQ.zero_mul, RatQ.add_zero, RatQ.left_distrib]
  rw [heval0, heval1, hevalm] at hmid
  have hhh : RatQ.half * (b + b) = b := by
    have h2 : b + b = (2 : RatQ) * b := by
      have : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
      rw [this, RatQ.right_distrib, RatQ.one_mul]
    have h12 : RatQ.half * (2 : RatQ) = 1 := by decide
    rw [h2, ← RatQ.mul_assoc, h12, RatQ.one_mul]
  have hlin : RatQ.half * ((b + v ⟨0, by omega⟩) + (b + v ⟨1, by omega⟩))
      = b + RatQ.half * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) := by
    have hgrp : (b + v ⟨0, by omega⟩) + (b + v ⟨1, by omega⟩)
        = (b + b) + (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) := by
      rw [RatQ.add_assoc b (v ⟨0, by omega⟩) (b + v ⟨1, by omega⟩),
          RatQ.add_left_comm (v ⟨0, by omega⟩) b (v ⟨1, by omega⟩),
          ← RatQ.add_assoc b b]
    rw [hgrp, RatQ.left_distrib, hhh]
  rw [hlin, RatQ.sub_self] at hmid
  exact hcurv hmid.symm

/-- Concrete curved-simplex witness on `Delta^2` (1D scalar fiber):
verifies vertex exactness (`0` at vertices), edge-midpoint deviation `= 1`,
and interior centroid value `= 7/3` (`4 * e_2(1/3,1/3,1/3) + 27 * e_3(1/3,1/3,1/3) = 4/3 + 1 = 7/3 > 0`). -/
theorem curved_simplex_delta2_witness :
    let verts : Fin 3 → Vec 1 := fun _ _ => 0
    let P2 : Vec 1 := fun _ => 1
    let P3 : Vec 1 := fun _ => 1
    bezierManifold3 3 verts 2 3 3 1 1 0 P2 P3 P3 (vecBasis 3 ⟨0, by omega⟩) ⟨0, by omega⟩ = 0
    ∧ bezierManifold3 3 verts 2 3 3 1 1 0 P2 P3 P3 delta2EdgeMid ⟨0, by omega⟩ = 1
    ∧ bezierManifold3 3 verts 2 3 3 1 1 0 P2 P3 P3 delta2Centroid ⟨0, by omega⟩ = RatQ.mkFrac 7 3 (by omega)
    ∧ (0 : RatQ) < bezierManifold3 3 verts 2 3 3 1 1 0 P2 P3 P3 delta2Centroid ⟨0, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bezierManifold3_vertex_exact 3 _ 2 3 3 (by omega) (by omega) (by omega)]
  · rw [bezierManifold3_eq_vieta]
    decide
  · rw [bezierManifold3_eq_vieta]
    decide
  · rw [bezierManifold3_eq_vieta]
    decide

end NimbusSheaf
