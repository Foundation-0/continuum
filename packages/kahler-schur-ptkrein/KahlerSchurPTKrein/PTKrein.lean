/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

KahlerSchurPTKrein.PTKrein
Part C: PTKrein Schur-Complement Intertwining Preservation (PT-Symmetric Dark Modes vs.
EP2 Jordan Degeneracy).
Proves Krein inner product conservation, real-eigenvalue eta-orthogonality,
broken-PT null-norm, arbitrary-n EP2 Jordan null-norm, 2D universal EP2 Jordan
cross-pairing non-vanishing, PT dark-mode vs EP2 separation, arbitrary-(m,k)
preservation of eta-pseudo-Hermitian intertwining under cleared Schur elimination
(a single identity; no categorical functor structure or functor laws are claimed),
canonical 2x2 PT-metric positive-definiteness / broken indefiniteness / EP2 dark-mode
non-congruence, and defectiveness (nonzero nilpotent) of the 2x2 EP2 Hamiltonian.
Pure-Init Lean 4.36.0 ([propext, Quot.sound] only).
-/
module

public import KahlerSchurPTKrein.GaussInt
public import KahlerSchurPTKrein.KahlerSchur

@[expose] public section

namespace KahlerSchurPTKrein.PTKrein

open KahlerSchurPTKrein
open KahlerSchurPTKrein.KahlerSchur

/-! ### Part C.1: Krein Inner Product, Pseudo-Hermiticity, and Spectral Orthogonality -/

/-- Krein inner product <u, v>_eta = u* eta v. -/
def kreinInner {n : Nat} (eta : GMat n n) (u v : GVec n) : GaussInt :=
  gInner u (gMatVecMul eta v)

/-- Involutive metric: eta^2 = I_n. -/
def IsInvolutive {n : Nat} (eta : GMat n n) : Prop :=
  gMatMul eta eta = gMatId n

/-- eta-pseudo-Hermiticity (intertwining): eta * H = H* * eta. -/
def IsPseudoHermitian {n : Nat} (eta H : GMat n n) : Prop :=
  gMatMul eta H = gMatMul (gConjTrans H) eta

/-- Krein Inner Product Conservation: eta H = H* eta implies <H u, v>_eta = <u, H v>_eta. -/
theorem krein_inner_conserved {n : Nat} (eta H : GMat n n)
    (hInter : IsPseudoHermitian eta H) (u v : GVec n) :
    kreinInner eta (gMatVecMul H u) v = kreinInner eta u (gMatVecMul H v) := by
  unfold kreinInner
  rw [gInner_matVecMul_left, ← gMatVecMul_mul, ← hInter, gMatVecMul_mul]

/-- Eigenstate Krein pairing law: H u = lam u and H v = mu v imply (conj(lam) - mu) <u, v>_eta = 0. -/
theorem krein_eigen_pairing_zero {n : Nat} (eta H : GMat n n)
    (hInter : IsPseudoHermitian eta H)
    (lam mu : GaussInt) (u v : GVec n)
    (hu : gMatVecMul H u = gVecSmul lam u)
    (hv : gMatVecMul H v = gVecSmul mu v) :
    (GaussInt.conj lam - mu) * kreinInner eta u v = 0 := by
  have hcons := krein_inner_conserved eta H hInter u v
  rw [hu, hv] at hcons
  unfold kreinInner at hcons ⊢
  rw [gInner_smul_left] at hcons
  have hr : gInner u (gMatVecMul eta (gVecSmul mu v)) =
      mu * gInner u (gMatVecMul eta v) := by
    have hsm : gMatVecMul eta (gVecSmul mu v) = gVecSmul mu (gMatVecMul eta v) := by
      funext i; simp only [gMatVecMul, gVecSmul]
      rw [← finSumG_mul_left]
      apply finSumG_congr; intro j
      rw [← GaussInt.mul_assoc, GaussInt.mul_comm (eta i j) mu, GaussInt.mul_assoc]
    rw [hsm, gInner_smul_right]
  rw [hr] at hcons
  rw [GaussInt.sub_mul, hcons, GaussInt.sub_self]

/-- Real-eigenvalue distinct eigenstates are strictly eta-orthogonal. -/
theorem krein_real_distinct_orthogonal {n : Nat} (eta H : GMat n n)
    (hInter : IsPseudoHermitian eta H)
    (lam mu : GaussInt) (u v : GVec n)
    (hlamRe : lam.im = 0) (hmuRe : mu.im = 0) (hne : lam ≠ mu)
    (hu : gMatVecMul H u = gVecSmul lam u)
    (hv : gMatVecMul H v = gVecSmul mu v) :
    kreinInner eta u v = 0 := by
  have hprod := krein_eigen_pairing_zero eta H hInter lam mu u v hu hv
  have hconj : GaussInt.conj lam = lam := by
    apply GaussInt.ext
    · rfl
    · simp only [GaussInt.conj_im, hlamRe]; omega
  rw [hconj] at hprod
  cases GaussInt.mul_eq_zero hprod with
  | inl hsub =>
    exfalso; apply hne
    have hre : lam.re - mu.re = 0 := congrArg GaussInt.re hsub
    have him : lam.im - mu.im = 0 := congrArg GaussInt.im hsub
    exact GaussInt.ext (by omega) (by omega)
  | inr hz => exact hz

/-- Broken-PT / non-real eigenstates have strictly zero Krein eta-norm: <v, v>_eta = 0. -/
theorem krein_broken_pt_null_norm {n : Nat} (eta H : GMat n n)
    (hInter : IsPseudoHermitian eta H)
    (lam : GaussInt) (v : GVec n)
    (hNonReal : lam.im ≠ 0)
    (hv : gMatVecMul H v = gVecSmul lam v) :
    kreinInner eta v v = 0 := by
  have hprod := krein_eigen_pairing_zero eta H hInter lam lam v v hv hv
  cases GaussInt.mul_eq_zero hprod with
  | inl hsub =>
    exfalso; apply hNonReal
    have him : -lam.im - lam.im = 0 := congrArg GaussInt.im hsub
    omega
  | inr hz => exact hz

/-! ### Part C.2: EP2 Jordan Obstruction Theorem & PT Dark-Mode Separation -/

/-- Universal all-n EP2 Jordan Null-Norm Theorem:
    if H = lam*I + N with N^2 = 0 and eta N = N* eta, then every eigenvector v = N w in im(N)
    is strictly eta-null: <v, v>_eta = 0. -/
theorem ep2_jordan_null_norm {n : Nat} (eta N : GMat n n)
    (hN2 : gMatMul N N = gMatZero n n)
    (hInterN : IsPseudoHermitian eta N)
    (v w : GVec n) (hJordan : gMatVecMul N w = v) :
    kreinInner eta v v = 0 := by
  rw [← hJordan, krein_inner_conserved eta N hInterN w (gMatVecMul N w),
    ← gMatVecMul_mul, hN2]
  have hzeroVec : gMatVecMul (gMatZero n n) w = fun _ => 0 := by
    funext i; unfold gMatVecMul gMatZero
    exact Eq.trans (finSumG_congr _ (fun _ => 0) (fun j => GaussInt.zero_mul _)) finSumG_zero
  rw [hzeroVec]
  unfold kreinInner gInner gMatVecMul
  exact Eq.trans
    (finSumG_congr _ (fun _ => 0) fun i => by
      have h0 : finSumG (fun j : Fin n => eta i j * 0) = 0 :=
        Eq.trans (finSumG_congr _ (fun _ => 0) (fun j => GaussInt.mul_zero _)) finSumG_zero
      rw [h0, GaussInt.mul_zero])
    finSumG_zero

/-- Universal 2D EP2 Jordan Obstruction Theorem:
    for ANY 2x2 involutive Hermitian metric eta (eta^2 = I, eta* = eta) and ANY nilpotent
    operator N (N^2 = 0, eta N = N* eta) with nonzero eigenvector v = N w != 0,
    (1) v is strictly eta-null (<v, v>_eta = 0), AND
    (2) the Jordan cross-pairing is strictly non-zero (<v, w>_eta != 0). -/
theorem ep2_jordan_obstruction_2d (eta N : GMat 2 2)
    (hInv : IsInvolutive eta) (hHerm : IsHermitian eta)
    (hN2 : gMatMul N N = gMatZero 2 2)
    (hInterN : IsPseudoHermitian eta N)
    (v w : GVec 2) (hvNe : v ≠ fun _ => 0) (hJordan : gMatVecMul N w = v) :
    kreinInner eta v v = 0 ∧ kreinInner eta v w ≠ 0 := by
  have hnull : kreinInner eta v v = 0 := ep2_jordan_null_norm eta N hN2 hInterN v w hJordan
  refine ⟨hnull, ?_⟩
  intro hcross
  -- First show N v = 0
  have hNv : gMatVecMul N v = fun _ => 0 := by
    rw [← hJordan, ← gMatVecMul_mul, hN2]
    funext i; unfold gMatVecMul gMatZero
    exact Eq.trans (finSumG_congr _ (fun _ => 0) (fun j => GaussInt.zero_mul _)) finSumG_zero
  -- Let Delta = v 0 * w 1 - v 1 * w 0. Prove Delta != 0 via Cramer action of N.
  let Delta : GaussInt := v 0 * w 1 - v 1 * w 0
  have hDeltaNe : Delta ≠ 0 := by
    intro hD0
    have hrel : v 0 * w 1 = v 1 * w 0 := by
      have hre : (v 0 * w 1).re - (v 1 * w 0).re = 0 := congrArg GaussInt.re hD0
      have him : (v 0 * w 1).im - (v 1 * w 0).im = 0 := congrArg GaussInt.im hD0
      exact GaussInt.ext (by omega) (by omega)
    -- Show w 1 * v = v 1 * w and v 0 * w = w 0 * v, then apply N!
    have hsmul : ∀ (c : GaussInt) (u : GVec 2), gMatVecMul N (gVecSmul c u) = gVecSmul c (gMatVecMul N u) := by
      intro c u; funext i; simp only [gMatVecMul, gVecSmul]
      rw [← finSumG_mul_left]
      apply finSumG_congr; intro j
      rw [← GaussInt.mul_assoc, GaussInt.mul_comm (N i j) c, GaussInt.mul_assoc]
    have h1 : gVecSmul (v 1) w = gVecSmul (w 1) v := by
      funext i; match i with
      | ⟨0, _⟩ => show v 1 * w 0 = w 1 * v 0; rw [← hrel, GaussInt.mul_comm]
      | ⟨1, _⟩ => show v 1 * w 1 = w 1 * v 1; exact GaussInt.mul_comm (v 1) (w 1)
    have h2 : gVecSmul (v 0) w = gVecSmul (w 0) v := by
      funext i; match i with
      | ⟨0, _⟩ => show v 0 * w 0 = w 0 * v 0; exact GaussInt.mul_comm (v 0) (w 0)
      | ⟨1, _⟩ => show v 0 * w 1 = w 0 * v 1; rw [hrel, GaussInt.mul_comm]
    have hN1 := congrArg (gMatVecMul N) h1
    rw [hsmul, hsmul, hJordan, hNv] at hN1
    have hN2' := congrArg (gMatVecMul N) h2
    rw [hsmul, hsmul, hJordan, hNv] at hN2'
    have hv1sq : v 1 * v 1 = 0 := by
      have := congrFun hN1 1; simp only [gVecSmul, GaussInt.mul_zero] at this; exact this
    have hv0sq : v 0 * v 0 = 0 := by
      have := congrFun hN2' 0; simp only [gVecSmul, GaussInt.mul_zero] at this; exact this
    have hv0z : v 0 = 0 := by
      cases GaussInt.mul_eq_zero hv0sq with | inl h => exact h | inr h => exact h
    have hv1z : v 1 = 0 := by
      cases GaussInt.mul_eq_zero hv1sq with | inl h => exact h | inr h => exact h
    apply hvNe; funext i; match i with
    | ⟨0, _⟩ => exact hv0z
    | ⟨1, _⟩ => exact hv1z
  -- Let z = eta * v. We have <v, z> = 0 and <w, z> = conj(<v, w>_eta) = 0.
  let z : GVec 2 := gMatVecMul eta v
  have hvz : gInner v z = 0 := hnull
  have hwz : gInner w z = 0 := by
    have hsymm : gInner w z = GaussInt.conj (kreinInner eta v w) := by
      unfold kreinInner z
      rw [gInner_conj_symm, gInner_matVecMul_left, hHerm]
    rw [hsymm, hcross]; rfl
  -- Expand 2x2 inner products: conj(v0)*z0 + conj(v1)*z1 = 0 and conj(w0)*z0 + conj(w1)*z1 = 0
  have heq1 : GaussInt.conj (v 0) * z 0 + GaussInt.conj (v 1) * z 1 = 0 := by
    unfold gInner at hvz; rw [finSumG_two] at hvz; exact hvz
  have heq2 : GaussInt.conj (w 0) * z 0 + GaussInt.conj (w 1) * z 1 = 0 := by
    unfold gInner at hwz; rw [finSumG_two] at hwz; exact hwz
  -- Eliminate z1 -> conj(Delta) * z0 = 0; eliminate z0 -> conj(Delta) * z1 = 0
  have hcDeltaNe : GaussInt.conj Delta ≠ 0 := by
    intro h; exact hDeltaNe ((GaussInt.conj_eq_zero_iff Delta).mp h)
  have hz0 : z 0 = 0 := by
    have hcomb : GaussInt.conj (w 1) * (GaussInt.conj (v 0) * z 0 + GaussInt.conj (v 1) * z 1) -
        GaussInt.conj (v 1) * (GaussInt.conj (w 0) * z 0 + GaussInt.conj (w 1) * z 1) = 0 := by
      rw [heq1, heq2, GaussInt.mul_zero, GaussInt.mul_zero, GaussInt.sub_self]
    have hsimp : GaussInt.conj (w 1) * (GaussInt.conj (v 0) * z 0 + GaussInt.conj (v 1) * z 1) -
        GaussInt.conj (v 1) * (GaussInt.conj (w 0) * z 0 + GaussInt.conj (w 1) * z 1) =
        GaussInt.conj Delta * z 0 := by
      unfold Delta
      rw [GaussInt.conj_sub, GaussInt.conj_mul, GaussInt.conj_mul,
        GaussInt.mul_add, GaussInt.mul_add, GaussInt.sub_mul,
        ← GaussInt.mul_assoc, ← GaussInt.mul_assoc, ← GaussInt.mul_assoc, ← GaussInt.mul_assoc,
        GaussInt.mul_comm (GaussInt.conj (w 1)) (GaussInt.conj (v 0)),
        GaussInt.mul_comm (GaussInt.conj (w 1)) (GaussInt.conj (v 1))]
      apply GaussInt.ext <;>
        simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.sub_re, GaussInt.sub_im] <;> omega
    rw [hsimp] at hcomb
    cases GaussInt.mul_eq_zero hcomb with
    | inl h => exact absurd h hcDeltaNe
    | inr h => exact h
  have hz1 : z 1 = 0 := by
    have hcomb : GaussInt.conj (v 0) * (GaussInt.conj (w 0) * z 0 + GaussInt.conj (w 1) * z 1) -
        GaussInt.conj (w 0) * (GaussInt.conj (v 0) * z 0 + GaussInt.conj (v 1) * z 1) = 0 := by
      rw [heq1, heq2, GaussInt.mul_zero, GaussInt.mul_zero, GaussInt.sub_self]
    have hsimp : GaussInt.conj (v 0) * (GaussInt.conj (w 0) * z 0 + GaussInt.conj (w 1) * z 1) -
        GaussInt.conj (w 0) * (GaussInt.conj (v 0) * z 0 + GaussInt.conj (v 1) * z 1) =
        GaussInt.conj Delta * z 1 := by
      unfold Delta
      rw [GaussInt.conj_sub, GaussInt.conj_mul, GaussInt.conj_mul,
        GaussInt.mul_add, GaussInt.mul_add, GaussInt.sub_mul,
        ← GaussInt.mul_assoc, ← GaussInt.mul_assoc, ← GaussInt.mul_assoc, ← GaussInt.mul_assoc,
        GaussInt.mul_comm (GaussInt.conj (w 0)) (GaussInt.conj (v 0)),
        GaussInt.mul_comm (GaussInt.conj (w 0)) (GaussInt.conj (v 1))]
      apply GaussInt.ext <;>
        simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.sub_re, GaussInt.sub_im] <;> omega
    rw [hsimp] at hcomb
    cases GaussInt.mul_eq_zero hcomb with
    | inl h => exact absurd h hcDeltaNe
    | inr h => exact h
  have hzvec : z = fun _ => 0 := by
    funext i; match i with
    | ⟨0, _⟩ => exact hz0
    | ⟨1, _⟩ => exact hz1
  -- Apply eta to eta * v = 0 using eta^2 = I -> v = 0, contradiction!
  have hv0 : v = fun _ => 0 := by
    calc v = gMatVecMul (gMatId 2) v := (gMatVecMul_id v).symm
      _ = gMatVecMul (gMatMul eta eta) v := by rw [hInv]
      _ = gMatVecMul eta z := by rw [gMatVecMul_mul]
      _ = gMatVecMul eta (fun _ => 0) := by rw [hzvec]
      _ = fun _ => 0 := by
        funext i; unfold gMatVecMul
        exact Eq.trans (finSumG_congr _ (fun _ => 0) (fun j => GaussInt.mul_zero _)) finSumG_zero
  exact hvNe hv0

/-- Clean Algebraic Invariant Separating PT-Symmetric Krein Dark Modes from EP2 Collapse
    and Broken-PT Eigenstates (universal across all n). -/
theorem krein_dark_mode_separates_ep2 {n : Nat} (eta : GMat n n) (v : GVec n)
    (hNonNull : kreinInner eta v v ≠ 0) :
    (∀ N : GMat n n, gMatMul N N = gMatZero n n → IsPseudoHermitian eta N →
      ∀ w : GVec n, gMatVecMul N w ≠ v) ∧
    (∀ H : GMat n n, IsPseudoHermitian eta H → ∀ lam : GaussInt,
      gMatVecMul H v = gVecSmul lam v → lam.im = 0) := by
  constructor
  · intro N hN2 hInterN w hNw
    exact hNonNull (ep2_jordan_null_norm eta N hN2 hInterN v w hNw)
  · intro H hInterH lam hv
    by_cases him : lam.im = 0
    · exact him
    · exact absurd (krein_broken_pt_null_norm eta H hInterH lam v him hv) hNonNull

/-! ### Part C.3: Schur-Complement Intertwining Preservation (All m, k) -/

/-- General (non-Hermitian) 2x2 block operator H = [[A, B], [C, D]] over Z[i]. -/
structure Block2Op (m k : Nat) where
  A : GMat m m
  B : GMat m k
  C : GMat k m
  D : GMat k k

/-- Block-diagonal Krein metric eta = diag(etaA, etaD). -/
structure BlockDiagMetric (m k : Nat) where
  etaA : GMat m m
  etaD : GMat k k

/-- Block-level eta-pseudo-Hermiticity: diag(etaA, etaD) * H = H* * diag(etaA, etaD). -/
def BlockPTKreinIntertwines {m k : Nat} (eta : BlockDiagMetric m k) (H : Block2Op m k) : Prop :=
  gMatMul eta.etaA H.A = gMatMul (gConjTrans H.A) eta.etaA ∧
  gMatMul eta.etaA H.B = gMatMul (gConjTrans H.C) eta.etaD ∧
  gMatMul eta.etaD H.C = gMatMul (gConjTrans H.B) eta.etaA ∧
  gMatMul eta.etaD H.D = gMatMul (gConjTrans H.D) eta.etaD

/-- Cleared-denominator Schur complement S_d = d * A - B * D_adj * C of a block operator. -/
def blockOpSchurCleared {m k : Nat} (H : Block2Op m k) (d : Int) (Dadj : GMat k k) : GMat m m :=
  gMatSub (gMatSmulInt d H.A) (gMatMul H.B (gMatMul Dadj H.C))

/-- Schur-Complement Intertwining Preservation (novelty N1: a short block calculation; cf.
    Mostafazadeh 2002 pseudo-Hermiticity, Tian 2004-2010, Anderson-Trapp 1975):
    for ANY block dimensions (m, k), ANY block-diagonal metric eta = diag(etaA, etaD),
    and ANY right cleared-denominator inverse D*D_adj = d*I (d != 0),
    cleared Schur elimination preserves eta-pseudo-Hermitian intertwining:
    eta_A * S_d = (S_d)* * eta_A.
    This is one identity about a single Schur complement; it does not assert any
    composition or identity law, so no categorical functor is claimed. -/
theorem ptkrein_schur_preserves_intertwining {m k : Nat}
    (eta : BlockDiagMetric m k) (H : Block2Op m k)
    (d : Int) (hd : d ≠ 0) (Dadj : GMat k k)
    (hInter : BlockPTKreinIntertwines eta H)
    (hInvR : gMatMul H.D Dadj = gMatSmulInt d (gMatId k)) :
    IsPseudoHermitian eta.etaA (blockOpSchurCleared H d Dadj) := by
  rcases hInter with ⟨hAA, hAB, hDC, hDD⟩
  -- First prove etaD * Dadj = Dadj* * etaD by multiplying hDD on left by Dadj* and right by Dadj
  have hDadjInter : gMatMul eta.etaD Dadj = gMatMul (gConjTrans Dadj) eta.etaD := by
    have hL : gMatMul (gConjTrans Dadj) (gMatMul eta.etaD (gMatMul H.D Dadj)) =
        gMatSmulInt d (gMatMul (gConjTrans Dadj) eta.etaD) := by
      rw [hInvR, gMatMul_smulInt_right, gMatMul_id_right, gMatMul_smulInt_right]
    have hR : gMatMul (gConjTrans Dadj) (gMatMul (gConjTrans H.D) (gMatMul eta.etaD Dadj)) =
        gMatSmulInt d (gMatMul eta.etaD Dadj) := by
      rw [← gMatMul_assoc (gConjTrans Dadj) (gConjTrans H.D), ← gConjTrans_mul, hInvR,
        gConjTrans_smulInt, gConjTrans_id, gMatMul_smulInt_left, gMatMul_id_left]
    have heq : gMatSmulInt d (gMatMul eta.etaD Dadj) =
        gMatSmulInt d (gMatMul (gConjTrans Dadj) eta.etaD) := by
      rw [← hR, ← hL, ← gMatMul_assoc eta.etaD H.D Dadj, hDD, gMatMul_assoc]
    funext i j
    exact GaussInt.smulInt_cancel_left hd (congrFun (congrFun heq i) j)
  -- Now prove etaA * (d * A - B * Dadj * C) = (d * A - B * Dadj * C)* * etaA
  unfold IsPseudoHermitian blockOpSchurCleared
  rw [gMatMul_sub_left, gMatMul_smulInt_right, hAA,
    gConjTrans_sub, gConjTrans_smulInt, gMatMul_sub_right, gMatMul_smulInt_left]
  congr 1
  -- Show etaA * (B * (Dadj * C)) = (B * (Dadj * C))* * etaA
  calc gMatMul eta.etaA (gMatMul H.B (gMatMul Dadj H.C))
      = gMatMul (gMatMul eta.etaA H.B) (gMatMul Dadj H.C) := (gMatMul_assoc _ _ _).symm
    _ = gMatMul (gMatMul (gConjTrans H.C) eta.etaD) (gMatMul Dadj H.C) := by rw [hAB]
    _ = gMatMul (gConjTrans H.C) (gMatMul (gMatMul eta.etaD Dadj) H.C) := by
          rw [gMatMul_assoc, ← gMatMul_assoc eta.etaD Dadj H.C]
    _ = gMatMul (gConjTrans H.C) (gMatMul (gMatMul (gConjTrans Dadj) eta.etaD) H.C) := by
          rw [hDadjInter]
    _ = gMatMul (gConjTrans H.C) (gMatMul (gConjTrans Dadj) (gMatMul eta.etaD H.C)) := by
          rw [gMatMul_assoc (gConjTrans Dadj) eta.etaD H.C]
    _ = gMatMul (gConjTrans H.C) (gMatMul (gConjTrans Dadj) (gMatMul (gConjTrans H.B) eta.etaA)) := by
          rw [hDC]
    _ = gMatMul (gConjTrans (gMatMul H.B (gMatMul Dadj H.C))) eta.etaA := by
          rw [gConjTrans_mul, gConjTrans_mul, gMatMul_assoc, gMatMul_assoc]

/-! ### Part C.4: Canonical 2x2 PT-Symmetric System, Regimes & EP2 Metric Non-Congruence -/

/-- Canonical 2x2 PT-symmetric Hamiltonian H(gamma, kappa) = [[i*gamma, kappa], [kappa, -i*gamma]]. -/
def ptHam2 (gamma kappa : Int) : GMat 2 2
  | 0, 0 => ⟨0, gamma⟩
  | 0, 1 => ⟨kappa, 0⟩
  | 1, 0 => ⟨kappa, 0⟩
  | 1, 1 => ⟨0, -gamma⟩

/-- Parity involution metric P = sigma_x = [[0, 1], [1, 0]]. -/
def parityEta2 : GMat 2 2
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 1 | 1, 1 => 0

/-- Canonical intertwining Dyson/PT metric G_PT(gamma, kappa) = [[kappa, -i*gamma], [i*gamma, kappa]]. -/
def ptMetric2 (gamma kappa : Int) : GMat 2 2
  | 0, 0 => ⟨kappa, 0⟩
  | 0, 1 => ⟨0, -gamma⟩
  | 1, 0 => ⟨0, gamma⟩
  | 1, 1 => ⟨kappa, 0⟩

def ptMetricAtEP2 (kappa : Int) : GMat 2 2 := ptMetric2 kappa kappa

theorem parityEta2_involutive_hermitian :
    IsInvolutive parityEta2 ∧ IsHermitian parityEta2 := by
  constructor
  · funext i j; match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · funext i j; match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl

theorem ptHam2_intertwines_both (gamma kappa : Int) :
    IsPseudoHermitian parityEta2 (ptHam2 gamma kappa) ∧
    IsPseudoHermitian (ptMetric2 gamma kappa) (ptHam2 gamma kappa) ∧
    IsHermitian (ptMetric2 gamma kappa) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j; match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      unfold gMatMul gConjTrans
      rw [finSumG_two, finSumG_two]
      apply GaussInt.ext <;>
        simp only [parityEta2, ptHam2, GaussInt.add_re, GaussInt.add_im, GaussInt.mul_re,
          GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im, GaussInt.zero_re, GaussInt.zero_im,
          GaussInt.one_re, GaussInt.one_im] <;> omega
  · funext i j; match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      unfold gMatMul gConjTrans
      rw [finSumG_two, finSumG_two]
      apply GaussInt.ext <;>
        simp only [ptMetric2, ptHam2, GaussInt.add_re, GaussInt.add_im, GaussInt.mul_re,
          GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im, Int.mul_comm, Int.mul_neg,
          Int.neg_mul] <;> omega
  · funext i j; match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      unfold gConjTrans
      apply GaussInt.ext <;> simp only [ptMetric2, GaussInt.conj_re, GaussInt.conj_im] <;> omega

/-- Unbroken PT Regime (kappa > 0 and gamma^2 < kappa^2): G_PT is strictly positive definite! -/
theorem pt2_unbroken_metric_posdef (gamma kappa : Int)
    (hk : 0 < kappa) (hUnbroken : gamma * gamma < kappa * kappa) :
    ∀ v : GVec 2, v ≠ (fun _ => 0) → 0 < gQuadFormRe (ptMetric2 gamma kappa) v := by
  intro v hvNe
  have hHerm := (ptHam2_intertwines_both gamma kappa).2.2
  rw [gQuadForm_2x2_expand (ptMetric2 gamma kappa) hHerm v]
  -- Exact identity: kappa * Q(v) = |kappa*v0 - i*gamma*v1|^2 + (kappa^2 - gamma^2)*|v1|^2
  let u : GaussInt := GaussInt.smulInt kappa (v 0) + ⟨0, -gamma⟩ * v 1
  have hident : kappa * ((ptMetric2 gamma kappa 0 0).re * GaussInt.normSq (v 0) +
      (ptMetric2 gamma kappa 1 1).re * GaussInt.normSq (v 1) +
      2 * (GaussInt.conj (v 0) * ptMetric2 gamma kappa 0 1 * v 1).re) =
      GaussInt.normSq u + (kappa * kappa - gamma * gamma) * GaussInt.normSq (v 1) := by
    have h2 : 2 * (GaussInt.conj (v 0) * ptMetric2 gamma kappa 0 1 * v 1).re =
        (GaussInt.conj (v 0) * ptMetric2 gamma kappa 0 1 * v 1).re +
        (GaussInt.conj (v 0) * ptMetric2 gamma kappa 0 1 * v 1).re := by omega
    rw [h2]
    unfold u ptMetric2 GaussInt.normSq
    simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.smulInt_re, GaussInt.smulInt_im,
      GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im,
      Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_add, Int.neg_neg, Int.zero_mul, Int.add_zero, Int.zero_add,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have hrhs_pos : 0 < GaussInt.normSq u + (kappa * kappa - gamma * gamma) * GaussInt.normSq (v 1) := by
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0; apply hvNe; funext i; match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact hv1
      have hu_eq : u = GaussInt.smulInt kappa (v 0) := by
        unfold u; rw [hv1, GaussInt.mul_zero, GaussInt.add_zero]
      have hu_ne : u ≠ 0 := by
        intro h0; rw [hu_eq] at h0
        have hz : GaussInt.smulInt kappa 0 = 0 := by
          apply GaussInt.ext <;>
            simp only [GaussInt.smulInt_re, GaussInt.smulInt_im, GaussInt.zero_re,
              GaussInt.zero_im, Int.mul_zero]
        have hEq : GaussInt.smulInt kappa (v 0) = GaussInt.smulInt kappa 0 := h0.trans hz.symm
        exact hv0 (GaussInt.smulInt_cancel_left (Int.ne_of_gt hk) hEq)
      have hpos1 : 0 < GaussInt.normSq u := GaussInt.normSq_pos_of_ne_zero hu_ne
      have hz0 : GaussInt.normSq (0 : GaussInt) = 0 := rfl
      rw [hv1, hz0]
      omega
    · have hpos2 : 0 < (kappa * kappa - gamma * gamma) * GaussInt.normSq (v 1) :=
        Int.mul_pos (by omega) (GaussInt.normSq_pos_of_ne_zero hv1)
      have hnn1 : 0 ≤ GaussInt.normSq u := GaussInt.normSq_nonneg u
      omega
  rw [← hident] at hrhs_pos
  exact int_pos_of_pos_mul_pos hk hrhs_pos

/-- Broken PT Regime (kappa > 0 and kappa^2 < gamma^2): G_PT is strictly indefinite
    (positive norm on e0, negative norm on (i*gamma, kappa)). -/
theorem pt2_broken_metric_indefinite (gamma kappa : Int)
    (hk : 0 < kappa) (hBroken : kappa * kappa < gamma * gamma) :
    (∃ vPos : GVec 2, 0 < gQuadFormRe (ptMetric2 gamma kappa) vPos) ∧
    (∃ vNeg : GVec 2, gQuadFormRe (ptMetric2 gamma kappa) vNeg < 0) := by
  have hHerm := (ptHam2_intertwines_both gamma kappa).2.2
  constructor
  · let e0 : GVec 2 := fun i => if i = 0 then 1 else 0
    refine ⟨e0, ?_⟩
    rw [gQuadForm_2x2_expand (ptMetric2 gamma kappa) hHerm e0]
    have he0 : e0 0 = 1 := rfl
    have he1 : e0 1 = 0 := rfl
    rw [he0, he1]
    unfold ptMetric2 GaussInt.normSq
    simp only [GaussInt.one_re, GaussInt.one_im, GaussInt.zero_re, GaussInt.zero_im,
      GaussInt.mul_zero]
    omega
  · let vNeg : GVec 2 := fun i => if i = 0 then ⟨0, gamma⟩ else ⟨kappa, 0⟩
    refine ⟨vNeg, ?_⟩
    rw [gQuadForm_2x2_expand (ptMetric2 gamma kappa) hHerm vNeg]
    have hv0 : vNeg 0 = ⟨0, gamma⟩ := rfl
    have hv1 : vNeg 1 = ⟨kappa, 0⟩ := rfl
    rw [hv0, hv1]
    have hval : (ptMetric2 gamma kappa 0 0).re * GaussInt.normSq ⟨0, gamma⟩ +
        (ptMetric2 gamma kappa 1 1).re * GaussInt.normSq ⟨kappa, 0⟩ +
        2 * (GaussInt.conj ⟨0, gamma⟩ * ptMetric2 gamma kappa 0 1 * ⟨kappa, 0⟩).re =
        kappa * (kappa * kappa - gamma * gamma) := by
      unfold ptMetric2 GaussInt.normSq
      simp only [GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im,
        Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.neg_neg, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
        Int.mul_comm, Int.mul_left_comm]
      omega
    rw [hval]
    have hneg : 0 < kappa * (gamma * gamma - kappa * kappa) := Int.mul_pos hk (by omega)
    rw [Int.mul_sub] at hneg ⊢
    omega

/-- EP2 Metric Dark-Mode Non-Congruence:
    at the Exceptional Point EP2 (gamma = kappa), G_PT(kappa, kappa) develops a nonzero
    kernel dark mode v = (i, 1) which is simultaneously the nilpotent EP2 eigenvector of H(kappa, kappa)
    with strictly zero parity-Krein norm and strictly nonzero Jordan cross-pairing! -/
theorem ep2_metric_dark_mode_noncongruence (kappa : Int) :
    ∃ v : GVec 2, v ≠ (fun _ => 0) ∧
      gMatVecMul (ptMetricAtEP2 kappa) v = (fun _ => 0) ∧
      gMatVecMul (ptHam2 kappa kappa) v = (fun _ => 0) ∧
      kreinInner parityEta2 v v = 0 ∧
      kreinInner parityEta2 v (fun i => if i = 0 then 1 else 0) = 1 := by
  let v : GVec 2 := fun i => if i = 0 then GaussInt.imagI else 1
  have hv0 : v 0 = GaussInt.imagI := rfl
  have hv1 : v 1 = 1 := rfl
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro hvz
    have h1 : v 1 = 0 := congrFun hvz 1
    rw [hv1] at h1
    have hre := congrArg GaussInt.re h1
    simp only [GaussInt.one_re, GaussInt.zero_re] at hre
    omega
  · funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      unfold gMatVecMul ptMetricAtEP2
      rw [finSumG_two]
      show ptMetric2 kappa kappa _ 0 * v 0 + ptMetric2 kappa kappa _ 1 * v 1 = 0
      rw [hv0, hv1]
      apply GaussInt.ext <;>
        simp only [ptMetric2, GaussInt.imagI,
          GaussInt.add_re, GaussInt.add_im, GaussInt.mul_re, GaussInt.mul_im,
          GaussInt.one_re, GaussInt.one_im, GaussInt.zero_re, GaussInt.zero_im] <;> omega
  · funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      unfold gMatVecMul
      rw [finSumG_two]
      show ptHam2 kappa kappa _ 0 * v 0 + ptHam2 kappa kappa _ 1 * v 1 = 0
      rw [hv0, hv1]
      apply GaussInt.ext <;>
        simp only [ptHam2, GaussInt.imagI,
          GaussInt.add_re, GaussInt.add_im, GaussInt.mul_re, GaussInt.mul_im,
          GaussInt.one_re, GaussInt.one_im, GaussInt.zero_re, GaussInt.zero_im] <;> omega
  · decide
  · decide

/-- EP2 Defectiveness: at the exceptional point gamma = kappa != 0 the 2x2 PT Hamiltonian
    H = H(kappa, kappa) has the single eigenvalue 0 with (H - 0*I)^2 = 0 but H - 0*I != 0,
    so H is a nonzero nilpotent (a single 2x2 Jordan block) and is NOT diagonalizable. -/
theorem ep2_hamiltonian_defective (kappa : Int) (hk : kappa ≠ 0) :
    gMatMul (ptHam2 kappa kappa) (ptHam2 kappa kappa) = gMatZero 2 2 ∧
    ptHam2 kappa kappa ≠ gMatZero 2 2 := by
  refine ⟨?_, ?_⟩
  · funext i j; match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      unfold gMatMul gMatZero
      rw [finSumG_two]
      apply GaussInt.ext <;>
        simp only [ptHam2, GaussInt.add_re, GaussInt.add_im, GaussInt.mul_re, GaussInt.mul_im,
          GaussInt.zero_re, GaussInt.zero_im, Int.mul_zero, Int.mul_neg,
          Int.mul_comm] <;> omega
  · intro h
    have h01 := congrArg GaussInt.re (congrFun (congrFun h 0) 1)
    exact hk h01

end KahlerSchurPTKrein.PTKrein

end
