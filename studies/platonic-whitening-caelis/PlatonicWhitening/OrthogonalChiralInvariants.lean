import PlatonicWhitening.GrassmannianCollapse

namespace PlatonicWhitening
variable {m n : Nat}

theorem gram_orthogonal_invariant (X : Mat m n) (Q : Mat n n) (h : isOrthogonal Q) :
    gram (X * Q) = gram X := by
  rw [gram_action, h, mulId]
  rfl

theorem orthogonal_zero_distortion (X : Mat m n) (Q : Mat n n) (h : isOrthogonal Q) :
    frobSq (sub (gram (X * Q)) (gram X)) = 0 := by
  rw [gram_orthogonal_invariant X Q h, frob_zero]

theorem gram_scaled (X : Mat m n) (Q : Mat n n) (s : Int)
    (h : gram Q = smul (s*s) (id n)) :
    gram (X * Q) = smul (s*s) (gram X) := by
  rw [gram_action, h, mulScale, mulId, scaleMul]
  rfl

theorem gl_nuisance_boundary (X Y : Mat m 2) (A : Mat 2 2)
    (hx : den X ≠ 0) (ha : D2.det A ≠ 0) (e : Y = X * A) :
    den Y ≠ 0 ∧ SameProjector X Y ∧
    (∀ Z, den Z ≠ 0 → (SameProjector X Z ↔ Related X Z)) ∧
    (¬ isOrthogonal A → 0 < frobSq (sub (gram Y) (gram X))) := by
  subst Y
  exact ⟨(whitening_blind X A hx ha).1, (projector_gl2_invariant X A).2.2,
    fun Z hz => projector_maximal X Z hx hz, gram_distortion X hx A⟩

theorem nuisance_outside_orbit (X Y : Mat m 2) (hx : den X ≠ 0) (hy : den Y ≠ 0)
    (h : ¬ Related X Y) : 0 < whiteningDistanceSq X Y :=
  frob_pos (fun e => h ((projector_maximal X Y hx hy).mp e))

theorem deficient_example :
    let X := diagonal 1 0
    let A := diagonal 1 2
    den X = 0 ∧ D2.det A ≠ 0 ∧ ¬ isOrthogonal A ∧ X * A = X := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · exact fun h => Nat.noConfusion (show 2 = 0 from congrArg Int.toNat h)
  · intro h
    have e : (4 : Int) = 1 := congrArg (fun M => entry M 1 1) h
    exact Nat.noConfusion (Nat.succ.inj (show 4 = 1 from congrArg Int.toNat e))

theorem trId (n : Nat) : transpose (id n) = id n := by
  apply ext
  intro i j
  rw [atTr]
  unfold id
  rw [atMatrix, atMatrix, deltaSymm]

/-- A normal denominator B and a scaled right inverse J give a scaled isometry. -/
theorem normal_cayley (B J : Mat n n) (s : Int)
    (h : B * transpose B = transpose B * B)
    (hj : B * J = smul s (id n)) :
    rightGram (transpose B * J) = smul (s*s) (id n) := by
  unfold rightGram
  rw [transpose_mul, trTr, assoc, ← assoc B, h, assoc (transpose B), hj,
    mulScale, mulId, mulScale, ← transpose_mul, hj, trScale, trId, scaleScale]

theorem normal_gram (B J : Mat n n) (s : Int)
    (h : B * transpose B = transpose B * B)
    (hj : B * J = smul s (id n)) (hj' : J * B = smul s (id n)) (hs : s ≠ 0) :
    gram (transpose B * J) = smul (s*s) (id n) := by
  have comm : B * (transpose B * J) = smul s (transpose B) := by
    rw [← assoc, h, assoc, hj, mulScale, mulId]
  have pull (X : Mat n n) : B * gram X * transpose B = gram (B * X) := by
    unfold gram
    rw [transpose_mul, ← assoc, ← assoc]
  have eq : B * gram (transpose B * J) * transpose B =
      B * smul (s*s) (id n) * transpose B := by
    rw [pull, comm, gram_scale, gram, trTr, ← h, mulScale, mulId, scaleMul]
  have cancelB {X Y : Mat n n} (a : B * X = B * Y) : X = Y := by
    have b := congrArg (fun G => J * G) a
    rw [← assoc, ← assoc, hj', scaleMul, scaleMul, idMul, idMul] at b
    exact scaleInj hs b
  apply cancelB
  apply Eq.trans (trTr _).symm
  apply Eq.trans _ (trTr _)
  apply congrArg transpose
  apply cancelB
  have t := congrArg transpose eq
  rw [transpose_mul, transpose_mul (B * _) (transpose B), trTr] at t
  exact t

theorem sumNZ {x y : Int} (hx : NN x) (hy : NN y) (h : x ≠ 0) : x+y ≠ 0 :=
  fun e => h (zeroParts hx hy e).1

theorem sqNZ {x : Int} (e : x*x = 0) : x = 0 := by
  match decEq x 0 with
  | isTrue h => exact h
  | isFalse h => exact (nzMul h h e).elim

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def skew (K : Mat n n) := transpose K = smul (-1) K

theorem subMul (A B : Mat m n) (C : Mat n k) :
    sub A B * C = sub (A * C) (B * C) := by
  apply ext
  intro i j
  unfold sub
  rw [atMatrix, atMul, atMul, atMul, Int.sub_eq_add_neg, ← om (total fun t => entry B i t * entry C t j), ← nm,
    ← totalMul, ← totalAdd]
  apply totalCongr
  intro l
  rw [atMatrix]
  apply start
  conv =>
    lhs
    try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
      Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
    simp only [↓pushNeg, pushPos]
    try simp only [Int.add_zero, az, aa, ac, alc]
  first | exact (finish _ _).trans (cancel _) | rfl

theorem trSub (A B : Mat m n) : transpose (sub A B) = sub (transpose A) (transpose B) := by
  apply ext
  intro i j
  unfold sub
  rw [atTr, atMatrix, atMatrix, atTr, atTr]

theorem mulSub (C : Mat k m) (A B : Mat m n) :
    C * sub A B = sub (C * A) (C * B) := by
  rw [← trTr (C * _), transpose_mul, trSub, subMul, trSub, transpose_mul,
    transpose_mul, trTr, trTr, trTr]

/-- B = tI + K for a skew numerator K. -/
def plusSkew (t : Int) (K : Mat n n) := transpose (sub (smul t (id n)) K)

theorem cayley_normal (t : Int) (K : Mat n n) (hk : skew K) :
    plusSkew t K * transpose (plusSkew t K) = transpose (plusSkew t K) * plusSkew t K := by
  unfold plusSkew
  rw [trTr, trSub, trScale, trId, hk, subMul, subMul, mulSub, mulSub, mulSub, mulSub,
    mulScale, scaleMul, mulId, scaleMul, idMul, scaleMul, mulScale, mulId, scaleMul,
    mulScale, scaleMul, idMul, mulScale]
  apply ext
  intro i j
  simp only [atDiff, atScale]
  apply start
  conv =>
    lhs
    try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
      Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
    simp only [↓pushNeg, pushPos]
    try simp only [Int.add_zero, az, aa, ac, alc]
  first | exact (finish _ _).trans (cancel _) | rfl

theorem cayley_orthogonal (t : Int) (K J : Mat n n) (hk : skew K) (s : Int)
    (hs : s ≠ 0) (hr : plusSkew t K * J = smul s (id n))
    (hl : J * plusSkew t K = smul s (id n)) :
    let Q := sub (smul t (id n)) K * J
    gram Q = smul (s*s) (id n) ∧ rightGram Q = smul (s*s) (id n) := by
  have a := normal_gram _ _ _ (cayley_normal t K hk) hr hl hs
  have b := normal_cayley _ _ _ (cayley_normal t K hk) hr
  unfold plusSkew at a b
  rw [trTr] at a b
  exact ⟨a,b⟩

def normSq (v : Fin n → Int) := total fun i => v i * v i
def outer (v : Fin n → Int) := matrix fun i j => v i * v j
def householder (v : Fin n → Int) := sub (smul (normSq v) (id n)) (smul 2 (outer v))

theorem norm_nonzero (v : Fin n → Int) (hv : ∃ i, v i ≠ 0) : normSq v ≠ 0 := by
  obtain ⟨i,h⟩ := hv
  exact fun e => h (sqNZ (totalVanish (f := fun j => v j * v j) (fun _ => nnSq _) e i))

theorem outer_square (v : Fin n → Int) : outer v * outer v = smul (normSq v) (outer v) := by
  apply ext
  intro i j
  unfold outer normSq
  rw [atMul, atScale, atMatrix, ← mulTotal]
  apply totalCongr
  intro l
  rw [atMatrix, atMatrix]
  apply start
  conv =>
    lhs
    try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
      Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
    simp only [↓pushNeg, pushPos]
    try simp only [Int.add_zero, az, aa, ac, alc]
  first | exact (finish _ _).trans (cancel _) | rfl

theorem householder_orthogonal (v : Fin n → Int) :
    gram (householder v) = smul (normSq v * normSq v) (id n) := by
  have ht : transpose (outer v) = outer v := by
    apply ext
    intro i j
    unfold outer
    rw [atTr, atMatrix, atMatrix, mc]
  unfold gram householder
  rw [trSub, trScale, trScale, trId, ht, subMul, scaleMul, idMul, scaleMul, mulSub,
    mulScale, mulId, mulScale, outer_square]
  apply ext
  intro i j
  simp only [atDiff, atScale]
  apply start
  conv =>
    lhs
    try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
      Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
    simp only [↓pushNeg, pushPos]
    try simp only [Int.add_zero, az, aa, ac, alc]
  first | exact (finish _ _).trans (cancel _) | rfl

/-- The rank-one determinant identity is written without division, including at s = 0. -/
structure Determinant (n : Nat) where
  det : Mat n n → Int
  product : ∀ A B, det (A * B) = det A * det B
  transposed : ∀ A, det (transpose A) = det A
  unitScale : ∀ s, s ≠ 0 → det (smul s (id n)) ≠ 0
  update : ∀ (s a : Int) (v : Fin n → Int),
    s * det (sub (smul s (id n)) (smul a (outer v))) =
    (s - a * normSq v) * det (smul s (id n))

variable (D : Determinant n)

def proper (Q : Mat n n) (s : Int) :=
  s ≠ 0 ∧ gram Q = smul (s*s) (id n) ∧ D.det Q = D.det (smul s (id n))

def improper (Q : Mat n n) (s : Int) :=
  s ≠ 0 ∧ gram Q = smul (s*s) (id n) ∧ D.det Q = -D.det (smul s (id n))

theorem cayley_special_orthogonal (t : Int) (K J : Mat n n) (hk : skew K) (s : Int)
    (hs : s ≠ 0) (hr : plusSkew t K * J = smul s (id n))
    (hl : J * plusSkew t K = smul s (id n)) :
    proper D (sub (smul t (id n)) K * J) s := by
  refine ⟨hs,(cayley_orthogonal t K J hk s hs hr hl).1,?_⟩
  unfold plusSkew at hr
  rw [← hr, D.product, D.product, D.transposed]

theorem householder_reflection (v : Fin n → Int) (hv : ∃ i, v i ≠ 0) :
    improper D (householder v) (normSq v) := by
  have hs := norm_nonzero v hv
  refine ⟨hs,householder_orthogonal v, cancelMul hs ?_⟩
  unfold householder
  rw [D.update, show normSq v - 2 * normSq v = -normSq v by
    rw [two, am, om, Int.sub_eq_add_neg, negAdd, ← aa, cancel, az], nm, mn]

theorem orientation_preserved (X Q : Mat n n) (s : Int) (h : proper D Q s) :
    gram (X * Q) = smul (s*s) (gram X) ∧ D.det (X * Q) = D.det (smul s X) := by
  refine ⟨gram_scaled X Q s h.2.1, ?_⟩
  rw [D.product,h.2.2, ← D.product, mulScale, mulId]

theorem orientation_reversed (X H : Mat n n) (s : Int) (h : improper D H s) :
    gram (X * H) = smul (s*s) (gram X) ∧ D.det (X * H) = -D.det (smul s X) := by
  refine ⟨gram_scaled X H s h.2.1, ?_⟩
  rw [D.product,h.2.2, mn, ← D.product, mulScale, mulId]

theorem chiral_sign_flip (X H : Mat n n) (h : isOrthogonal H) (hd : D.det H = -1) :
    gram (X * H) = gram X ∧ D.det (X * H) = -D.det X := by
  refine ⟨gram_orthogonal_invariant X H h, ?_⟩
  rw [D.product,hd,mn,mo]

theorem so_orientation (X Q : Mat n n) (h : isOrthogonal Q) (hd : D.det Q = 1) :
    gram (X * Q) = gram X ∧ D.det (X * Q) = D.det X := by
  refine ⟨gram_orthogonal_invariant X Q h, ?_⟩
  rw [D.product,hd,mo]

theorem reflection_not_proper (H : Mat n n) (s : Int) (h : improper D H s) :
    ¬ proper D H s := by
  intro hp
  have e := hp.2.2.symm.trans h.2.2
  have z := cancel (D.det (smul s (id n)))
  rw [← e] at z
  apply nzMul (show (2:Int) ≠ 0 from fun a => by cases a) (D.unitScale s h.1)
  rw [two, am, om, z]

namespace D2

theorem scalar_det (s : Int) : det (smul s (id 2)) = s*s := by
  apply proveEq
  simp only [det, id2, atScale]
  dsimp only [entry, get, mat2, Fin.val_ofNat, Nat.reduceMod]
  unfold Same
  try rfl
  all_goals
    apply start
    conv =>
      lhs
      try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
        Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
      simp only [↓pushNeg, pushPos]
      try simp only [Int.add_zero, az, aa, ac, alc]
    first | exact (finish _ _).trans (cancel _) | rfl

def determinant : Determinant 2 where
  det := det
  product := det_mul
  transposed := det_transpose
  unitScale s hs := by
    rw [scalar_det]
    exact nzMul hs hs
  update s a v := by
    unfold outer normSq
    rw [sum2, scalar_det]
    apply proveEq
    simp only [det, id2, atScale, atDiff, atMatrix]
    dsimp only [entry, get, mat2, Fin.val_ofNat, Nat.reduceMod]
    unfold Same
    try rfl
    all_goals
      apply start
      conv =>
        lhs
        try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
          Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
        simp only [↓pushNeg, pushPos]
        try simp only [Int.add_zero, az, aa, ac, alc]
      first | exact (finish _ _).trans (cancel _) | rfl

def skewMatrix (a : Int) := mat2 0 a (-a) 0

theorem skew_matrix (a : Int) : skew (skewMatrix a) := by
  unfold skew skewMatrix
  apply ext
  apply split2 <;> apply split2
  all_goals
    apply proveEq
    simp only [atScale, atTr]
    dsimp only [entry, get, mat2, Fin.val_ofNat, Nat.reduceMod]
    unfold Same
    try rfl
    all_goals
      apply start
      conv =>
        lhs
        try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
          Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
        simp only [↓pushNeg, pushPos]
        try simp only [Int.add_zero, az, aa, ac, alc]
      first | exact (finish _ _).trans (cancel _) | rfl

theorem denominator (t a : Int) :
    det (plusSkew t (skewMatrix a)) = t*t + a*a := by
  unfold plusSkew skewMatrix
  rw [det_transpose]
  apply proveEq
  simp only [det, id2, atScale, atDiff]
  dsimp only [entry, get, mat2, Fin.val_ofNat, Nat.reduceMod]
  unfold Same
  try rfl
  all_goals
    apply start
    conv =>
      lhs
      try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
        Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
      simp only [↓pushNeg, pushPos]
      try simp only [Int.add_zero, az, aa, ac, alc]
    first | exact (finish _ _).trans (cancel _) | rfl

def cayley (t a : Int) :=
  sub (smul t (id 2)) (skewMatrix a) * adj (plusSkew t (skewMatrix a))

theorem cayley_so (t a : Int) (ht : t ≠ 0) :
    proper determinant (cayley t a) (det (plusSkew t (skewMatrix a))) := by
  apply cayley_special_orthogonal _ _ _ _ (skew_matrix a) _ _ (mul_adj_eq_det_smul_id _) (adj_mul _)
  rw [denominator]
  exact sumNZ (nnSq _) (nnSq _) (nzMul ht ht)

theorem cayley_action (X : Mat 2 2) (t a : Int) (ht : t ≠ 0) :
    let s := det (plusSkew t (skewMatrix a))
    gram (X * cayley t a) = smul (s*s) (gram X) ∧
    det (X * cayley t a) = det (smul s X) :=
  orientation_preserved determinant X _ _ (cayley_so t a ht)

theorem householder_action (X : Mat 2 2) (v : Fin 2 → Int) (hv : ∃ i, v i ≠ 0) :
    gram (X * householder v) = smul (normSq v * normSq v) (gram X) ∧
    det (X * householder v) = -det (smul (normSq v) X) :=
  orientation_reversed determinant X _ _ (householder_reflection determinant v hv)

theorem proper_action (X Q : Mat 2 2) (h : isProperOrthogonal Q) :
    gram (X * Q) = gram X ∧ det (X * Q) = det X :=
  so_orientation determinant X Q h.1 h.2

theorem reflection_action (X H : Mat 2 2) (h : isOrthogonal H) (hd : det H = -1) :
    gram (X * H) = gram X ∧ det (X * H) = -det X :=
  chiral_sign_flip determinant X H h hd

end D2

namespace D3

theorem scalar_det (s : Int) : det (smul s (id 3)) = s*s*s := by
  apply proveEq
  simp only [det, minor, id3, atScale]
  dsimp only [entry, get, mat3, Fin.val_ofNat, Nat.reduceMod]
  unfold Same
  try rfl
  all_goals
    apply start
    conv =>
      lhs
      try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
        Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
      simp only [↓pushNeg, pushPos]
      try simp only [Int.add_zero, az, aa, ac, alc]
    first | exact (finish _ _).trans (cancel _) | rfl

def determinant : Determinant 3 where
  det := det
  product := det_mul
  transposed := det_transpose
  unitScale s hs := by
    rw [scalar_det]
    exact nzMul (nzMul hs hs) hs
  update s a v := by
    unfold outer normSq
    rw [sum3, scalar_det]
    apply proveEq
    simp only [det, minor, id3, atScale, atDiff, atMatrix]
    dsimp only [entry, get, mat3, Fin.val_ofNat, Nat.reduceMod]
    generalize v 0 = x, v 1 = y, v 2 = z
    unfold Same
    apply start
    conv =>
      lhs
      try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
        Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
      simp only [↓pushNeg, pushPos]
      try simp only [Int.add_zero, az, aa, ac, alc]
    first | exact (finish _ _).trans (cancel _) | rfl

def skewMatrix (a b c : Int) := mat3 0 a b (-a) 0 c (-b) (-c) 0

theorem skew_matrix (a b c : Int) : skew (skewMatrix a b c) := by
  unfold skew skewMatrix
  apply ext
  apply split3 <;> apply split3
  all_goals
    apply proveEq
    simp only [atScale, atTr]
    dsimp only [entry, get, mat3, Fin.val_ofNat, Nat.reduceMod]
    unfold Same
    try rfl
    all_goals
      apply start
      conv =>
        lhs
        try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
          Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
        simp only [↓pushNeg, pushPos]
        try simp only [Int.add_zero, az, aa, ac, alc]
      first | exact (finish _ _).trans (cancel _) | rfl

theorem denominator (t a b c : Int) :
    det (plusSkew t (skewMatrix a b c)) = t*(t*t + (a*a + (b*b + c*c))) := by
  unfold plusSkew skewMatrix
  rw [det_transpose]
  apply proveEq
  simp only [det, minor, id3, atScale, atDiff]
  dsimp only [entry, get, mat3, Fin.val_ofNat, Nat.reduceMod]
  unfold Same
  try rfl
  all_goals
    apply start
    conv =>
      lhs
      try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
        Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
      simp only [↓pushNeg, pushPos]
      try simp only [Int.add_zero, az, aa, ac, alc]
    first | exact (finish _ _).trans (cancel _) | rfl

def cayley (t a b c : Int) :=
  sub (smul t (id 3)) (skewMatrix a b c) * adj (plusSkew t (skewMatrix a b c))

theorem cayley_so (t a b c : Int) (ht : t ≠ 0) :
    proper determinant (cayley t a b c) (det (plusSkew t (skewMatrix a b c))) := by
  apply cayley_special_orthogonal _ _ _ _ (skew_matrix a b c) _ _ (mul_adj_eq_det_smul_id _) (adj_mul _)
  rw [denominator]
  exact nzMul ht (sumNZ (nnSq _) (nnAdd (nnSq _) (nnAdd (nnSq _) (nnSq _))) (nzMul ht ht))

theorem cayley_action (X : Mat 3 3) (t a b c : Int) (ht : t ≠ 0) :
    let s := det (plusSkew t (skewMatrix a b c))
    gram (X * cayley t a b c) = smul (s*s) (gram X) ∧
    det (X * cayley t a b c) = det (smul s X) :=
  orientation_preserved determinant X _ _ (cayley_so t a b c ht)

theorem householder_action (X : Mat 3 3) (v : Fin 3 → Int) (hv : ∃ i, v i ≠ 0) :
    gram (X * householder v) = smul (normSq v * normSq v) (gram X) ∧
    det (X * householder v) = -det (smul (normSq v) X) :=
  orientation_reversed determinant X _ _ (householder_reflection determinant v hv)

theorem proper_action (X Q : Mat 3 3) (h : isProperOrthogonal Q) :
    gram (X * Q) = gram X ∧ det (X * Q) = det X :=
  so_orientation determinant X Q h.1 h.2

theorem reflection_action (X H : Mat 3 3) (h : isOrthogonal H) (hd : det H = -1) :
    gram (X * H) = gram X ∧ det (X * H) = -det X :=
  chiral_sign_flip determinant X H h hd

end D3

end PlatonicWhitening
