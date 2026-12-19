import PlatonicWhitening.Arithmetic

namespace PlatonicWhitening

/- Nested products allow actual matrix equality without function extensionality. -/
def Vec (α : Type) : Nat → Type
  | 0 => Unit
  | n+1 => α × Vec α n

variable {α : Type} {m n k l : Nat}


instance (priority := high) indexNonzero (n : Nat) : NeZero (n+1) := ⟨fun h => by cases h⟩

def tab : (n : Nat) → (Fin n → α) → Vec α n
  | 0, _ => ()
  | n+1, f => (f 0, tab n (fun i => f i.succ))

def get : {n : Nat} → Vec α n → Fin n → α
  | _+1, v, ⟨0,_⟩ => v.1
  | _+1, v, ⟨i+1,h⟩ => get v.2 ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem getTab (f : Fin n → α) (i : Fin n) : get (tab n f) i = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨_|i,h⟩ := i
    · rfl
    · exact ih (fun j => f j.succ) ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem vecExt {v w : Vec α n} (h : ∀ i, get v i = get w i) : v = w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · exact h 0
    · exact ih (fun i => h i.succ)

def total : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)

theorem totalCongr {f g : Fin n → Int} (h : ∀ i, f i = g i) : total f = total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (congrArg (· + _) (h 0)).trans (congrArg (g 0 + ·) (ih (f := fun i => f i.succ) (g := fun i => g i.succ)
      (fun i => h i.succ)))

theorem totalZero (n : Nat) : total (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (az _).trans ih

theorem totalAdd (f g : Fin n → Int) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (fun i => f i.succ) (fun i => g i.succ), total, total, aa, alc (g 0), aa]

theorem totalMul (a : Int) (f : Fin n → Int) :
    total (fun i => a * f i) = a * total f := by
  induction n with
  | zero => exact (Int.mul_zero _).symm
  | succ n ih => rw [total, ih (fun i => f i.succ), total, ma]

theorem mulTotal (f : Fin n → Int) (a : Int) :
    total (fun i => f i * a) = total f * a := by
  rw [totalCongr (g := fun i => a * f i) (fun i => mc _ _), totalMul, mc]

theorem totalSwap (f : Fin m → Fin n → Int) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero => exact (totalZero _).symm
  | succ m ih =>
    rw [total, ih (fun i => f i.succ), ← totalAdd]
    rfl

def delta (i j : Fin n) : Int := if i.val = j.val then 1 else 0

theorem deltaSymm (i j : Fin n) : delta i j = delta j i := by
  unfold delta
  match decEq i.val j.val with
  | isTrue h => rw [ite_eq_left h, ite_eq_left h.symm]
  | isFalse h => rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

theorem totalDelta (f : Fin n → Int) (i : Fin n) :
    total (fun j => delta i j * f j) = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨_|i,h⟩ := i
    · rw [total, totalCongr (f := fun j : Fin n => delta ⟨0,h⟩ j.succ * f j.succ) (g := fun _ : Fin n => 0) (fun j => mz (f j.succ)), totalZero,
        Int.add_zero]
      exact om _
    · rw [total]
      refine (congrArg (· + _) (mz (f 0))).trans ((az _).trans ?_)
      let u : Fin n := ⟨i,Nat.lt_of_succ_lt_succ h⟩
      refine Eq.trans ?_ (ih (fun j => f j.succ) u)
      apply totalCongr
      intro j
      unfold delta
      change (if i.succ = j.val.succ then _ else _) * _ = (if i = j.val then _ else _) * _
      match decEq i j.val with
      | isTrue e => rw [ite_eq_left e, ite_eq_left (congrArg Nat.succ e)]
      | isFalse e => rw [ite_eq_right e, ite_eq_right (fun h => e (Nat.succ.inj h))]

abbrev Mat (m n : Nat) := Vec (Vec Int n) m

def matrix (f : Fin m → Fin n → Int) : Mat m n := tab m (fun i => tab n (f i))
def entry (X : Mat m n) (i : Fin m) (j : Fin n) := get (get X i) j

theorem atMatrix (f : Fin m → Fin n → Int) (i j) : entry (matrix f) i j = f i j := by
  unfold entry matrix
  rw [getTab, getTab]

theorem ext {X Y : Mat m n} (h : ∀ i j, entry X i j = entry Y i j) : X = Y :=
  vecExt (fun i => vecExt (h i))

def mul (X : Mat m n) (Y : Mat n k) : Mat m k :=
  matrix fun i j => total (fun t => entry X i t * entry Y t j)
def transpose (X : Mat m n) : Mat n m := matrix fun i j => entry X j i
def smul (a : Int) (X : Mat m n) : Mat m n := matrix fun i j => a * entry X i j
def sub (X Y : Mat m n) : Mat m n := matrix fun i j => entry X i j - entry Y i j
def id (n : Nat) : Mat n n := matrix delta
instance : HMul (Mat m n) (Mat n k) (Mat m k) := ⟨mul⟩
def gram (X : Mat m n) := X * transpose X
def rightGram (X : Mat m n) := transpose X * X
def frobSq (X : Mat m n) := total fun i => total fun j => entry X i j * entry X i j
def isOrthogonal (Q : Mat n n) := gram Q = id n


theorem atMul (X : Mat m n) (Y : Mat n k) (i j) :
    entry (X * Y) i j = total (fun t => entry X i t * entry Y t j) := atMatrix ..
theorem atTr (X : Mat m n) (i j) : entry (transpose X) i j = entry X j i := atMatrix ..
theorem atScale (s : Int) (X : Mat m n) (i j) : entry (smul s X) i j = s * entry X i j :=
  atMatrix ..

theorem atDiff (A B : Mat m n) (i j) : entry (sub A B) i j = entry A i j - entry B i j :=
  atMatrix ..

theorem assoc (X : Mat m n) (Y : Mat n k) (Z : Mat k l) :
    (X * Y) * Z = X * (Y * Z) := by
  apply ext
  intro i j
  rw [atMul, atMul]
  refine Eq.trans ?_ ((totalSwap (fun a b => entry X i a * (entry Y a b * entry Z b j))).symm.trans ?_)
  · apply totalCongr
    intro b
    rw [atMul, ← mulTotal]
    exact totalCongr (fun a => mm ..)
  · apply totalCongr
    intro a
    rw [atMul, totalMul]

theorem transpose_mul (X : Mat m n) (Y : Mat n k) :
    transpose (X * Y) = transpose Y * transpose X := by
  apply ext
  intro i j
  rw [atTr, atMul, atMul]
  apply totalCongr
  intro t
  rw [atTr, atTr, mc]

theorem trTr (X : Mat m n) : transpose (transpose X) = X := by
  apply ext
  intro i j
  rw [atTr, atTr]

theorem gram_transpose (X : Mat m n) : transpose (gram X) = gram X := by
  unfold gram
  rw [transpose_mul, trTr]

theorem idMul (X : Mat m n) : id m * X = X := by
  apply ext
  intro i j
  rw [atMul]
  refine Eq.trans ?_ (totalDelta (fun t => entry X t j) i)
  apply totalCongr
  intro t
  unfold id
  rw [atMatrix]

theorem mulId (X : Mat m n) : X * id n = X := by
  apply ext
  intro i j
  rw [atMul]
  refine Eq.trans ?_ (totalDelta (entry X i) j)
  apply totalCongr
  intro t
  unfold id
  rw [atMatrix, deltaSymm, mc]

theorem scaleMul (s : Int) (X : Mat m n) (Y : Mat n k) :
    smul s X * Y = smul s (X * Y) := by
  apply ext
  intro i j
  rw [atMul, atScale, atMul, ← totalMul]
  apply totalCongr
  intro t
  rw [atScale, mm]

theorem mulScale (s : Int) (X : Mat m n) (Y : Mat n k) :
    X * smul s Y = smul s (X * Y) := by
  apply ext
  intro i j
  rw [atMul, atScale, atMul, ← totalMul]
  apply totalCongr
  intro t
  rw [atScale, mlc]

theorem scaleScale (s t : Int) (X : Mat m n) : smul s (smul t X) = smul (s*t) X := by
  apply ext
  intro i j
  rw [atScale, atScale, atScale, mm]

theorem scaleInj {s : Int} (h : s ≠ 0) {X Y : Mat m n} (e : smul s X = smul s Y) : X = Y := by
  apply ext
  intro i j
  have d := congrArg (fun A => entry A i j) e
  rw [atScale, atScale] at d
  exact cancelMul h d

theorem totalNN {f : Fin n → Int} (h : ∀ i, NN (f i)) : NN (total f) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => exact nnAdd (h 0) (ih (f := fun i => f i.succ) (fun i => h i.succ))

theorem totalVanish {f : Fin n → Int} (h : ∀ i, NN (f i)) (e : total f = 0) :
    ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    have hg : ∀ i, NN (g i) := fun i => h i.succ
    have p := zeroParts (h 0) (totalNN hg) e
    intro i
    obtain ⟨_|i,hi⟩ := i
    · exact p.1
    · exact ih hg p.2 ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem frob_pos {X Y : Mat m n} (h : X ≠ Y) : 0 < frobSq (sub X Y) := by
  apply positive (totalNN (fun _ => totalNN (fun _ => nnSq _)))
  intro e
  apply h
  apply ext
  intro i j
  have z := totalVanish (fun _ => totalNN (fun _ => nnSq _)) e i
  have t := totalVanish (fun _ => nnSq _) z j
  unfold sub at t
  rw [atMatrix] at t
  apply ofSubZero
  match decEq (entry X i j - entry Y i j) 0 with
  | isTrue a => exact a
  | isFalse a => exact (nzMul a a t).elim

theorem frob_zero (X : Mat m n) : frobSq (sub X X) = 0 := by
  refine Eq.trans ?_ (totalZero m)
  apply totalCongr
  intro i
  refine Eq.trans ?_ (totalZero n)
  apply totalCongr
  intro j
  unfold sub
  rw [atMatrix, Int.sub_eq_add_neg, cancel, mz]

theorem sum2 (f : Fin 2 → Int) : total f = f 0 + f 1 :=
  congrArg (f 0 + ·) (Int.add_zero _)
theorem sum3 (f : Fin 3 → Int) : total f = f 0 + (f 1 + f 2) :=
  congrArg (f 0 + ·) (congrArg (f 1 + ·) (Int.add_zero _))

def Same (x y : Int) := x = y
theorem proveEq {x y : Int} (h : Same x y) : x = y := h

def mat2 (a b c d : Int) : Mat 2 2 := ((a,b,()),(c,d,()),())
def mat3 (a b c d e f g h i : Int) : Mat 3 3 :=
  ((a,b,c,()),(d,e,f,()),(g,h,i,()),())

theorem split2 {P : Fin 2 → Prop} (a : P 0) (b : P 1) (i : Fin 2) : P i := by
  obtain ⟨_|_|i,h⟩ := i
  · exact a
  · exact b
  · exact Fin.elim0 ⟨i,Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)⟩

theorem split3 {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) (i : Fin 3) : P i := by
  obtain ⟨_|_|_|i,h⟩ := i
  · exact a
  · exact b
  · exact c
  · exact Fin.elim0 ⟨i,Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))⟩

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem unpack2 (X : Mat 2 2) : ∃ a b c d, X = mat2 a b c d :=
  ⟨entry X 0 0, entry X 0 1, entry X 1 0, entry X 1 1, rfl⟩

theorem id2 : id 2 = mat2 1 0 0 1 := rfl

namespace D2

def det (A : Mat 2 2) := entry A 0 0 * entry A 1 1 - entry A 0 1 * entry A 1 0
def adj (A : Mat 2 2) := mat2 (entry A 1 1) (-entry A 0 1) (-entry A 1 0) (entry A 0 0)
def isProperOrthogonal (Q : Mat 2 2) := isOrthogonal Q ∧ det Q = 1

theorem det_mul (A B : Mat 2 2) : det (A * B) = det A * det B := by
  obtain ⟨a,b,c,d,rfl⟩ := unpack2 A
  obtain ⟨e,f,g,h,rfl⟩ := unpack2 B
  apply proveEq
  simp only [det, atMul, sum2]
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

theorem det_transpose (A : Mat 2 2) : det (transpose A) = det A := by
  obtain ⟨a,b,c,d,rfl⟩ := unpack2 A
  apply proveEq
  simp only [det, atTr]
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

theorem mul_adj_eq_det_smul_id (A : Mat 2 2) : A * adj A = smul (det A) (id 2) := by
  obtain ⟨a,b,c,d,rfl⟩ := unpack2 A
  apply ext
  apply split2 <;> apply split2
  all_goals
    apply proveEq
    simp only [det, adj, id2, atMul, sum2, atScale]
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

theorem adj_mul (A : Mat 2 2) : adj A * A = smul (det A) (id 2) := by
  obtain ⟨a,b,c,d,rfl⟩ := unpack2 A
  apply ext
  apply split2 <;> apply split2
  all_goals
    apply proveEq
    simp only [det, adj, id2, atMul, sum2, atScale]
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

theorem gram_det (A : Mat 2 2) : det (gram A) = det A * det A := by
  unfold gram
  rw [det_mul, det_transpose]

theorem adj_mul_reverse (A B : Mat 2 2) : adj (A * B) = adj B * adj A := by
  obtain ⟨a,b,c,d,rfl⟩ := unpack2 A
  obtain ⟨e,f,g,h,rfl⟩ := unpack2 B
  apply ext
  apply split2 <;> apply split2
  all_goals
    apply proveEq
    simp only [adj, atMul, sum2]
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

theorem adj_transpose (A : Mat 2 2) : transpose (adj A) = adj (transpose A) := by
  obtain ⟨a,b,c,d,rfl⟩ := unpack2 A
  apply ext
  apply split2 <;> apply split2
  all_goals
    apply proveEq
    simp only [adj, atTr]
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

theorem det_scale (s : Int) (A : Mat 2 2) : det (smul s A) = s*s*det A := by
  obtain ⟨a,b,c,d,rfl⟩ := unpack2 A
  apply proveEq
  simp only [det, atScale]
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

end D2

theorem unpack3 (X : Mat 3 3) : ∃ a b c d e f g h i, X = mat3 a b c d e f g h i :=
  ⟨entry X 0 0, entry X 0 1, entry X 0 2, entry X 1 0, entry X 1 1, entry X 1 2, entry X 2 0, entry X 2 1, entry X 2 2, rfl⟩

theorem id3 : id 3 = mat3 1 0 0 0 1 0 0 0 1 := rfl

namespace D3

def minor (A : Mat 3 3) (i j k l : Fin 3) :=
  entry A i k * entry A j l - entry A i l * entry A j k

def det (A : Mat 3 3) :=
  entry A 0 0 * minor A 1 2 1 2 - entry A 0 1 * minor A 1 2 0 2 +
  entry A 0 2 * minor A 1 2 0 1

def adj (A : Mat 3 3) := mat3
  (minor A 1 2 1 2) (minor A 2 0 1 2) (minor A 0 1 1 2)
  (minor A 1 2 2 0) (minor A 2 0 2 0) (minor A 0 1 2 0)
  (minor A 1 2 0 1) (minor A 2 0 0 1) (minor A 0 1 0 1)
def isProperOrthogonal (Q : Mat 3 3) := isOrthogonal Q ∧ det Q = 1

theorem minor_mul (A B : Mat 3 3) (i j k l : Fin 3) :
    minor (A * B) i j k l =
    minor A i j 1 2 * minor B 1 2 k l + (minor A i j 2 0 * minor B 2 0 k l +
    minor A i j 0 1 * minor B 0 1 k l) := by
  apply proveEq
  simp only [minor, atMul, sum3]
  generalize entry A i 0 = a, entry A i 1 = b, entry A i 2 = c,
    entry A j 0 = d, entry A j 1 = e, entry A j 2 = f,
    entry B 0 k = g, entry B 1 k = h, entry B 2 k = p,
    entry B 0 l = q, entry B 1 l = r, entry B 2 l = s
  unfold Same
  apply start
  conv =>
    lhs
    try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
      Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
    simp only [↓pushNeg, pushPos]
    try simp only [Int.add_zero, az, aa, ac, alc]
  first | exact (finish _ _).trans (cancel _) | rfl

theorem det_transpose (A : Mat 3 3) : det (transpose A) = det A := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := unpack3 A
  apply proveEq
  simp only [det, minor, atTr]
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

theorem mul_adj_eq_det_smul_id (A : Mat 3 3) : A * adj A = smul (det A) (id 3) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := unpack3 A
  apply ext
  apply split3 <;> apply split3
  all_goals
    apply proveEq
    simp only [det, adj, minor, id3, atMul, sum3, atScale]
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

theorem adj_mul (A : Mat 3 3) : adj A * A = smul (det A) (id 3) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := unpack3 A
  apply ext
  apply split3 <;> apply split3
  all_goals
    apply proveEq
    simp only [det, adj, minor, id3, atMul, sum3, atScale]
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

theorem adj_mul_reverse (A B : Mat 3 3) : adj (A * B) = adj B * adj A := by
  apply ext
  apply split3 <;> apply split3 <;>
    (rw [atMul, sum3]
     unfold adj
     dsimp only [entry, get, mat3, Fin.val_ofNat, Nat.reduceMod]
     rw [minor_mul, mc (minor A _ _ 1 2), mc (minor A _ _ 2 0), mc (minor A _ _ 0 1)])

theorem det_mul (A B : Mat 3 3) : det (A * B) = det A * det B := by
  have h := mul_adj_eq_det_smul_id (A * B)
  rw [adj_mul_reverse, assoc, ← assoc B, mul_adj_eq_det_smul_id, scaleMul, idMul,
    mulScale, mul_adj_eq_det_smul_id, scaleScale, mc] at h
  have e := congrArg (fun M => entry M 0 0) h
  rw [atScale, atScale, id3] at e
  exact (mo _).symm.trans (e.symm.trans (mo _))

theorem gram_det (A : Mat 3 3) : det (gram A) = det A * det A := by
  unfold gram
  rw [det_mul, det_transpose]

end D3

abbrev Frame3 := Mat 3 2
abbrev Frame4 := Mat 4 2

def minorRows (X : Frame3) (i j : Fin 3) :=
  entry X i 0 * entry X j 1 - entry X i 1 * entry X j 0

theorem binet_cauchy (X Y : Frame3) :
    D2.det (transpose X * Y) =
    minorRows X 0 1 * minorRows Y 0 1 + minorRows X 0 2 * minorRows Y 0 2 +
    minorRows X 1 2 * minorRows Y 1 2 := by
  apply proveEq
  simp only [D2.det, minorRows, atMul, sum3]
  simp only [atTr]
  generalize entry X 0 0 = a, entry X 0 1 = b, entry X 1 0 = c, entry X 1 1 = d,
    entry X 2 0 = e, entry X 2 1 = f, entry Y 0 0 = g, entry Y 0 1 = h,
    entry Y 1 0 = p, entry Y 1 1 = q, entry Y 2 0 = r, entry Y 2 1 = s
  unfold Same
  apply start
  conv =>
    lhs
    try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
      Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
    simp only [↓pushNeg, pushPos]
    try simp only [Int.add_zero, az, aa, ac, alc]
  first | exact (finish _ _).trans (cancel _) | rfl

end PlatonicWhitening
