namespace LatentCodecDuality
variable {A B C : Type}

/-- Operator powers evaluated on a state. -/
def run (m : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => m (run m n x)

def Faithful (f : A → B) := ∀ x y, f x = f y → x = y
def Loss (f : A → B) := ∃ x y, x ≠ y ∧ f x = f y
def LeftInv (d : B → A) (e : A → B) := ∀ x, d (e x) = x
def Inter (e : A → B) (m : A → A) (q : B → B) := ∀ x, e (m x) = q (e x)
def boundary (e : A → B) (d : B → A) (q : B → B) (n : Nat) (x : A) :=
  d (run q n (e x))

variable (m : A → A) (n k : Nat) (x : A)

theorem run_add : run m (n+k) x = run m k (run m n x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg m ih

theorem run_first : run m (n+1) x = run m n (m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg m ih

theorem run_block : run (run m n) k x = run m (n*k) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, run_add m, ← ih]; rfl

theorem run_fixed (h : m x = x) : run m n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg m ih).trans h

theorem run_preserves (f : A → B) (h : ∀ a, f (m a) = f a) :
    f (run m n x) = f x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).trans ih

theorem run_additive (add : A → A → A) (h : ∀ a b, m (add a b) = add (m a) (m b))
    (y : A) : run m n (add x y) = add (run m n x) (run m n y) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg m ih).trans (h _ _)

variable {m} {e : A → B} {d : B → A} {q : B → B}

theorem inter_run (h : Inter e m q) : e (run m n x) = run q n (e x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).trans (congrArg q ih)

theorem inter_comp {f : B → C} {u : C → C} (h : Inter e m q) (g : Inter f q u) :
    Inter (f ∘ e) m u := fun a => (congrArg f (h a)).trans (g _)

theorem inter_cancel (i : LeftInv d e) (h : Inter e m q) : d (q (e x)) = m x :=
  (congrArg d (h x).symm).trans (i _)

theorem boundary_exact (i : LeftInv d e) (h : Inter e m q) :
    boundary e d q n x = run m n x := inter_cancel x i (inter_run n · h)

theorem boundary_split (i : LeftInv d e) (h : Inter e m q) :
    boundary e d q (n+k) x = boundary e d q k (boundary e d q n x) := by
  rw [boundary_exact _ _ i h, boundary_exact _ _ i h, boundary_exact _ _ i h, run_add]

theorem boundary_readout (i : LeftInv d e) (h : Inter e m q) (r : A → C) :
    r (boundary e d q n x) = r (run m n x) := congrArg r (boundary_exact n x i h)

theorem left_faithful (i : LeftInv d e) : Faithful e :=
  fun a b h => (i a).symm.trans ((congrArg d h).trans (i b))

theorem faithful_comp {f : B → C} (h : Faithful e) (g : Faithful f) :
    Faithful (f ∘ e) := fun a b p => h a b (g _ _ p)

theorem faithful_run (h : Faithful m) : Faithful (run m n) := by
  induction n with
  | zero => exact fun _ _ p => p
  | succ n ih => exact faithful_comp ih h

theorem inverse_run {r : A → A} (i : LeftInv r m) : LeftInv (run r n) (run m n) := by
  intro a
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_first r]
    exact (congrArg (run r n) (i _)).trans ih

theorem boundary_faithful (i : LeftInv d e) (h : Inter e m q) (f : Faithful m) :
    Faithful (boundary e d q n) := by
  intro a b p
  rw [boundary_exact _ _ i h, boundary_exact _ _ i h] at p
  exact faithful_run n f a b p

theorem loss_excludes_faithful (h : Loss e) : ¬ Faithful e := by
  obtain ⟨a,b,ne,eq⟩ := h
  exact fun f => ne (f a b eq)

theorem loss_no_decoder (h : Loss e) : ¬ LeftInv d e :=
  fun i => loss_excludes_faithful h (left_faithful i)

theorem loss_post (f : B → C) (h : Loss e) : Loss (f ∘ e) := by
  obtain ⟨a,b,ne,eq⟩ := h
  exact ⟨a,b,ne,congrArg f eq⟩

theorem loss_run (h : Loss m) : Loss (run m (n+1)) := by
  obtain ⟨a,b,ne,eq⟩ := h
  refine ⟨a,b,ne,?_⟩
  rw [run_first, run_first m n b, eq]

theorem loss_pre {r : A → A} (i : LeftInv m r) (h : Loss e) : Loss (e ∘ m) := by
  obtain ⟨a,b,ne,eq⟩ := h
  refine ⟨r a,r b,fun p => ne (left_faithful i _ _ p),?_⟩
  change e (m (r a)) = e (m (r b))
  rw [i a, i b, eq]

theorem loss_mismatch (h : Loss e) {f : A → C} (g : Faithful f) (r : B → C) :
    ¬ ∀ a, r (e a) = f a := by
  obtain ⟨a,b,ne,eq⟩ := h
  intro p
  exact ne (g a b ((p a).symm.trans ((congrArg r eq).trans (p b))))

theorem token_wall (p : A → A) (h : Loss (p ∘ m)) (g : Faithful m) (r : A → A) :
    ¬ ∀ a, r (run (p ∘ m) (n+1) a) = run m (n+1) a :=
  loss_mismatch (loss_run n h) (faithful_run _ g) r

theorem projector_codec (i : LeftInv d e) : ∀ b, (e ∘ d) ((e ∘ d) b) = (e ∘ d) b :=
  fun b => congrArg e (i (d b))

theorem codec_step (i : LeftInv d e) (h : Inter e m q) :
    Inter e m ((e ∘ d) ∘ q) := fun a =>
  congrArg e (inter_cancel a i h).symm

theorem visible_run (p : A → A) (h : ∀ a, p (m (p a)) = m (p a)) :
    run (p ∘ m) n (p x) = run m n (p x) ∧ p (run m (n+1) (p x)) = run m (n+1) (p x) := by
  induction n with
  | zero => exact ⟨rfl,h x⟩
  | succ n ih =>
    refine ⟨(congrArg (p ∘ m) ih.1).trans ih.2,?_⟩
    have g := h (run m (n+1) (p x))
    rw [ih.2] at g
    exact g

theorem commuted_projection (p : A → A) (h : Inter p m m) (i : ∀ a, p (p a) = p a) :
    run (p ∘ m) n (p x) = p (run m n x) := by
  have g : ∀ a, p (m (p a)) = m (p a) := fun a => (h _).trans (congrArg m (i a))
  exact (visible_run n x p g).1.trans (inter_run n x h).symm

theorem visible_criterion (p : A → A) :
    (∀ a, p (m (p a)) = m (p a)) ↔
    (∀ t a, run (p ∘ m) t (p a) = run m t (p a)) :=
  ⟨fun h t a => (visible_run t a p h).1, fun h a => h 1 a⟩

theorem codec_criterion (i : LeftInv d e) (j : LeftInv e d) :
    Inter e m q ↔ (∀ t a, boundary e d q t a = run m t a) := by
  constructor
  · exact fun h t a => boundary_exact t a i h
  · intro h a
    exact (congrArg e (h 1 a).symm).trans (j (q (e a)))

theorem loss_input_codec (h : Loss e) (f : Faithful m) :
    ¬ ∀ a, boundary e d q n a = run m n a :=
  loss_mismatch h (faithful_run n f) (d ∘ run q n)

end LatentCodecDuality
