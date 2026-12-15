import Network.Energy
namespace Network

theorem power (n m : Nat) (B : Mat) (r i v : Vec)
    (ohm : ∀ e, e < m → r e * i e = dropAt n B v e) :
    energy m r i = dot n v (divAt m B i) := by
  rw [← green]
  exact finSum_ext m _ _ fun e he => congrArg (· * i e) (ohm e he)

theorem dirichlet (n m : Nat) (B : Mat) (c v z : Vec)
    (fixed : ∀ u, u < n → z u = 0 ∨ divAt m B (weight c (dropAt n B v)) u = 0) :
    energy m c (vecAdd (dropAt n B v) (dropAt n B z)) =
      energy m c (dropAt n B v) + energy m c (dropAt n B z) := by
  apply expandEnergy
  rw [dot_comm, green, ← finSum_zero n]
  apply finSum_ext
  intro u hu
  rcases fixed u hu with h | h
  · rw [h, izero_mul]
  · rw [h, imul_zero]

theorem sourceWork (n s t : Nat) (v : Vec) (hs : s < n) (ht : t < n) :
    dot n v (vecSub (basisVec s) (basisVec t)) = v s - v t := by
  have atNode (k : Nat) (hk : k < n) : dot n v (basisVec k) = v k := by
    rw [← finSum_delta n k hk (v k)]
    apply finSum_ext
    intro i _
    unfold basisVec
    cases h : Nat.beq i k with
    | false => exact imul_zero _
    | true =>
      rw [nat_beq_true_eq_af h]
      exact imul_one _
  rw [dot_sub_right, atNode s hs, atNode t ht]

-- F s is the current from s to a common ground. Differences give pair flows.
theorem resistanceEmbedding (n m : Nat) (B : Mat) (r : Vec) (F U : Mat)
    (s t : Nat) (hs : s < n) (ht : t < n)
    (ohm : ∀ a e, e < m → r e * F a e = dropAt n B (U a) e)
    (loads : ∀ u, u < n → divAt m B (vecSub (F s) (F t)) u =
      vecSub (basisVec s) (basisVec t) u) :
    energy m r (vecSub (F s) (F t)) =
      (U s s - U t s) - (U s t - U t t) := by
  have h : ∀ e, e < m → r e * vecSub (F s) (F t) e =
      dropAt n B (vecSub (U s) (U t)) e := by
    intro e he
    change r e * (F s e - F t e) = dot n (matT B e) (vecSub (U s) (U t))
    rw [imul_sub, ohm s e he, ohm t e he, dot_sub_right]
    rfl
  rw [power n m B _ _ _ h]
  refine Eq.trans ?_ (sourceWork n s t (vecSub (U s) (U t)) hs ht)
  exact finSum_ext n _ _ fun u hu => congrArg (vecSub (U s) (U t) u * ·) (loads u hu)

-- Nonnegative weights make the current Gram matrix positive semidefinite.
def currentGram (m : Nat) (r : Vec) (F : Mat) : Mat :=
  fun i j => dot m (weight r (F i)) (F j)

theorem gramPSD (n m : Nat) (r : Vec) (F : Mat) (x : Vec)
    (hr : ∀ e, e < m → 1 ≤ r e) :
    0 ≤ dot n x (matVec n (currentGram m r F) x) := by
  let y := fun e => dot n (matT F e) x
  have h : dot n x (matVec n (currentGram m r F) x) = energy m r y := by
    change _ = dot m (weight r y) (dropAt n F x)
    rw [dot_comm m, green]
    apply finSum_ext
    intro i _
    apply congrArg (x i * ·)
    change finSum n (fun j => dot m (weight r (F i)) (F j) * x j) =
      dot m (F i) (weight r y)
    have a := finSum_ext n _ _ fun j _ =>
      (finSum_scale_right m (x j) (fun e => weight r (F i) e * F j e)).symm
    unfold dot
    rw [a, finSum_swap]
    apply finSum_ext
    intro e _
    change _ = F i e * (r e * finSum n (fun j => F j e * x j))
    rw [← imul_assoc, ← finSum_scale]
    apply finSum_ext
    intro j _
    unfold weight
    rw [imul_assoc (r e * F i e), imul_comm (r e) (F i e)]
  rw [h]
  exact energyNonneg m r y hr
end Network
