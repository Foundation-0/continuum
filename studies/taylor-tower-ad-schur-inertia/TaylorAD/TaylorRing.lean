/-
TaylorAD Group 1: exact truncated Taylor ring Z[e]/(e^3) as coefficient triples
(c0, c1, c2), plus general Nat-indexed Cauchy coefficients (pure Init, Int).
-/

namespace TaylorAD.TaylorRing

def Ser3 : Type := Int × Int × Int

def sadd (a b : Ser3) : Ser3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def sneg (a : Ser3) : Ser3 := (-a.1, -a.2.1, -a.2.2)

def smul (a b : Ser3) : Ser3 :=
  (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1,
    a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

def szero : Ser3 := (0, 0, 0)

def sone : Ser3 := (1, 0, 0)

def seed (x0 : Int) : Ser3 := (x0, 1, 0)

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def cauchyCoeff (a b : Nat → Int) (k : Nat) : Int :=
  sumTo (k + 1) (fun j => a j * b (k - j))

theorem sadd_comm (a b : Ser3) : sadd a b = sadd b a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [sadd, Int.add_comm]

theorem sadd_assoc (a b c : Ser3) : sadd (sadd a b) c = sadd a (sadd b c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [sadd, Int.add_assoc]

theorem szero_add (a : Ser3) : sadd szero a = a := by
  obtain ⟨a0, a1, a2⟩ := a
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [sadd, szero, Int.zero_add]

theorem sadd_sneg (a : Ser3) : sadd a (sneg a) = szero := by
  obtain ⟨a0, a1, a2⟩ := a
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [sadd, sneg, szero] <;> omega

theorem smul_comm (a b : Ser3) : smul a b = smul b a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [smul, Int.mul_comm]
  · simp only [smul, Int.mul_comm, Int.add_comm]
  · simp only [smul, Int.mul_comm, Int.add_comm, Int.add_left_comm]

theorem smul_assoc (a b c : Ser3) : smul (smul a b) c = smul a (smul b c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [smul, Int.mul_assoc]
  · simp only [smul, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
    omega
  · simp only [smul, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
    omega

theorem smul_sadd_distrib (a b c : Ser3) :
    smul a (sadd b c) = sadd (smul a b) (smul a c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [smul, sadd, Int.mul_add]
  · simp only [smul, sadd, Int.mul_add, Int.mul_comm]
    omega
  · simp only [smul, sadd, Int.mul_add, Int.mul_comm]
    omega

theorem sone_mul (a : Ser3) : smul sone a = a := by
  obtain ⟨a0, a1, a2⟩ := a
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [smul, sone]

theorem seed_mul_seed_c1 (x y : Int) :
    (smul (seed x) (seed y)).2.1 = x + y := by
  simp [smul, seed]

theorem cauchy_coeff_zero (a b : Nat → Int) :
    cauchyCoeff a b 0 = a 0 * b 0 := by
  simp [cauchyCoeff, sumTo]

theorem cauchy_coeff_one (a b : Nat → Int) :
    cauchyCoeff a b 1 = a 0 * b 1 + a 1 * b 0 := by
  simp only [cauchyCoeff, sumTo]
  show 0 + a 0 * b 1 + a 1 * b 0 = a 0 * b 1 + a 1 * b 0
  omega

theorem cauchy_coeff_two (a b : Nat → Int) :
    cauchyCoeff a b 2 = a 0 * b 2 + (a 1 * b 1 + a 2 * b 0) := by
  simp only [cauchyCoeff, sumTo]
  show 0 + a 0 * b 2 + a 1 * b 1 + a 2 * b 0 =
    a 0 * b 2 + (a 1 * b 1 + a 2 * b 0)
  omega

theorem nonvacuity_taylor_ring :
    (smul (2, 1, 3) (5, 7, 11) = (10, 19, 44)) ∧
    (sadd (smul (2, 1, 3) (5, 7, 11)) (1, 1, 1) = (11, 20, 45)) ∧
    (smul (seed 4) (seed 9)).2.1 = 13 ∧
    cauchyCoeff (fun j => (j : Int) + 1) (fun j => (j : Int) + 2) 2 = 16 :=
  ⟨rfl, rfl, rfl, rfl⟩

end TaylorAD.TaylorRing
