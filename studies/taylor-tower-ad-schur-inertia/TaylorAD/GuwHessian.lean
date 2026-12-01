/-
TaylorAD Group 3: exact second-order directional (GUW) Hessian recovery by
polarization for bivariate quadratics over Int (pure Init).
For f(x, y) = a*x*x + 2*b*x*y + c*y*y the Hessian is [[2a, 2b], [2b, 2c]],
and 2*H12 = D2(e1+e2) - D2(e1) - D2(e2) where D2(v) = 2 * (e^2 coeff).
The link to Taylor AD is genuine: quadEvalSer evaluates the quadratic with
the ring operations sadd/smul on directionally seeded series, and
quad_eval_c0/c1/c2 compute its coefficients from those operations.
-/

import TaylorAD.TaylorRing

namespace TaylorAD.GuwHessian

def quadDirC2 (a b c u v : Int) : Int :=
  a * u * u + 2 * b * u * v + c * v * v

def dirD2 (a b c u v : Int) : Int := 2 * quadDirC2 a b c u v

def seedDir (x0 u : Int) : TaylorRing.Ser3 := (x0, u, 0)

def constSer (k : Int) : TaylorRing.Ser3 := (k, 0, 0)

def quadEvalSer (a b c x0 y0 u v : Int) : TaylorRing.Ser3 :=
  TaylorRing.sadd
    (TaylorRing.sadd
      (TaylorRing.smul (constSer a)
        (TaylorRing.smul (seedDir x0 u) (seedDir x0 u)))
      (TaylorRing.smul (constSer (2 * b))
        (TaylorRing.smul (seedDir x0 u) (seedDir y0 v))))
    (TaylorRing.smul (constSer c)
      (TaylorRing.smul (seedDir y0 v) (seedDir y0 v)))

def secondDeriv (s : TaylorRing.Ser3) : Int := 2 * s.2.2

def hessDiag1 (a _b _c : Int) : Int := 2 * a

def hessDiag2 (_a _b c : Int) : Int := 2 * c

def hessOffDiag (_a b _c : Int) : Int := 2 * b

theorem quad_eval_c0 (a b c x0 y0 u v : Int) :
    (quadEvalSer a b c x0 y0 u v).1 =
      a * x0 * x0 + 2 * b * x0 * y0 + c * y0 * y0 := by
  simp only [quadEvalSer, constSer, seedDir, TaylorRing.sadd, TaylorRing.smul,
    Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_zero, Int.add_zero, Int.zero_add]

theorem quad_eval_c1 (a b c x0 y0 u v : Int) :
    (quadEvalSer a b c x0 y0 u v).2.1 =
      2 * a * x0 * u + 2 * b * (x0 * v + y0 * u) + 2 * c * y0 * v := by
  simp only [quadEvalSer, constSer, seedDir, TaylorRing.sadd, TaylorRing.smul,
    Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_zero, Int.add_zero, Int.zero_add]
  have hswap : ∀ p q r : Int, p * (q * (r * 2)) = 2 * (p * (q * r)) := by
    intro p q r
    calc p * (q * (r * 2)) = p * ((q * r) * 2) :=
          congrArg (fun z => p * z) (Int.mul_assoc q r 2).symm
      _ = (p * (q * r)) * 2 := (Int.mul_assoc p (q * r) 2).symm
      _ = 2 * (p * (q * r)) := Int.mul_comm _ _
  rw [hswap a x0 u, hswap c y0 v]
  omega

theorem quad_eval_c2 (a b c x0 y0 u v : Int) :
    (quadEvalSer a b c x0 y0 u v).2.2 = quadDirC2 a b c u v := by
  simp only [quadEvalSer, constSer, seedDir, TaylorRing.sadd, TaylorRing.smul,
    quadDirC2, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_zero, Int.add_zero, Int.zero_add]

theorem quad_eval_second_deriv (a b c x0 y0 u v : Int) :
    secondDeriv (quadEvalSer a b c x0 y0 u v) = dirD2 a b c u v := by
  simp only [secondDeriv, dirD2, quad_eval_c2]

theorem dirD2_e1 (a b c : Int) :
    dirD2 a b c 1 0 = hessDiag1 a b c := by
  simp only [dirD2, quadDirC2, hessDiag1]
  omega

theorem dirD2_e2 (a b c : Int) :
    dirD2 a b c 0 1 = hessDiag2 a b c := by
  simp only [dirD2, quadDirC2, hessDiag2]
  omega

theorem hessian_polarization_q (a b c : Int) :
    2 * hessOffDiag a b c =
      dirD2 a b c 1 1 - dirD2 a b c 1 0 - dirD2 a b c 0 1 := by
  simp only [dirD2, quadDirC2, hessOffDiag, Int.sub_eq_add_neg, Int.mul_add]
  omega

theorem hessian_polarization_series (a b c x0 y0 : Int) :
    2 * hessOffDiag a b c =
      secondDeriv (quadEvalSer a b c x0 y0 1 1) -
        secondDeriv (quadEvalSer a b c x0 y0 1 0) -
        secondDeriv (quadEvalSer a b c x0 y0 0 1) := by
  rw [quad_eval_second_deriv, quad_eval_second_deriv, quad_eval_second_deriv]
  exact hessian_polarization_q a b c

theorem quadDirC2_swap (a b c u v : Int) :
    quadDirC2 c b a v u = quadDirC2 a b c u v := by
  simp only [quadDirC2, Int.mul_comm, Int.mul_left_comm]
  omega

theorem nonvacuity_guw_hessian :
    (dirD2 3 5 7 1 0 = 6 ∧ dirD2 3 5 7 0 1 = 14 ∧ dirD2 3 5 7 1 1 = 40) ∧
    (2 * hessOffDiag 3 5 7 = dirD2 3 5 7 1 1 - dirD2 3 5 7 1 0 - dirD2 3 5 7 0 1) ∧
    secondDeriv (quadEvalSer 3 5 7 2 3 1 1) = 40 ∧
    (quadEvalSer 3 5 7 2 3 1 1).1 = 3 * 2 * 2 + 2 * 5 * 2 * 3 + 7 * 3 * 3 := by
  decide

end TaylorAD.GuwHessian
