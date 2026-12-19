import Exterior.Frame
namespace Exterior
open Expr
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- Columns are vectors. Laplace expansion on the first two columns
-- pairs their exterior coordinates with complementary coordinates.
abbrev Column (R : Type) := Nat → R
def wedge {R : Type} [Mul R] [Sub R] (a b : Column R) (i j : Nat) :=
  a i * b j - a j * b i

def quad {R : Type} [Add R] [Mul R] [Sub R] (a b c d e f : R) :=
  a*f - b*e + c*d

def pairing {R : Type} [Add R] [Mul R] [Sub R] (p q : Nat → Nat → R) :=
  p 0 1 * q 2 3 - p 0 2 * q 1 3 + p 0 3 * q 1 2 +
  p 1 2 * q 0 3 - p 1 3 * q 0 2 + p 2 3 * q 0 1

def det4 {R : Type} [Add R] [Mul R] [Sub R] (a b c d : Column R) :=
  pairing (wedge a b) (wedge c d)

def four {R : Type} (a b c d : R) : Column R
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def pf {R : Type} [Add R] [Mul R] [Sub R] (p : Nat → Nat → R) :=
  quad (p 0 1) (p 0 2) (p 0 3) (p 1 2) (p 1 3) (p 2 3)

theorem grassmann_plucker_3term_gr24 (a b : Vec) : pf (wedge a b) = 0 := by
  exact identity (vars [a 0,a 1,a 2,a 3,b 0,b 1,b 2,b 3])
    (pf (wedge (four (x 0) (x 1) (x 2) (x 3)) (four (x 4) (x 5) (x 6) (x 7))))
    0 (by decide +kernel)

def skewDet {R : Type} [Add R] [Mul R] [Sub R] [OfNat R 0] (a b c d e f : R) :=
  det4 (four 0 (0-a) (0-b) (0-c)) (four a 0 (0-d) (0-e))
       (four b d 0 (0-f)) (four c e f 0)

theorem pfaffian_sq_eq_det_4x4 (a b c d e f : Int) :
    skewDet a b c d e f = quad a b c d e f * quad a b c d e f := by
  let q := quad (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  exact identity (vars [a,b,c,d,e,f])
    (skewDet (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) (q*q) (by decide +kernel)

theorem pfaffian_sq_eq_det_2x2 (a : Int) :
    wedge (four 0 (0-a) 0 0) (four a 0 0 0) 0 1 = a*a := by
  exact identity (vars [a]) (0*0-(0-x 0)*x 0) (x 0*x 0) (by decide +kernel)

theorem obstruction : quad (1:Int) 0 0 0 0 1 ≠ 0 := by decide +kernel

def compound {R : Type} [Add R] [Mul R] [Sub R] (p : Nat → Nat → R)
    (a b c d : Column R) :=
  let m := fun u v => pairing p (wedge u v)
  quad (m a b) (m a c) (m a d) (m b c) (m b d) (m c d)

def block (n : Nat) := four (x n) (x (n+1)) (x (n+2)) (x (n+3))

def coords {R : Type} (a b c d e f : R) : Nat → Nat → R
  | 0, 1 => a
  | 0, 2 => b
  | 0, _ => c
  | 1, 2 => d
  | 1, _ => e
  | _, _ => f

theorem compound_pf (p : Mat) (a b c d : Vec) :
    compound p a b c d = pf p * det4 a b c d := by
  let P := coords (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  exact identity (vars [p 0 1,p 0 2,p 0 3,p 1 2,p 1 3,p 2 3,
    a 0,a 1,a 2,a 3,b 0,b 1,b 2,b 3,c 0,c 1,c 2,c 3,d 0,d 1,d 2,d 3])
    (compound P (block 6) (block 10) (block 14) (block 18))
    (pf P * det4 (block 6) (block 10) (block 14) (block 18)) (by decide +kernel)

theorem grassmann_plucker_3term_gr47 (u v a b c d : Vec) :
    quad (det4 u v a b) (det4 u v a c) (det4 u v a d)
      (det4 u v b c) (det4 u v b d) (det4 u v c d) = 0 := by
  change compound (wedge u v) a b c d = 0
  rw [compound_pf, grassmann_plucker_3term_gr24, izero_mul]
end Exterior
