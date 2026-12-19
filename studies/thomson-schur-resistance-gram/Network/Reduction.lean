import Network.Energy
namespace Network
open Expr
def vars : List Int → Vec
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, i+1 => vars xs i

def form (a b d u v : Int) := u*(a*u+b*v)+v*(b*u+d*v)

-- p and q are the two entries of the transposed coupling applied to x.
set_option maxHeartbeats 3000000 in
theorem completion (A a b d p q u v : Int) :
    (a*d-b*b)*(A+2*(p*u+q*v)+form a b d u v) =
    (a*d-b*b)*A - form d (-b) a p q +
      form d (-b) a (a*u+b*v+p) (b*u+d*v+q) := by
  have neg : -b = (-1)*b := by rw [ineg_mul, ione_mul]
  rw [neg]
  let f := fun a b d u v : Expr => u*(a*u+b*v)+v*(b*u+d*v)
  let z := vars [A,a,b,d,p,q,u,v]
  let D := x 1*x 3-x 2*x 2
  have h := identity z
    (D*(x 0+2*(x 4*x 6+x 5*x 7)+f (x 1) (x 2) (x 3) (x 6) (x 7)))
    (D*x 0 - f (x 3) (k (-1)*x 2) (x 1) (x 4) (x 5) +
      f (x 3) (k (-1)*x 2) (x 1) (x 1*x 6+x 2*x 7+x 4) (x 2*x 6+x 3*x 7+x 5)) (by decide +kernel)
  exact h

theorem schur (h j l r s t w a b d X Y u v : Int) :
    let A := form h j l X Y
    let p := r*X+t*Y
    let q := s*X+w*Y
    (a*d-b*b)*(A+2*(p*u+q*v)+form a b d u v) =
      (a*d-b*b)*A - form d (-b) a p q +
      form d (-b) a (a*u+b*v+p) (b*u+d*v+q) :=
  completion _ _ _ _ _ _ _ _

-- Two oriented triangles sharing the diagonal 02.
def bridgeR (a b c d e : Int) :=
  vars [b*c*d*e,a*c*d*e,a*b*d*e,a*b*c*e,a*b*c*d]

def bridgeI (a b c d e u v w z : Int) :=
  vars [a*(u-v),b*(v-w),c*(w-z),d*(z-u),e*(u-w)]

def circulation (p q : Int) := vars [p,p,q,q,q-p]

theorem wheatstone (a b c d e u v w z p q : Int) :
    let r := bridgeR a b c d e
    let i := bridgeI a b c d e u v w z
    let δ := circulation p q
    energy 5 r (vecAdd i δ) = energy 5 r i + energy 5 r δ := by
  apply expandEnergy
  exact identity (vars [a,b,c,d,e,u,v,w,z,p,q])
    (0 + x 1*x 2*x 3*x 4*(x 0*(x 5-x 6))*x 9
       + x 0*x 2*x 3*x 4*(x 1*(x 6-x 7))*x 9
       + x 0*x 1*x 3*x 4*(x 2*(x 7-x 8))*x 10
       + x 0*x 1*x 2*x 4*(x 3*(x 8-x 5))*x 10
       + x 0*x 1*x 2*x 3*(x 4*(x 5-x 7))*(x 10-x 9)) 0 rfl

-- Unit injection across the first edge splits between that edge and the series path.
def tree3 (a b c : Int) := a*b+b*c+c*a
def tree4 (a b c d : Int) := a*b*c+b*c*d+c*d*a+d*a*b

theorem triangleDrop (a b c : Int) :
    a*(b+c)+b*c = tree3 a b c ∧ b*c = c*b := by
  exact ⟨identity (vars [a,b,c]) (x 0*(x 1+x 2)+x 1*x 2)
    (x 0*x 1+x 1*x 2+x 2*x 0) rfl, imul_comm _ _⟩

theorem squareDrop (a b c d : Int) :
    a*tree3 b c d+b*c*d = tree4 a b c d ∧ b*(c*d) = c*(d*b) ∧ c*(d*b) = d*(b*c) := by
  let z := vars [a,b,c,d]
  exact ⟨identity z (x 0*(x 1*x 2+x 2*x 3+x 3*x 1)+x 1*x 2*x 3)
    (x 0*x 1*x 2+x 1*x 2*x 3+x 2*x 3*x 0+x 3*x 0*x 1) rfl,
    identity z (x 1*(x 2*x 3)) (x 2*(x 3*x 1)) rfl,
    identity z (x 2*(x 3*x 1)) (x 3*(x 1*x 2)) rfl⟩

theorem fosterTriangle (a b c : Int) :
    a*(b+c)+b*(c+a)+c*(a+b) = 2*tree3 a b c :=
  identity (vars [a,b,c]) (x 0*(x 1+x 2)+x 1*(x 2+x 0)+x 2*(x 0+x 1))
    (2*(x 0*x 1+x 1*x 2+x 2*x 0)) (by decide +kernel)

theorem fosterSquare (a b c d : Int) :
    a*tree3 b c d+b*tree3 c d a+c*tree3 d a b+d*tree3 a b c = 3*tree4 a b c d := by
  let f := fun a b c : Expr => a*b+b*c+c*a
  exact identity (vars [a,b,c,d])
    (x 0*f (x 1) (x 2) (x 3)+x 1*f (x 2) (x 3) (x 0)+
     x 2*f (x 3) (x 0) (x 1)+x 3*f (x 0) (x 1) (x 2))
    (3*(x 0*x 1*x 2+x 1*x 2*x 3+x 2*x 3*x 0+x 3*x 0*x 1)) (by decide +kernel)
end Network
