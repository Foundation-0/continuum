import Network.Reduction
import Network.Benchmarks
namespace Network
open Expr

def area (a b c : Int) := 4*a*b-(a+b-c)*(a+b-c)

-- Radical-free comparison sqrt(c) ≤ sqrt(a) + sqrt(b).
def rootBound (a b c : Int) :=
  c ≤ a+b ∨ (a+b-c)*(a+b-c) ≤ 4*a*b

theorem diffNonneg {a b : Int} (h : a ≤ b) : 0 ≤ b-a := by
  have k := iadd_le_iadd_af h (ile_refl_af (-a))
  rw [iadd_neg_right] at k
  exact k

theorem rotateArea (a b c : Int) : area a b c = area b c a := by
  let f := fun a b c : Expr => 4*a*b-(a+b-c)*(a+b-c)
  exact identity (vars [a,b,c]) (f (x 0) (x 1) (x 2)) (f (x 1) (x 2) (x 0)) (by decide +kernel)

theorem triangle (a b c : Int) (hb : 0 ≤ b) :
    0 ≤ area a b c ↔ rootBound a b c ∧ rootBound b c a ∧ rootBound c a b := by
  constructor
  · intro h
    have k := h
    rw [rotateArea] at k
    have l := k
    rw [rotateArea] at l
    exact ⟨Or.inr (ile_of_sub_nonneg h), Or.inr (ile_of_sub_nonneg k),
      Or.inr (ile_of_sub_nonneg l)⟩
  · rintro ⟨h | h, k | k, l | l⟩
    · have e : area a b c = (c+a-b)*(2*b)+(a+b-c)*(b+c-a) := by
        let u := x 0
        let v := x 1
        let w := x 2
        exact identity (vars [a,b,c]) (4*u*v-(u+v-w)*(u+v-w))
          ((w+u-v)*(2*v)+(u+v-w)*(v+w-u)) (by decide +kernel)
      rw [e]
      exact iadd_le_iadd_af (imul_nonneg_af (diffNonneg l)
        (imul_nonneg_af (by decide +kernel : (0:Int) ≤ 2) hb))
        (imul_nonneg_af (diffNonneg h) (diffNonneg k))
    all_goals first
      | exact diffNonneg h
      | rw [rotateArea]; exact diffNonneg k
      | rw [rotateArea, rotateArea b]; exact diffNonneg l

theorem rawCounterexample : area 1 1 4 = 0 ∧ ¬ (4:Int) ≤ 1+1 := by decide +kernel

theorem triangleGram (n : Nat) (u v : Vec) :
    0 ≤ area (normSq n u) (normSq n v) (normSq n (vecSub u v)) := by
  have h : normSq n (vecSub u v) = normSq n u + normSq n v - 2*dot n u v := by
    unfold normSq
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm n v u]
    exact identity (vars [dot n u u,dot n v v,dot n u v])
      (x 0-x 2-(x 2-x 1)) (x 0+x 1-2*x 2) (by decide +kernel)
  have e (a b p : Int) : area a b (a+b-2*p) = 4*(a*b-p*p) :=
    identity (vars [a,b,p])
      (4*x 0*x 1-(x 0+x 1-(x 0+x 1-2*x 2))*(x 0+x 1-(x 0+x 1-2*x 2)))
      (4*(x 0*x 1-x 2*x 2)) (by decide +kernel)
  rw [h, e]
  exact imul_nonneg_af (by decide +kernel) (gramDet2_nonneg n u v)

theorem threePoints (n : Nat) (p q r : Vec) :
    0 ≤ area (normSq n (vecSub q p)) (normSq n (vecSub r p)) (normSq n (vecSub q r)) := by
  have e : normSq n (vecSub q r) = normSq n (vecSub (vecSub q p) (vecSub r p)) := by
    apply finSum_ext
    intro i _
    have h : q i - r i = q i - p i - (r i - p i) :=
      identity (vars [q i,r i,p i]) (x 0-x 1) (x 0-x 2-(x 1-x 2)) (by decide +kernel)
    exact congrArg (fun t => t*t) h
  rw [e]
  exact triangleGram _ _ _

-- Quadratic form of the two differences from the first point.
def diffPSD (a b c : Int) :=
  ∀ u v : Int, 0 ≤ a*u*u+(a+b-c)*u*v+b*v*v

theorem psdArea (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : diffPSD a b c) :
    0 ≤ area a b c := by
  rcases int_zero_or_pos_of_nonneg ha with ea | pa
  · rcases int_zero_or_pos_of_nonneg hb with eb | pb
    · subst a; subst b
      have l := h 1 1
      have r := h 1 (-1)
      rw [izero_mul, izero_mul, izero_add, imul_one, imul_one, iadd_zero] at l
      rw [izero_mul, izero_mul, izero_add, imul_one, imul_neg, imul_one, izero_mul, izero_mul, iadd_zero] at r
      have z := (int_eq_zero_of_add_nonneg l r (iadd_neg_right _)).1
      unfold area
      rw [z, imul_zero, imul_zero, isub_self]
      exact ile_refl_af _
    · apply int_nonneg_of_mul_pos_left pb
      have e : b*area a b c = a*(2*b)*(2*b)+(a+b-c)*(2*b)*(c-(a+b))+b*(c-(a+b))*(c-(a+b)) := by
        let t := x 0+x 1-x 2
        let w := x 2-(x 0+x 1)
        exact identity (vars [a,b,c]) (x 1*(4*x 0*x 1-t*t))
          (x 0*(2*x 1)*(2*x 1)+t*(2*x 1)*w+x 1*w*w) (by decide +kernel)
      rw [e]; exact h _ _
  · apply int_nonneg_of_mul_pos_left pa
    have e : a*area a b c = a*(c-(a+b))*(c-(a+b))+(a+b-c)*(c-(a+b))*(2*a)+b*(2*a)*(2*a) := by
      let t := x 0+x 1-x 2
      let w := x 2-(x 0+x 1)
      exact identity (vars [a,b,c]) (x 0*(4*x 0*x 1-t*t))
        (x 0*w*w+t*w*(2*x 0)+x 1*(2*x 0)*(2*x 0)) (by decide +kernel)
    rw [e]; exact h _ _

def cmStar (a b c d e f : Int) := determinant 5 (entry
  [[0,1,1,1,1],[1,0,a,b,c],[1,a,0,d,e],[1,b,d,0,f],[1,c,e,f,0]])

theorem shortestPath : cmStar 1 1 1 4 4 4 = -32 ∧ (-32:Int) < 0 := by decide +kernel
theorem unitStar : cmStar 1 1 1 2 2 2 = 8 := by decide +kernel
theorem weightedStar : 3*cmStar 6 3 2 9 8 5 = 4*6*6*6 ∧ (0:Int) < 4 := by decide +kernel

-- The anchored doubled Gram matrix would have a negative value on (1,1,1).
def doubleGram (D : Mat) (i j : Nat) := D 0 (i+1)+D 0 (j+1)-D (i+1) (j+1)

def starSq := entry [[0,1,1,1],[1,0,4,4],[1,4,0,4],[1,4,4,0]]

theorem starObstruction :
    ¬ ∀ u : Vec, 0 ≤ dot 3 u (matVec 3 (doubleGram starSq) u) := by
  intro h
  exact (by decide +kernel : ¬ (0:Int) ≤ -6) (h (fun _ => 1))

def gram3 (a b c p q r u v w : Int) :=
  a*u*u+b*v*v+c*w*w+2*(p*u*v+q*u*w+r*v*w)

theorem gramMinor (a b c p q r : Int)
    (psd : ∀ u v w, 0 ≤ gram3 a b c p q r u v w) :
    0 ≤ area (a+b-2*p) (a+c-2*q) (b+c-2*r) := by
  have h : diffPSD (a+b-2*p) (a+c-2*q) (b+c-2*r) := by
    intro u v
    have e : (a+b-2*p)*u*u+((a+b-2*p)+(a+c-2*q)-(b+c-2*r))*u*v+(a+c-2*q)*v*v =
        gram3 a b c p q r (0-(u+v)) u v := by
      let A := x 0+x 1-2*x 3
      let B := x 0+x 2-2*x 4
      let C := x 1+x 2-2*x 5
      let w := 0-(x 6+x 7)
      exact identity (vars [a,b,c,p,q,r,u,v])
        (A*x 6*x 6+(A+B-C)*x 6*x 7+B*x 7*x 7)
        (x 0*w*w+x 1*x 6*x 6+x 2*x 7*x 7+2*(x 3*w*x 6+x 4*w*x 7+x 5*x 6*x 7))
        (by decide +kernel)
    rw [e]; exact psd _ _ _
  have ha := h 1 0
  have hb := h 0 1
  rw [imul_one, imul_one, imul_zero, iadd_zero, imul_zero, iadd_zero] at ha
  rw [imul_zero, imul_zero, izero_mul, iadd_zero, izero_add, imul_one, imul_one] at hb
  exact psdArea _ _ _ ha hb h

def starH : Rows := [[36,-6,-12,-18],[-6,6,0,0],[-12,0,12,0],[-18,0,0,18]]
def starV : Rows :=
  [[0,6,3,2,0,0,3,2,0,6,0,2,0,6,3,0],
   [0,0,3,2,6,0,9,8,0,0,0,2,0,0,3,0],
   [0,6,0,2,0,0,0,2,3,9,0,5,0,6,0,0],
   [0,6,3,0,0,0,3,0,0,6,0,0,2,8,5,0]]

theorem starResponse : boundaryTest 4 starH starV 36 = true ∧
    cmStar (potential 4 starV 0 1 0) (potential 4 starV 0 2 0) (potential 4 starV 0 3 0)
      (potential 4 starV 1 2 1) (potential 4 starV 1 3 1) (potential 4 starV 2 3 2) =
    cmStar 6 3 2 9 8 5 := by decide +kernel
end Network
