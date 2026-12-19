import Exterior.Minors
namespace Exterior
open Expr

def top (a b : Int) := four 1 0 a b
def bottom (c d : Int) := four 0 1 c d
def left (a c : Int) := four (0-a) (0-c) 1 0
def right (b d : Int) := four (0-b) (0-d) 0 1

theorem gale_orthogonal (a b c d : Int) :
    dot 4 (top a b) (left a c) = 0 ∧ dot 4 (top a b) (right b d) = 0 ∧
    dot 4 (bottom c d) (left a c) = 0 ∧ dot 4 (bottom c d) (right b d) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact identity (vars [a,b,c,d])
      (0 + 1*(0-(x 0)) + 0*(0-(x 2)) + (x 0)*1 + (x 1)*0) (0) (by decide +kernel)
  · exact identity (vars [a,b,c,d])
      (0 + 1*(0-(x 1)) + 0*(0-(x 3)) + (x 0)*0 + (x 1)*1) (0) (by decide +kernel)
  · exact identity (vars [a,b,c,d])
      (0 + 0*(0-(x 0)) + 1*(0-(x 2)) + (x 2)*1 + (x 3)*0) (0) (by decide +kernel)
  · exact identity (vars [a,b,c,d])
      (0 + 0*(0-(x 1)) + 1*(0-(x 3)) + (x 2)*0 + (x 3)*1) (0) (by decide +kernel)

theorem gale_dual_identity (a b c d : Int) :
    let p := wedge (top a b) (bottom c d)
    let q := wedge (left a c) (right b d)
    p 2 3 = q 0 1 ∧ p 1 3 = 0 - q 0 2 ∧ p 1 2 = q 0 3 ∧
    p 0 3 = q 1 2 ∧ p 0 2 = 0 - q 1 3 ∧ p 0 1 = q 2 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact identity (vars [a,b,c,d])
      ((x 0)*(x 3) - (x 1)*(x 2)) ((0-(x 0))*(0-(x 3)) - (0-(x 2))*(0-(x 1))) (by decide +kernel)
  · exact identity (vars [a,b,c,d])
      (0*(x 3) - (x 1)*1) (0-((0-(x 0))*0 - 1*(0-(x 1)))) (by decide +kernel)
  · exact identity (vars [a,b,c,d])
      (0*(x 2) - (x 0)*1) ((0-(x 0))*1 - 0*(0-(x 1))) (by decide +kernel)
  · exact identity (vars [a,b,c,d])
      (1*(x 3) - (x 1)*0) ((0-(x 2))*0 - 1*(0-(x 3))) (by decide +kernel)
  · exact identity (vars [a,b,c,d])
      (1*(x 2) - (x 0)*0) (0-((0-(x 2))*1 - 0*(0-(x 3)))) (by decide +kernel)
  · exact identity (vars [a,b,c,d])
      (1*1 - 0*0) (1*1 - 0*0) (by decide +kernel)

def ordered (p : Mat) :=
  0 ≤ p 0 1 ∧ 0 ≤ p 0 2 ∧ 0 ≤ p 0 3 ∧ 0 ≤ p 1 2 ∧ 0 ≤ p 1 3 ∧ 0 ≤ p 2 3

def orient (v : Vec) := four (0-v 0) (v 2) (0-v 1) (v 3)
def alternate (v : Vec) := four (v 0) (0-v 1) (v 2) (0-v 3)

-- Swap the middle columns, orient the kernel, then alternate signs.
theorem signed_permutation_ordering (a b c d : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ordered (wedge (orient (left a c)) (orient (right (0-b) d))) ∧
    ordered (wedge (alternate (orient (top a (0-b)))) (alternate (orient (bottom c d)))) := by
  have h1 : (0:Int) ≤ 1 := by decide +kernel
  have hdet : 0 ≤ a*d + b*c := by
    have z := iadd_le_iadd_af (imul_nonneg_af ha hd) (imul_nonneg_af hb hc)
    rw [iadd_zero] at z
    exact z
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have e : (0-(0-a))*0 - 1*(0-(0-(0-b))) = b :=
      identity (vars [a,b,c,d])
        ((0-(0-(x 0)))*0 - 1*(0-(0-(0-(x 1))))) ((x 1)) (by decide +kernel)
    rw [← e] at hb
    exact hb
  · have e : (0-(0-a))*(0-(0-d)) - (0-(0-c))*(0-(0-(0-b))) = a*d+b*c :=
      identity (vars [a,b,c,d])
        ((0-(0-(x 0)))*(0-(0-(x 3))) - (0-(0-(x 2)))*(0-(0-(0-(x 1))))) ((x 0)*(x 3)+(x 1)*(x 2)) (by decide +kernel)
    rw [← e] at hdet
    exact hdet
  · have e : (0-(0-a))*1 - 0*(0-(0-(0-b))) = a :=
      identity (vars [a,b,c,d])
        ((0-(0-(x 0)))*1 - 0*(0-(0-(0-(x 1))))) ((x 0)) (by decide +kernel)
    rw [← e] at ha
    exact ha
  · have e : 1*(0-(0-d)) - (0-(0-c))*0 = d :=
      identity (vars [a,b,c,d])
        (1*(0-(0-(x 3))) - (0-(0-(x 2)))*0) ((x 3)) (by decide +kernel)
    rw [← e] at hd
    exact hd
  · have e : 1*1 - 0*0 = (1:Int) :=
      identity (vars [a,b,c,d])
        (1*1 - 0*0) (1) (by decide +kernel)
    rw [← e] at h1
    exact h1
  · have e : (0-(0-c))*1 - 0*(0-(0-d)) = c :=
      identity (vars [a,b,c,d])
        ((0-(0-(x 2)))*1 - 0*(0-(0-(x 3)))) ((x 2)) (by decide +kernel)
    rw [← e] at hc
    exact hc
  · have e : (0-1)*(0-c) - (0-a)*(0-0) = c :=
      identity (vars [a,b,c,d])
        ((0-1)*(0-(x 2)) - (0-(x 0))*(0-0)) ((x 2)) (by decide +kernel)
    rw [← e] at hc
    exact hc
  · have e : (0-1)*(0-1) - (0-0)*(0-0) = (1:Int) :=
      identity (vars [a,b,c,d])
        ((0-1)*(0-1) - (0-0)*(0-0)) (1) (by decide +kernel)
    rw [← e] at h1
    exact h1
  · have e : (0-1)*(0-d) - (0-(0-b))*(0-0) = d :=
      identity (vars [a,b,c,d])
        ((0-1)*(0-(x 3)) - (0-(0-(x 1)))*(0-0)) ((x 3)) (by decide +kernel)
    rw [← e] at hd
    exact hd
  · have e : (0-a)*(0-1) - (0-0)*(0-c) = a :=
      identity (vars [a,b,c,d])
        ((0-(x 0))*(0-1) - (0-0)*(0-(x 2))) ((x 0)) (by decide +kernel)
    rw [← e] at ha
    exact ha
  · have e : (0-a)*(0-d) - (0-(0-b))*(0-c) = a*d+b*c :=
      identity (vars [a,b,c,d])
        ((0-(x 0))*(0-(x 3)) - (0-(0-(x 1)))*(0-(x 2))) ((x 0)*(x 3)+(x 1)*(x 2)) (by decide +kernel)
    rw [← e] at hdet
    exact hdet
  · have e : (0-0)*(0-d) - (0-(0-b))*(0-1) = b :=
      identity (vars [a,b,c,d])
        ((0-0)*(0-(x 3)) - (0-(0-(x 1)))*(0-1)) ((x 1)) (by decide +kernel)
    rw [← e] at hb
    exact hb

-- The three inputs already include the alternating signs of the relation.
theorem exclude_sign_forcing (a b c : Int) (h : a+b+c = 0) :
    (1 ≤ a → 1 ≤ b → 1 ≤ -c) ∧ (1 ≤ -a → 1 ≤ -b → 1 ≤ c) := by
  have e : a+b = -c := by
    rw [← iadd_zero (a+b), ← iadd_neg_right c, ← iadd_assoc, h, izero_add]
  constructor
  · intro ha hb
    rw [← e]
    exact ile_trans_af (show (1:Int) ≤ 1+1 by decide +kernel) (iadd_le_iadd_af ha hb)
  · intro ha hb
    have k := iadd_le_iadd_af ha hb
    rw [← ineg_add, e, ineg_neg] at k
    exact ile_trans_af (show (1:Int) ≤ 1+1 by decide +kernel) k
end Exterior
