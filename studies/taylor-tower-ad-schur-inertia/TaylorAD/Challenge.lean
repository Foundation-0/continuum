/-
TaylorAD Challenge specification module (pure Init).
Problem-statement specifications isolated from solution proofs.
Every spec is an implication from its hypotheses to a conclusion that does
not repeat them; the bridges in VerifyAxioms.lean discharge each spec.
The full exported-theorem statement pin lives in comparator.json
(theorem_statements), re-extracted and checked by the verifier.
-/

namespace TaylorAD.Challenge

def quadDirC2Spec (a b c u v : Int) : Int :=
  a * (u * u) + (b * (u * v) + b * (u * v)) + c * (v * v)

def polarizationSpec (a b c : Int) : Prop :=
  2 * (2 * b) =
    2 * quadDirC2Spec a b c 1 1 - 2 * quadDirC2Spec a b c 1 0 -
      2 * quadDirC2Spec a b c 0 1

def quadForm2Spec (a b c x1 x2 : Int) : Int :=
  a * (x1 * x1) + (b * (x1 * x2) + b * (x1 * x2)) + c * (x2 * x2)

def schur2Spec (a b c : Int) : Prop :=
  (0 < a ∧ 0 ≤ a * c - b * b) →
    ∀ x1 x2 : Int, 0 ≤ quadForm2Spec a b c x1 x2

def recipClearedSpec (w0 w1 w2 : Int) : Prop :=
  w0 ≠ 0 →
    w0 * (w1 * w1 - w0 * w2) + w1 * (-(w0 * w1)) + w2 * (w0 * w0) = 0 ∧
    w0 * (-(w0 * w1)) + w1 * (w0 * w0) = 0

def epochNeverIssuedSpec (issued : List Nat) (next : Nat) : Prop :=
  (∀ e : Nat, e ∈ issued → e < next) → next ∉ issued

def hessianSchurSpec (a b c : Int) : Prop :=
  (0 < a ∧ 0 ≤ a * c - b * b) →
    ∀ x y : Int, 0 ≤ 2 * quadDirC2Spec a b c x y

def hessianSchurObstructionSpec (a b c : Int) : Prop :=
  (0 < a ∧ a * c - b * b < 0) →
    2 * quadDirC2Spec a b c (-b) a < 0

end TaylorAD.Challenge
