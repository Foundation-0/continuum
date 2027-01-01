import EntropicMadelung.Basic
import EntropicMadelung.Order
import EntropicMadelung.AuxiliaryAction
import EntropicMadelung.QuadraticInstability
import EntropicMadelung.RotatingHorizon
import EntropicMadelung.FiniteResolutionEquilibrium
import EntropicMadelung.RefinedDefect
import EntropicMadelung.Witness.Basic
import EntropicMadelung.Witness.Order
import EntropicMadelung.Witness.AuxiliaryAction
import EntropicMadelung.Witness.QuadraticInstability
import EntropicMadelung.Witness.RotatingHorizon
import EntropicMadelung.Witness.FiniteResolutionEquilibrium

/-!
# Finite and algebraic core of the entropic Madelung study

Everything here follows from `Init`. Statements over an ordered field hold for `Rat` as they stand, and for
the real numbers wherever those carry the `Lean.Grind` classes.
-/
