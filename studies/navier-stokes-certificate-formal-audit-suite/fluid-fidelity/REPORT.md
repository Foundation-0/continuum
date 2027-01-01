# Fluid Blow-Up Fidelity Bridge

## What this proves

Standalone Lean 4.37.1 formalisation (`import Init` only, zero Mathlib, zero
`sorry`, zero custom axioms) motivated by `tristanbuckmaster/fluid_lean` and
`tristanbuckmaster/navier-stokes`; source correspondences are unverified:

Part 1: Exact Rational Layer `Q` (pure `Init`, zero floats, zero custom axioms).

Part 2: Euler / Boussinesq / Classical and Fractional Navier-Stokes Self-Similar
Blow-Up Structural Comparison Theorem. Inviscid 2-parameter scaling freedom vs
viscous parabolic locking (`alpha = 1`) and fractional NS locking
(`alpha = 2s - 1`, `s = 501/500` gives `alpha = 251/250`).

Continuous self-similar vs rotating discretely self-similar (DSS) dichotomy,
twist period-doubling (`m = 2`), and nonsteadiness given an assumed Liouville obstruction; the obstruction itself is not proved. Integer 3×3 tensor antisymmetric cancellation and unboundedness of an assumed positive doubling sequence. No actual PDE staircase or divergence is established.

Part 3: `small_third` (`epsilon <= 1`) Guard Theorem. Exact algebraic identity
`LHS_quad - LHS_lin = 8 * P_half * c_act * eps * (eps - 1)`. Guard sufficiency
(`0 <= eps <= 1` implies linear implies quadratic). Sharp counterexample at
`eps = 2 > 1`. Automatic Appendix B closure.

Part 4: Pin-Value Reparametrization (`target`/`targetGap` <-> `l_bar`) Exact
Equivalence Theorem, Appendix B `target_eq` <-> `targetGap = 0`, and continuity
transfer.

Part 5: Vanishing-Harmonic `modelLabels` Filter Losslessness Theorem.

Part 6: Master Combined Fidelity Bridge Theorem + axiom audit.

## Honesty boundary

We prove stand-alone algebraic identities and conditional statements; the upstream code and data are not audited by these verifiers. We do not prove 3D Navier-Stokes
blow-up independently and do not replay the 1.36 TB H200 dataset locally.

## Verification

```
lean -o FluidBlowupFidelityBridge.olean FluidBlowupFidelityBridge.lean
leanchecker --fresh FluidBlowupFidelityBridge
python3 -I -B verify_fluid_fidelity.py
python3 -I -B verify_fluid_fidelity_independent.py
```

Both Lean checks return RC=0 with zero warnings. Both Python verifiers return
RC=0 across all three R4 modes.
