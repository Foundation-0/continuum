# DSS Fractional Criticality Engine

## What this proves

This file proves ordered-field algebra and abstract normed-group recursions.
It does not define the Navier-Stokes equations, and it does not prove blow-up,
existence of a profile, or global regularity. `K` is any linearly ordered field,
so every generic theorem can be used at the reals.

Part A: scaling exponents and the energy wall at alpha = 5/4.
Part B: stable/unstable closure, trapping, certificate absorption, free-unknown
elimination.
Part C: transfer criterion for PDE families.

## Honesty boundary

We prove unconditional algebraic and rational theorems about scaling exponents
and energy walls. We do not prove 3D Navier-Stokes blow-up independently.

## Verification

```
lean -o DSSFractionalCriticalityEngine.olean DSSFractionalCriticalityEngine.lean
leanchecker --fresh DSSFractionalCriticalityEngine
python3 -I -B verify_dss_criticality.py
python3 -I -B verify_dss_criticality_independent.py
```

Both Lean checks return RC=0 with zero warnings. Both Python verifiers return
RC=0 with byte-identical output across all three R4 modes.
