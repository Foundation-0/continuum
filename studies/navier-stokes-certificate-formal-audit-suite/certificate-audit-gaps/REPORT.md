# Certificate Audit Gap Closure

## What this proves

Standalone Lean 4.37.1 formalisation (`import Init` only, zero Mathlib, zero
`sorry`, zero custom axioms). Closes three primary unformalised trust gaps in
the upstream `navier-stokes-certificate-audit` repository:

(A) cuBLAS P4 Strassen-Free Closure: algorithm-agnostic a-posteriori residual
enclosure, exact `Checked` / `CheckedSigned` bridge, ball-input and bilinear-form
perturbation transfer, Ozaki / split-mantissa exact-integer and CRT accumulation
closure, and explicit 2x2 Strassen + complex-3M adversarial counterexamples.

(B) N27 65,536-Row Pass Bound and Inductive Block-Elimination / Tree
Schur-Complement Soundness: unconditional 65,536-row clamp eliminating OOB
`row_exp` reads, H200 unclamped overflow witness, exact Schur-complement
quadratic-form identity, row-sum perturbation inequality, pivot-invertibility
margin guard, and m-front inductive tree elimination telescoping.

(C) Zimmermann Adversarial ULP Gate: exact Muller ULP-to-relative-error and
computable ball-radius conversion, pair-arithmetic runtime reference gate,
kernel-verified budget clearance for all 9 active CUDA fp64 elementary functions,
and formal rejection guards for finite glibc 2.44 `sinh` and CUDA fp64 Bessel
errors.

(D) Interlocking Master Theorem (`end_to_end_audit_gap_closure`).

## Honesty boundary

We prove unconditional algebraic, rational, and enclosure theorems. We audit
upstream Lean and certificate structure. We do not prove 3D Navier-Stokes
blow-up independently.

## Verification

```
lean -o AuditGapClosure.olean AuditGapClosure.lean
leanchecker --fresh AuditGapClosure
python3 -I -B verify_audit_gap_closure.py
python3 -I -B verify_audit_gap_closure_independent.py
```

Both Lean checks return RC=0 with zero warnings. Both Python verifiers return
RC=0 across all three R4 modes.
