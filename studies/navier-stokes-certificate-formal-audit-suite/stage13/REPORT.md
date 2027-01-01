# Signed Elimination Certificate: Stage 13 Formalisation

## What this proves

This module formalises a signed elimination certificate over a linearly ordered
field. The slaved and free dimensions are `a` and `b`. A point consists of `z`
and `u`. The field can be `Rat`. Complex data must first be pulled back to real
coordinates with the appropriate multiplicities.

`LocalCheck` states the signed decomposition and residual enclosure. `Assembly`
states how inputs and outputs are wired. `Tree` also requires the negative-column
maps and coverage by positive gains. The principal conclusions are `signedBound`,
`nonpositiveIndex`, `shiftedIndex`, `deflate` and `coercive`.

## Honesty boundary

We prove unconditional algebraic and rational theorems about signed elimination
trees. We do not prove 3D Navier-Stokes blow-up independently. We do not replay
the 1.36 TB H200 dataset locally. The Python verifiers perform bounded verification
of the 80,670-file `alpha1/SHA256SUMS` manifest and `count/*.json` metadata only.

## Verification

```
lean -o Stage13EliminationCert.olean Stage13EliminationCert.lean
leanchecker --fresh Stage13EliminationCert
python3 -I -B verify_stage13_cert.py
python3 -I -B verify_stage13_independent.py
```

Both Lean checks return RC=0 with zero warnings. Both Python verifiers return
RC=0 with byte-identical output across `-I -B`, `-I -O -B`, and `-I -B -W error`.
