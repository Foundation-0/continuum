# Resolution horizon equilibrium study

This study gives exact finite and scalar results for a reversible cascade. It includes proofs, an adversarial audit and two arithmetic verifiers for readers checking the claims.

## Contents

- `NS_EQUILIBRIUM_RESOLUTION_HORIZON_MONOGRAPH.md` states and proves the main results.

- `RECURSIVE_WHY_PEEL_NS_EQUILIBRIUM.md` tests the hypotheses behind each result.

- `NS_EQUILIBRIUM_ADVERSARIAL_AUDIT.md` reconstructs the arithmetic independently.

- `NS_EQUILIBRIUM_RECEIPT.md` records the evidence and its limits.

- `ResolutionHorizonEquilibrium.lean` contains the formal source for rational and discrete claims.

- The two verifier scripts check exact arithmetic and the integrity of that source.


## Verification

Run these commands from this directory:

```sh
sha256sum -c SHA256SUMS.txt
for script in verify_ns_equilibrium_monograph.py verify_ns_equilibrium_monograph_independent.py
do
  python3 -I -B "$script"
  python3 -I -O -B "$script"
  python3 -I -B -W error "$script"
done
```

Each verifier needs only its own file and the adjacent Lean source. For each verifier, the three modes must exit zero, produce identical standard output, write nothing to standard error and create no bytecode cache.

`ResolutionHorizonEquilibrium.lean` is preserved byte for byte with status `uncompiled_source`. No project build or kernel check was run for this shipment. Continuous, spectral, symbolic and physical arguments remain in the written proofs and arithmetic checks.

The results do not settle global regularity or singularity formation for the three-dimensional Navier-Stokes equations. The charge per unresolved bit is a specified modelling rule, not a consequence of a fluid equation.
