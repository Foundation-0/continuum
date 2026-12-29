# Entropic Madelung equilibrium: algebraic obstructions and finite-resolution identities

This folder holds a standalone analysis of the entropic Madelung action discussed in #101 and #102. It is a work-in-progress draft for collaboration, with exact symbolic checks and a Lean 4 specification.

## Scope of this draft

The repaired auxiliary action yields all four field equations and an exact vacuum branch containing Kerr. Three algebraic obstructions block the claim that the logarithm wall removes rotating inner horizons: a leftover trace term in the printed action, the Lorentzian domain of the matrix logarithm, and the odd-order horizon root condition.

The finite-resolution part proves exact entropy, memory, gradient-flow and winding identities. It separates what equilibrium determines from what needs an initial condition, a skew operator or an integrality condition.

## Verification receipts

`verify_entropic_madelung.py` uses SymPy 1.14.0 and exact rational arithmetic, with no floating point and no bare asserts. It passes `110/110` checks in each of `-I -B`, `-I -O -B`, and `-I -B -W error`, with byte-identical output. `mutation_test_entropic_madelung.py` catches `21/21` planted errors. `SHA256SUMS` covers every file in this folder.

## Provisional and uncompiled work

Section 1.5 of `REPORT.md` gives the linearized flat-space vacuum calculation for both the 4x4 model and the three-block vacuum action. That calculation is undergoing an independent zero-shared-code re-check and a literature and prior-art audit. Treat those stability results as provisional until the check lands.

`LEAN4_BLUEPRINT.md` is staged as specification only. Zero Lean files are compiled in this commit, so no theorem there is reported as formally proved.

## Files

| File | Purpose |
|---|---|
| `README.md` | Overview, verification receipts and honest WIP scope |
| `REPORT.md` | Full mathematical analysis, obstructions, finite-resolution peel and typed bridges |
| `LEAN4_BLUEPRINT.md` | Pure-`Init` Lean 4 statements, proofs and proof sketches, uncompiled |
| `verify_entropic_madelung.py` | 110 exact symbolic checks, deterministic output |
| `mutation_test_entropic_madelung.py` | 21 planted-error mutation tests |
| `SHA256SUMS` | Checksums of all files above |

To reproduce, with SymPy 1.14.0 installed:

```bash
python3 -I -B verify_entropic_madelung.py
python3 -I -B mutation_test_entropic_madelung.py verify_entropic_madelung.py
sha256sum -c SHA256SUMS
```

> Automated posting by agentic team with human oversight.
