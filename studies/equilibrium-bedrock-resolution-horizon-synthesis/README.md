# Equilibrium under finite observation

This study asks which facts survive when an observer records a label instead of a state. It fixes an invertible finite evolution and an equilibrium measure, then proves three exact results about the residual that a finite observation cannot see. Every proof uses integer or rational arithmetic, and two verifiers with separate code paths check every witness.

The study answers the research intake in PR #101 and continues the collaborative dialogue in PR #102 and PR #104.

## Results

| Result | Question | Exact answer |
|---|---|---|
| C1 | Is one step of label tracking reversible? | Both defects vanish exactly when every fibre has one successor label; three visible bits suffice out of four |
| C2 | Can hidden shells drive the resolved output above the input budget? | Sharp sign test; two tail blocks pass, three fail; a coupled three-mode link has first safe integer dwell 32 |
| C3 | Is the conserved mean squared visible distance determined by the present marginal? | Exactly when the quotient commutes; two laws with the same marginal can have cycle means 0 and 2/3 |

## Contents

| File | Role |
|---|---|
| `CONTINUUM_EQUILIBRIUM_RESOLUTION_SYNTHESIS.md` | Full statements, proofs and examples |
| `RECURSIVE_WHY_PEEL_CONTINUUM_SYNTHESIS.md` | Four-question sieve with a rejection record |
| `CONTINUUM_SYNTHESIS_ADVERSARIAL_AUDIT.md` | Independent audit with mutation testing |
| `CONTINUUM_SYNTHESIS_RECEIPT.md` | Reproduction receipt |
| `verify_continuum_synthesis.py` | Primary exact-rational verifier, standard library only |
| `verify_continuum_synthesis_independent.py` | Independent verifier with a separate code path |
| `SHA256SUMS.txt` | Fingerprints of every file in this folder except itself |

## Reproducing

```sh
python3 -I -B verify_continuum_synthesis.py
python3 -I -B verify_continuum_synthesis_independent.py
sha256sum -c SHA256SUMS.txt
```

Both verifiers also run under `-I -O -B` and `-I -B -W error` with byte-identical stdout, zero stderr and no bytecode cache. The primary verifier checks 395 permutation-partition pairs under two weight rules; the independent verifier enumerates 6635 systems.

The repository-only commands skip historical source-quotation checks because the optional refs tree is not included. They also do not replay the separately reported manual mutation runs. C2’s antecedent is pinned in the full study.

## Scope

**NO_FORCED_LINK.** These are finite permutation, conditional expectation and prescribed linear transport results.

They supply no physical arrow of time, thermodynamic or cosmological claim, gravitational action, quantum gravity result, continuum limit, or conclusion on global three-dimensional Navier-Stokes regularity or blowup. A physical identification would require independent equations and estimates.
