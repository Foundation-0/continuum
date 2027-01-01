# Exact operator frontier for families 388 and 390

This study takes operator estimates from eleven `openai/math` preprints and turns them into finite, exactly decidable matrix and scalar problems. Every constant is chosen here. Every proof uses integer or rational arithmetic. No conjectural existence, blowup or stability input enters any calculation.

Four results, each with a sharp threshold and a smallest counterexample:

| Result | Question | Exact answer |
| :--- | :--- | :--- |
| H | Galerkin projection error for a one-way shell shift | Worst error at every dyadic time, with loss of uniform convergence at equality |
| B | Coercivity of a compressed shear with an unresolved tail | Sharp Schur and full eigenvalue thresholds; two tail blocks pass, three fail |
| C | Whether adjacent-pair tests suffice for symmetric powers | Sharp dimension-dependent penalty; a connected six-mode chain has exactly four gain windows |
| D | Return barrier from two scalar inequalities | Optimal input error for a common invariant interval of terminal values |

## Scope

**NO_FORCED_LINK** to global regularity or singularity formation in unforced three-dimensional flow, stability or return of a particular profile, vacuum spacetime existence, horizon formation, or either cosmic censorship claim. The exact links are the displayed identities and implications under the stated finite or scalar hypotheses. Nothing here affirms or refutes those claims.

## Contents

| File | Role |
| :--- | :--- |
| `NS388_GR390_ANALYTIC_FRONTIER.md` | Full statements, proofs, calibrations and horizon map |
| `NS388_SOURCE_NOTES.md` | Raw source ranges and verbatim extracts for family 388 |
| `GR390_SOURCE_NOTES.md` | Raw source ranges and verbatim extracts for family 390 |
| `RECURSIVE_WHY_PEEL_PDE_FRONTIER.md` | Four-question sieve: source, representation, boundary, stopping criterion |
| `PDE_FRONTIER_ADVERSARIAL_AUDIT.md` | Independent audit with separate proofs and mutation testing |
| `PDE_FRONTIER_RECEIPT.md` | Reproduction receipt with hashes |
| `verify_ns388_gr390_frontier.py` | Main exact-rational verifier (standard library only) |
| `verify_ns388_gr390_independent.py` | Independent verifier with separate code path |
| `SOURCE_SHA256SUMS.txt` | Fingerprints of the eleven upstream TeX inputs |
| `SHA256SUMS.txt` | Fingerprints of all deliverables in this folder |

## Reproducing

```sh
python3 -I -B verify_ns388_gr390_frontier.py
python3 -I -B verify_ns388_gr390_independent.py
sha256sum -c SHA256SUMS.txt
```

Both verifiers run under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with identical stdout, zero stderr and no bytecode cache. The main verifier checks 1377 exact pairs. The independent verifier recomputes every result through a separate implementation. Eight one-change mutations were tested against the main verifier; each failed at the expected arithmetic check.

Source provenance: the eleven preprints come from `openai/math`. `SOURCE_SHA256SUMS.txt` records their hashes. The raw files are not shipped in this folder; the source notes document the exact file names and line ranges.
