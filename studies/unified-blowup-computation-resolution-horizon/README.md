# Unified blowup computation and resolution horizon

This directory holds a mathematical study of a switched dynamical system that amplifies a signal in finite time while a companion computation runs on the same clock. Three theorems prove what the system does, what an observer can recover at finite resolution, and where physical inference must stop.

## Contents

| File | Role |
|---|---|
| `UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md` | Main paper. Stage A records exact fragments from sixteen supplied manuscripts. Stage B proves three theorems. |
| `RECURSIVE_WHY_PEEL_BLOWUP_COMPUTATION.md` | Recursive sieve testing each explanation against a matched null, inversion or quantifier swap. |
| `UNIFIED_BLOWUP_COMPUTATION_AUDIT.md` | Independent audit of every quotation and a separate verification script. |
| `BLOWUP_COMPUTATION_RECEIPT.md` | Verification receipt with check counts and output hashes. |
| `verify_unified_blowup_computation.py` | Primary exact verifier. Standard library only, no input files. |
| `verify_unified_blowup_computation_independent.py` | Independent verifier. Standard library only, no input files. |
| `SHA256SUMS.txt` | Release manifest for the deliverables above. |

## Verification

Run either script with `python3 -I -B <script>`. Both exit zero, produce byte-identical output across `-I -B`, `-I -O -B` and `-I -B -W error`, write nothing to standard error, and leave no bytecode caches. Check the manifest with `sha256sum -c SHA256SUMS.txt`.

## Scope

The source manuscripts come from the `openai/math` preprint snapshot. The theorems concern a constructed system. They do not certify the physical manuscripts, and the `NO_FORCED_LINK` boundary in Theorem 3 records which physical inferences the finite data do not determine.
