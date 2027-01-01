# Reproduction record for the Navier-Stokes certificate analysis

## Contents and scope

* [Certificate study](BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md) covers the stipulated arithmetic bounds, integer replacement, Schur criterion and worked example.

* [Recursive analysis](RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md) gives self-contained examples of information lost by finite observations.

* [Arithmetic source](ArithModelOzakiClosure.lean) is `uncompiled_source` targeting Lean 4.34.1 with Std. The [independent audit](BUCKMASTER_TOMOGRAPHY_ADVERSARIAL_AUDIT.md) records the standard-input check with warnings fatal and the dependency checks of all 16 theorems. No compiled module is distributed.

* [Primary verifier](verify_buckmaster_tomography.py) checks the exact arithmetic and reads the adjacent Lean source. The [independent verifier](verify_buckmaster_tomography_independent.py) runs alone, with a separate optional inventory check. Neither needs the reference trees.

* [Checksums](SHA256SUMS.txt) cover every other file in this folder, including this record and the [README](README.md). A manifest cannot authenticate itself. Check its provenance separately if needed.

The original file/line survey was an author-side observation on unpinned local snapshots and cannot be replayed. Those source references and counts have been removed. No external run or project build is claimed.

## Reproduction

Run each verifier in a fresh directory. Copy the primary script together with `ArithModelOzakiClosure.lean` for the first three commands. Only the independent script is needed for the last three.

```sh
python3 -I -B verify_buckmaster_tomography.py
python3 -I -O -B verify_buckmaster_tomography.py
python3 -I -B -W error verify_buckmaster_tomography.py
python3 -I -B verify_buckmaster_tomography_independent.py
python3 -I -O -B verify_buckmaster_tomography_independent.py
python3 -I -B -W error verify_buckmaster_tomography_independent.py
```

Replayed after removal of unsupported figures on Python 3.12.16 in isolation, comparing the captured bytes directly within each group. All six exits were zero. Every run had 0 B on standard error and created no `.pyc` files or `__pycache__` directories (PYCACHE=0).

| Script | Standard output in each mode | SHA-256 of standard output |
|---|---:|---|
| Primary | 333 B | `87b29e8ccecc33137ba261a9c473338c45df8978559f9748e1140ed992b61672` |
| Independent | 180 B | `fbaa551be64570524cdb7a1eb0cf4e122484c7865dc464cbabdb62b454bada27` |

With all eight payload files and the manifest together, the two package checks are

```sh
sha256sum --check SHA256SUMS.txt
python3 -I -B verify_buckmaster_tomography_independent.py --package
```

The arithmetic source used for the review has SHA-256 `fa145782bf37f95b3964c427ea062fe2fc6a6f4a988c38c286780fc29941aa0f`. Both source identity checks must be reconsidered after intentional proof edits. The primary verifier rejects 16 in-memory source mutations, including weakened capacity, changed radius, forbidden tokens, an altered import and a changed

recovery expression. The identity check is independent of the local token tests. Neither replaces Lean elaboration.

## What passed and what remains open

The primary verifier checks 3,529 dot products, strict capacity limits, modular wide reconstruction, 864 limb multiply-add examples, the exact finite-output comparison, split and fused rounding, the last pivot and its interval, sign vertices, uncertain block updates and the ulp conversions. The independent checks include 163,708 cell corners, 94,356 signed

residual pairs, 216 symmetric boxes and 640 register cases. The unverified library observations, encoded source arguments and replay-accounting equalities have been removed from both scripts. The remaining rounding conversions are synthetic arithmetic checks.

The worked example restores coercivity on its specified pinned plane. The local arithmetic proofs do not establish or refute any external computation. The hypothetical finite-product predicate requires an implementation correspondence proof. No external source status, library benchmark validity or cause of sample failures is asserted.
