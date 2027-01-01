# Reproduction record for the Navier-Stokes certificate analysis

## Contents and scope

* [Certificate study](BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md) covers the assumptions, 25 product sites, error tables, integer replacement, Schur criterion and worked example.

* [Recursive analysis](RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md) examines the profile argument and proves the limits of inference from the comparison data.

* [Arithmetic source](ArithModelOzakiClosure.lean) is `uncompiled_source` targeting Lean 4.34.1 with Std. The [independent audit](BUCKMASTER_TOMOGRAPHY_ADVERSARIAL_AUDIT.md) records the standard-input check with warnings fatal and the dependency checks of all 16 theorems. No compiled module is distributed.

* [Primary verifier](verify_buckmaster_tomography.py) checks the exact arithmetic and reads the adjacent Lean source. The [independent verifier](verify_buckmaster_tomography_independent.py) runs alone, with a separate optional inventory check. Neither needs the reference trees.

* [Checksums](SHA256SUMS.txt) cover every other file in this folder, including this record and the [README](README.md). A manifest cannot authenticate itself. Check its provenance separately if needed.

The source survey covers read-only local snapshots. All 169 file and line references in the study, 31 in the recursive analysis and 50 in the independent audit resolve, counting by line feeds. These counts include repeated references and the audit's eight references to the supplied Lean source. The companion analysis also uses numbered results in the local

paper. No full certificate computation, external repository modification, GPU work or project build was performed.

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

Observed on Python 3.14.8 in isolation, comparing the captured bytes directly within each group. All six exits were zero. Every run had 0 B on standard error and created no `.pyc` files or `__pycache__` directories (PYCACHE=0).

| Script | Standard output in each mode | SHA-256 of standard output |
|---|---:|---|
| Primary | 352 B | `537b477765410234bd33bbd584e22f96ebab68cb8ac773297b1a1b3187d79d13` |
| Independent | 195 B | `e12a4d55dcf119a92a2b862e7f9d46c3fde3805ffdac8ba010c2601324bea9e8` |

With all eight payload files and the manifest together, the two package checks are

```sh
sha256sum --check SHA256SUMS.txt
python3 -I -B verify_buckmaster_tomography_independent.py --package
```

The arithmetic source used for the review has SHA-256 `fa145782bf37f95b3964c427ea062fe2fc6a6f4a988c38c286780fc29941aa0f`. Both source identity checks must be reconsidered after intentional proof edits. The primary verifier rejects 16 in-memory source mutations, including weakened capacity, changed radius, forbidden tokens, an altered import and a changed

recovery expression. The identity check is independent of the local token tests. Neither replaces Lean elaboration.

## What passed and what remains open

The primary verifier checks 3,529 dot products, strict capacity limits, modular wide reconstruction, 864 limb multiply-add examples, the exact finite-output comparison, split and fused rounding, the last pivot and its interval, sign vertices, uncertain block updates and the ulp conversions. The independent checks include 163,708 cell corners, 94,356 signed

residual pairs, 216 symmetric boxes and 640 register cases. The library observations are transcribed inputs. These scripts do not call those libraries to reproduce their numerical errors.

The checked run has evidence beyond the generic product trials. The proposed arithmetic removes a structural product assumption for replaced calls under specific word, input and conversion conditions. There is no production integration. The worked example restores coercivity on the specified pinned plane. The cause of the Julia sample difficulties remains

undetermined. The comparison source titles describe unforced flow. The separate forced comparison and resolution result concern the sufficiency of the stated observations. None of these findings establishes or refutes the reported blow-up computation independently.
