# Release receipt for the inference and continuum certificate

## Scope

The signed lower bound is the smaller of the published retained margin and the eliminated gap after the defect debit, less the propagated arithmetic radius. Both strict tests are necessary and sufficient for a guarantee over the independent error box with both blocks present. Four exact witnesses show the separate uses of the four hypothesis groups.

The worked calculation gives a lower bound of one quarter with arithmetic radius one and resolution threshold two.

**NO_FORCED_LINK.** The analytic result assumes complete coverage of a dense core, a continuous form and the specified constraint space. The obstruction to divergence also assumes the evolution inequality. The package does not validate an external execution, a fluid certificate instance or a physical identification of the score.

## Contents

| File | Role |
| --- | --- |
| `HEADLINER_2026_CERTIFIED_INFERENCE_CONTINUUM.md` | Proofs, error calculus, application and evidence limits |
| `CertifiedInferenceContinuum.lean` | Rational master theorem, closed form, sharp box and four counterexamples |
| `verify_headliner_2026.py` | Exact companion calculations and source mutation checks |
| `verify_headliner_2026_independent.py` | Independent computations and optional package check |
| `RECURSIVE_WHY_PEEL_HEADLINER_2026.md` | Recursive review sieve, counterexamples and stopping conditions |
| `HEADLINER_2026_ADVERSARIAL_AUDIT.md` | Independent review of local hypotheses and proofs |
| `HEADLINER_2026_RECEIPT.md` | Scope, reproduction instructions and output fingerprints |
| `README.md` | Study summary, contents and verification scope |

`SHA256SUMS.txt` covers these eight files. The list excludes itself. The digest comparison checks consistency with this copy of the list. It does not establish authorship.

## Proof status

**uncompiled_source.** The release contains source only. An earlier author-side receipt reports a standard-input check with Lean 4.34.1 and matching Mathlib. The original environment, logs and dependency output are not shipped and this observation cannot be replayed from this package. The independent PR reviewer read the statements but did not build them. No elaboration or axiom claim is made for this revision.

No project build or accelerator computation was used. The companion Python source checks are static and give no proof of elaboration on their own.

The formal boundary is the oriented rational interface. The completion, index argument, connection to an evolution inequality, and evidence for operation-specific arithmetic bounds are in the paper. The two-line examples and the sharp box are formal. The joined example is checked by exact arithmetic and the analytic tail identity.

## Reproduction

Use Python 3 with its standard library. Keep the companion script beside the Lean source. The independent script runs alone by default. Its package mode needs all eight files and the manifest. The following commands can run in a fresh directory without the reference collection.

```sh
sha256sum -c SHA256SUMS.txt
for script in verify_headliner_2026.py verify_headliner_2026_independent.py
do
    python3 -I -B "$script"
    python3 -I -O -B "$script"
    python3 -I -B -W error "$script"
done
python3 -I -B verify_headliner_2026_independent.py --bundle
python3 -I -O -B verify_headliner_2026_independent.py --bundle
python3 -I -B -W error verify_headliner_2026_independent.py --bundle
```

In isolated checks on Python 3.14.8, the three modes agreed byte for byte within each invocation family. Exit status was zero, stderr was 0 B and `PYCACHE=0`. The stdout fingerprints are below.

| Script | Bytes | SHA-256 |
| --- | ---: | --- |
| Companion | 261 | `faba24151c6cea004f1159528b0230bc18943480a88c999b35a2bcfce8ab70f0` |
| Independent | 142 | `23109d4c5f3c5c34103d8c49010bd71e923f2d27f362dbdb02a8bc731e933c54` |
| Independent with `--bundle` | 198 | `3cfb51628d2ec6814ada7a0ceef28da2466cf7342426da74e6553b8bb71bfab8` |

The companion exercises 1,555 paths, 504 margin boxes, both threshold equalities, all four omissions, four path views, all 64 states in the joined example and 14 rejected source mutations. The independent suite checks 781 stage lists, 2,106 margin boxes, 7,736 shear cases and four isolated omissions.

Its package mode also checks the eight digests, the exact reviewed source and five negative tests. These counts describe finite exercises. The universal conclusions use the proofs.
