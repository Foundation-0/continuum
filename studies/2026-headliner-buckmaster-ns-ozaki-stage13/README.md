# Navier-Stokes certificate arithmetic study

This study checks exact integer replacements for matrix products and examines how strict positivity can be lost during elimination. The package is a local arithmetic study, not an audit of an external Navier–Stokes breakdown certificate. Unpinned external-source claims have been withdrawn.

## Contents

- [Certificate study](BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md) states a hypothetical finite-product predicate, an exact integer replacement and a worked pivot.

- [Recursive analysis](RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md) gives self-contained counterexamples about finite observations and forcing.

- [Arithmetic source](ArithModelOzakiClosure.lean) contains the formal algebraic statements and proofs.

- [Primary verifier](verify_buckmaster_tomography.py) and [independent verifier](verify_buckmaster_tomography_independent.py) check the arithmetic and source identity.

- [Adversarial audit](BUCKMASTER_TOMOGRAPHY_ADVERSARIAL_AUDIT.md) and [reproduction record](BUCKMASTER_TOMOGRAPHY_RECEIPT.md) give the evidence boundaries and detailed results.

## Verification scope

Both verifiers run standalone in three isolated interpreter modes. The runs exited zero, produced byte-identical standard output for each verifier, wrote zero bytes to standard error and created no bytecode caches. `SHA256SUMS.txt` covers every other file in this folder.

The arithmetic source is uncompiled and preserved byte-for-byte. The sealed audit records a check through standard input with warnings treated as errors and dependency reports for all 16 theorems. Those reports used only `propext`, `Classical.choice` and `Quot.sound`. This shipment did not run a fresh elaboration, a project build or a full certificate replay.

No production integration is claimed. These files do not establish or refute any external blow-up computation or sample failure.
