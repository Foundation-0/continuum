# Navier-Stokes certificate arithmetic study

This study checks exact integer replacements for matrix products and examines how strict positivity can be lost during elimination. It is for readers assessing the arithmetic assumptions and numerical evidence behind a Navier-Stokes breakdown certificate.

## Contents

- [Certificate study](BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md) reviews the product contract, an exact integer replacement and the final pivot.

- [Recursive analysis](RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md) separates the profile argument, forcing comparisons and resolution thresholds.

- [Arithmetic source](ArithModelOzakiClosure.lean) contains the formal algebraic statements and proofs.

- [Primary verifier](verify_buckmaster_tomography.py) and [independent verifier](verify_buckmaster_tomography_independent.py) check the arithmetic and source identity.

- [Adversarial audit](BUCKMASTER_TOMOGRAPHY_ADVERSARIAL_AUDIT.md) and [reproduction record](BUCKMASTER_TOMOGRAPHY_RECEIPT.md) give the evidence boundaries and detailed results.

## Verification scope

Both verifiers run standalone in three isolated interpreter modes. The runs exited zero, produced byte-identical standard output for each verifier, wrote zero bytes to standard error and created no bytecode caches. `SHA256SUMS.txt` covers every other file in this folder.

The arithmetic source is uncompiled and preserved byte-for-byte. The sealed audit records a check through standard input with warnings treated as errors and dependency reports for all 16 theorems. Those reports used only `propext`, `Classical.choice` and `Quot.sound`. This shipment did not run a fresh elaboration, a project build or a full certificate replay.

No production integration is claimed. The cause of the reported sample failures remains open. These files do not independently establish or refute the reported blow-up computation.
