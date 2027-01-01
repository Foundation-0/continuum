# Certified inference continuum

This study states and tests a rational certificate for signed lower bounds. It separates score consistency, arithmetic error, two report floors and preserved observations. The worked example gives a lower bound of one quarter.

## Contents

The main paper gives the proofs, error calculus and limits. The source file contains 16 theorems. Two verifiers check exact calculations and source mutations. The audit, recursive review and release receipt record the evidence and reproduction results.

## Verification scope

`CertifiedInferenceContinuum.lean` is `uncompiled_source`. The earlier author-side report of an in-memory check is not reproducible from the shipped materials. The independent PR reviewer read the statements but did not build the source; the file is still uncompiled. No external hardware or certificate execution is certified.

The formal scope covers rational score rigidity, error propagation, readout preservation, the master bridge, the sharp box and four omission witnesses. The continuum extension, physical interpretation and any fluid certificate remain conditional on separate evidence.

Both verifiers need no reference tree. In isolated, optimised and warnings as errors modes, each returned zero, produced byte identical stdout, wrote no standard error and created no bytecode cache. The independent package check also validates every digest.

`SHA256SUMS.txt` covers every other file in this folder.
