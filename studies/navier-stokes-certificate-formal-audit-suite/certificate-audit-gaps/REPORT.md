# Certificate Audit Gap Closure

## What this checks

Standalone rational algebra with conditional lemmas and modeled examples, motivated by three issues attributed to the upstream certificate audit. The cited upstream source locations and transcribed library error budgets were not fetched or independently checked here.

- (A) The enclosure lemma assumes the exact product-to-oracle residual bound. It transfers that bound into ball notation and related algebra; obtaining a sound radius without the exact product remains open. The Python example constructs its radius from the exact residual and checks consistency, not an implementation's certificate.
- (B) The row-cap lemma concerns the defined clampedPassRows model, not an upstream implementation or a verified device execution. The Schur and pivot lemmas concern specified algebraic objects. The m-front lemma telescopes assumed scalar inequalities along a chain, not a general tree; it neither relates the negative count to negative-square terms nor proves the count bound. The count bound and root coercivity are explicit open premises of the follow-on lemma.
- (C) ULP-to-relative-error and ball-radius arithmetic, and comparisons on supplied error-table constants. This does not verify actual library behavior or upstream source attribution.
- (D) The combined lemma bundles results under their respective hypotheses, including the residual certificate, assumed front inequalities, count bound and root coercivity. It does not close an end-to-end certificate gap.

## Scope

No proof that the upstream computation satisfies these premises is supplied. No PDE theorem or dataset replay is claimed.

## Verification

```
lean -o AuditGapClosure.olean AuditGapClosure.lean
leanchecker --fresh AuditGapClosure
python3 -I -B verify_audit_gap_closure.py
python3 -I -B verify_audit_gap_closure_independent.py
```

Both Lean checks return RC=0 with zero warnings. Both Python verifiers return
RC=0 across all three R4 modes.
