# Navier-Stokes Certificate Formal Audit Suite

Four standalone Lean 4.37.1 modules (`import Init` only, zero Mathlib, zero
`sorry`, zero custom axioms) with eight dual exact Python verifiers, formalising
and auditing the Buckmaster Navier-Stokes Full-T0 certificate structure.

## What this is

This suite proves unconditional algebraic, rational, and enclosure theorems
about the certificate structure underlying a claimed 3D Navier-Stokes blow-up
result. It audits upstream Lean formalisations and certificate data. It does
not prove 3D Navier-Stokes blow-up independently, and it does not replay the
1.36 TB H200 dataset locally.

## Contents

| Folder | Lean module | Python verifiers | Report |
|--------|-------------|------------------|--------|
| `stage13/` | `Stage13EliminationCert.lean` | `verify_stage13_cert.py`, `verify_stage13_independent.py` | `REPORT.md` |
| `fractional-criticality/` | `DSSFractionalCriticalityEngine.lean` | `verify_dss_criticality.py`, `verify_dss_criticality_independent.py` | `REPORT.md` |
| `certificate-audit-gaps/` | `AuditGapClosure.lean` | `verify_audit_gap_closure.py`, `verify_audit_gap_closure_independent.py` | `REPORT.md` |
| `fluid-fidelity/` | `FluidBlowupFidelityBridge.lean` | `verify_fluid_fidelity.py`, `verify_fluid_fidelity_independent.py` | `REPORT.md` |

## Verification

Each Lean module compiles with `lean -o` and passes `leanchecker --fresh` with
RC=0 and zero warnings. All `#print axioms` reports show only standard Lean
dependencies (`propext`, `Quot.sound`, `Classical.choice`).

Each Python verifier returns RC=0 with byte-identical output across all three
R4 modes: `-I -B`, `-I -O -B`, and `-I -B -W error`. Zero bare `assert` statements.

```
# Lean (per module)
lean -o Module.olean Module.lean
leanchecker --fresh Module

# Python (per verifier, from its folder)
python3 -I -B verify_*.py
python3 -I -O -B verify_*.py
python3 -I -B -W error verify_*.py
```

Some verifiers accept an optional `NS_REPO_BASE` environment variable pointing
to upstream repository clones for additional source-level audits. All
mathematical checks pass standalone without it.

## Honesty boundary

Law 4: we prove unconditional algebraic, rational, and enclosure theorems. We
audit upstream Lean and certificate structure. We do not prove 3D Navier-Stokes
blow-up independently. We do not replay the 1.36 TB H200 dataset; the Python
verifiers perform bounded 24 MiB Range-stream verification of the 80,670-file
`alpha1/SHA256SUMS` manifest and `count/*.json` metadata only.
