# Navier-Stokes Certificate Formal Audit Suite

Four standalone Lean 4.37.1 modules (`import Init` only, zero Mathlib, zero
`sorry`, zero custom axioms) with eight dual exact Python verifiers, checking stand-alone algebra and finite examples motivated by the Buckmaster Navier-Stokes Full-T0 certificate structure.

## What this is

This suite proves algebraic lemmas and conditional enclosure statements, with finite arithmetic examples. It does not establish that upstream certificate data satisfy the premises, nor does it prove 3D Navier-Stokes blow-up. Upstream source references are historical pointers; no upstream source replay or dataset verification is claimed.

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
LEAN_PATH=. leanchecker --fresh Module

# Python (per verifier, from its folder)
for verifier in verify_*.py; do
  python3 -I -B "$verifier"
  python3 -I -O -B "$verifier"
  python3 -I -B -W error "$verifier"
done
```

Only the two Stage 13 verifiers implement an optional `NS_REPO_BASE` mode for checking a local upstream source inventory and selected source constants. That successful mode has not been replayed here. Standalone uses assumed constants. The fluid-fidelity verifier does not implement a source audit and rejects that variable when set.

## Honesty boundary

The supplied Python scripts do not read or range-stream the 80,670-file `alpha1/SHA256SUMS` manifest, `count/*.json` metadata, or the 1.36 TB H200 dataset. No such verification is claimed. The upstream implementation, source correspondences and analytic premises remain unverified.
