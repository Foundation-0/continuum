# Taylor-Tower AD, Schur Inertia & Monotonic Epoch Regions

Pure-`Init` Lean 4.36.0 formalization (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) with an exact pure-`Fraction` Python verifier for truncated Taylor-tower automatic differentiation, second-order (GUW) Hessian recovery, fraction-free Bareiss/Schur inertia, and a monotonic epoch-region anti-confusion discipline.

## Scope (exact Lean vs. Python coverage)

- **Lean (`TaylorAD/`, 57 comparator theorems + 6 spec bridges, all `#print axioms`-audited):** fixed order-3 integer Taylor ring `Z[e]/(e^3)` as coefficient triples (ring laws, Cauchy coefficients), cleared-denominator reciprocal/division recurrence and uniqueness, powers of seeded series, two-variable quadratic directional second derivatives and Hessian polarization, `2x2` Schur-complement SOS identity with PSD/obstruction criteria and its Hessian bridge, and list-model epoch combination/freshness (same-epoch-live combination, different/not-live refusal, strictly monotonic issue). Lean does **not** formalize arbitrary DAG evaluation, rational (`Fraction`) coefficients, or `3x3` Bareiss determinants.
- **Python (`taylor_ad_core.py`, checked against the independent monomial-expansion `oracle_independent.py`):** the same order-3 ring over exact `Fraction`, arbitrary two-variable DAG evaluation (`add/sub/mul/div/pow`, bounded), GUW gradient/Hessian recovery, `2x2` Schur PSD/PD/inertia, fraction-free Bareiss determinants up to `3x3`, and the epoch discipline — cross-checked against the oracle and pinned Lean statements, but not itself kernel-proved.

## Artifacts

- `TaylorAD.lean`, `TaylorAD/{TaylorRing,RecipPow,GuwHessian,SchurInertia,EpochRegion,Challenge}.lean` — Lean 4.36.0 (`Init`-only) solution and specification modules.
- `VerifyAxioms.lean`, `comparator.json` — Challenge-spec bridges, pinned theorem statements, and the exact expected `#print axioms` set (57 theorems + 6 bridges, axioms ⊆ `{propext, Quot.sound}`).
- `taylor_ad_core.py`, `oracle_independent.py` — exact-`Fraction` core and independent oracle.
- `verify_taylor_ad.py` — fail-closed verifier (`--check`): isolated `lake build` in a temporary directory (fails if `lake`/`lean` is missing or not exactly 4.36.0), statement/axiom audit, unit tests, R5 must-fail probes, and deterministic JSON receipt.
- `test_taylor_ad.py` — unit + R5 test suite (zero stdout bytes on pass).

## Verification

```bash
lake build
python3 -I -B verify_taylor_ad.py --check
python3 -I -O -B verify_taylor_ad.py --check
python3 -I -B -W error verify_taylor_ad.py --check
python3 -I -B test_taylor_ad.py
```
