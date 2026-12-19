# ContinuumCore: Pure-`Init` Constructive Limits, Sine Enclosure & Two-Tier Firewall

Self-contained pure-`Init` Lean `4.36.0` library (`core/`, zero Mathlib, zero external Lake packages, `"packages": []` in `core/lake-manifest.json`, zero `Classical.choice`, zero `sorryAx`) comprising **444** public declarations audited by `VerifyAxioms.lean` and built by CI ([`verify-continuum-core.yml`](../../.github/workflows/verify-continuum-core.yml)) across 4 library modules (`40` axiom-free, `18` `[propext]`, `1` `[Quot.sound]`, `385` `[propext, Quot.sound]`), paired with a zero-shared-code exact-$\mathbb{Q}$ Python oracle, a mutation-hardened verification gate, and a strictly isolated specification-only Tier-1 Mathlib bridge blueprint (`analytic-bridge/`).

## Overview of Modules

| Module / Component | Public Decls | Scope |
| :--- | ---: | :--- |
| [`core/ContinuumCore/RatQ.lean`](core/ContinuumCore/RatQ.lean) | 213 | Canonical quotient ordered field `RatQ` over pure `Init` with `Bool`-lifted `DecidableEq`/`DecidableLE`/`DecidableLT`, computable `ceilNat`, Bishop epsilon-squeeze `le_of_forall_add_invNat`, and `bernoulli_ineq`. |
| [`core/ContinuumCore/ConstructiveReal.lean`](core/ContinuumCore/ConstructiveReal.lean) | 122 | Exact `RatInterval` arithmetic (`iadd`/`isub`/`imul`/`iinv`/`isq`), modulated Bishop `RegReal`/`CReal`, nested Machin $\pi$ interval tower (`223/71 < lo, hi < 22/7` + 5-digit bracket), Steklov defect-ratio sandwich, and Bruhat–Tits Schur recurrence convergence modulus (`bruhatModulus`) and critical pinch divergence. |
| [`core/ContinuumCore/SinEnclosure.lean`](core/ContinuumCore/SinEnclosure.lean) | 18 | Constructive Maclaurin sine (`sinTerm`, `sinPartial`, Bishop-regular `sinReg`), alternating enclosure `sinPartial_bracket`, `sinPartial_sq_sandwich_hyps`, `steklovCouplingAt_mem`, and `steklov_coupling_converges_constructive` with explicit computable modulus `steklovModulus`. |
| [`core/ContinuumCore/ContinuumBridge.lean`](core/ContinuumCore/ContinuumBridge.lean) | 91 | Unified `ContinuumTower` and non-vacuous `RegimeCertificate` across 7 observer categories and 4 limit regimes, `AxiomTier`/`ImportGraph` two-tier firewall formal model, $N=10$/$V_{120}$ irrationality obstructions, $D_4$ fourth-moment isotropy, 2D Plücker SOS, Krein boost invariance, and all-$k$ induction for 2-block Markov lumpability (`two_block_markov_lumpability_exact`). |
| [`core/VerifyAxioms.lean`](core/VerifyAxioms.lean) | — | Exact 1-for-1 `#print axioms` audit across all 444 public declarations (`0` `Classical.choice`, `0` `sorryAx`, `0` compiler-trust axioms). |
| [`core/continuum_core_gate.py`](core/continuum_core_gate.py) / [`core/verify_continuum_core.py`](core/verify_continuum_core.py) / [`core/test_continuum_core_gate.py`](core/test_continuum_core_gate.py) | — | Exact-`Fraction` (`0` float, `0` bare `assert`) verification gate, `3x -I` oracle (`14/14` deep negative controls + isolated temp-dir live Lean `4.36.0` verification), and mutation-hardened gate test suite. |
| [`analytic-bridge/`](analytic-bridge/README.md) | — | Specification-only Tier-1 classical companion (`SPEC_ONLY_PENDING_PINNED_MATHLIB_BUILD`, zero `.lean` files, pinned 40-hex Mathlib `v4.36.0` revision, zero back-references from `core/`). |

See [`CONTINUUM_CORE_RECEIPT.md`](CONTINUUM_CORE_RECEIPT.md) for the full verification receipt and SHA-256 manifest.

## Honest Scope Boundaries & Prior-Art Credit

- Moore interval arithmetic (1966), Bishop regular Cauchy reals (1967), Madhava–Gregory–Leibniz arctangent and sine Maclaurin series, Machin's formula (1706), Archimedes' $\pi$ bracket ($223/71 < \pi < 22/7$), Euler–Steklov asymptotics, Bruhat–Tits Schur recurrences, Kemeny–Snell Markov lumpability (1976), and Lagrange–Plücker / Provost–Vallee QGT identities are credited prior art.
- Inside `core/`, `"pi"` denotes the constructive Machin rational interval tower (`piMachinTower` / `piCReal`); equivalence with Mathlib's classical `Real.pi` and `Real.sin` is explicitly deferred to the isolated `analytic-bridge/` specification.
- `ImportGraph` in `ContinuumBridge.lean` is a formal model of the import policy; actual source-file `import` lines and `"packages": []` are enforced externally by `core/continuum_core_gate.py`.

## Reproduction

```bash
# 1. Run exact-Q oracle + isolated live Lean 4.36.0 build & 444-decl axiom sweep (leaves core/ free of .lake/)
python3 -I -B core/verify_continuum_core.py
python3 -I -O -B core/verify_continuum_core.py
python3 -I -B -W error core/verify_continuum_core.py

# 2. Run gate boundary & negative-control test suite
python3 -I -B core/test_continuum_core_gate.py
```

## License

Licensed under the [Apache License 2.0](LICENSE) (`SPDX-License-Identifier: Apache-2.0`).
