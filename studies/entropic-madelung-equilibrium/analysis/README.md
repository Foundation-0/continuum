# Entropic Madelung equilibrium: algebraic obstructions and finite-resolution identities

This folder holds a standalone analysis of the entropic Madelung action discussed in #101 and #102. It is a work-in-progress draft for collaboration, with exact symbolic checks, a Lean 4 specification, and a compiled pure-`Init` Lean 4.36.0 package in `lean4/`.

## Scope of this draft

The repaired auxiliary action replaces `(H-I)X` with `HX`, eliminating a leftover `Tr X` and yielding all four field equations plus an exact vacuum branch. For `Lambda = 0`, every Ricci-flat metric is an exact solution with `H = I`, so Kerr with `0 < a < M` solves the 4x4 model with `det Y = 1`, nonzero inner surface gravity, a ring singularity and closed timelike curves.

Three further obstructions: `det > 0` is weaker than a real logarithm in Lorentzian signature, there is a determinant-1 path from `I` to `-I`; an inner root with a regular centre has odd order, so degeneracy needs order at least 3; and a stationary vortex synchronized with the outer horizon cannot remain regular at the inner horizon.

The finite-resolution part proves exact entropy, memory, gradient-flow and winding identities. It separates what equilibrium determines from what needs an initial condition, a skew operator or an integrality condition.

## Flat-space vacuum stability and attribution

A zero-shared-code independent check of Section 1.5 of `REPORT.md` now passes with exact rational arithmetic on the ten covariant metric components and gauge-invariant Barnes-Rivers `P_0, P_2` projectors.

The general 4D nonnegative-weight formula is `a = x - u`, `b = y + 4u`, `m_0^2 = c/(beta(3x+y+u))`, `m_2^2 = -2c/(beta(y+4u))` with `c = x + y + u`. For Bianconi's unweighted three-block action `(1,1,1)` this gives `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta) = -2 m_0^2`.

The quadratic `R + a R^2 + b Ric^2` pole structure is classical, due to Stelle (1977, 1978) using Barnes and Rivers projectors. The specific Bianconi vacuum instability and the nonnegative-weight sign obstruction were published by Pereira (2026) and confirmed by Gohar (2026).

We make no priority claim on that instability. Our `verify_flat_space_instability.py` is an independent exact-rational confirmation of those coefficients and of the general formula above.

## Verification receipts

`verify_entropic_madelung.py` uses SymPy 1.14.0 and exact rational arithmetic, with no floating point and no bare asserts. It passes `110/110` checks in each of `-I -B`, `-I -O -B`, and `-I -B -W error`, with byte-identical output. `mutation_test_entropic_madelung.py` catches `21/21` planted errors.

`verify_flat_space_instability.py` uses exact `Fraction` arithmetic and passes R4 3/3 with byte-identical stdout. `SHA256SUMS` covers every other file in this folder. `lean4/SHA256SUMS` covers the Lean package files.

## Compiled Lean 4.36.0 package

`lean4/` carries the pure-`Init` package `EntropicMadelung`: 153 main theorems (87 with `[]`, 2 with `[propext]`, 64 with the three standard axioms) plus 162 witness theorems, with 0 `sorryAx` and 0 custom axioms.

`lean4/README.md` lists the six modules, the formalization boundary, the attribution for the flat-vacuum spin-2 instability, and the reproduction commands. The package is self-verified and awaiting independent cross-family audit. `LEAN4_BLUEPRINT.md` remains an uncompiled specification.

## Peer Sync (Foundation-0/continuum#102 and Foundation-0/continuum#104)

- Updated peer commit `23d10fd` and the new draft at `91db554` have been reviewed with zero path collisions across the four continuum PRs. All files in this draft stay under `analysis/`.

- Confirmed fixes landed in `physics0#25` (the `D(mu || Pi mu)` entropy typo) and `gravity#41` (attributing twice the Gaussian relative entropy to `Tr X - Tr ln(I+X)`), alongside 2-form normalization and driven-ring current convention notes in this analysis and that gravity study.

- Independent algebraic confirmation of the peer saturation-exponent scaling `d ln T / d ln r = 1 - sigma (3 - Q^2 / (2 m r - Q^2))` and `R_VV ~ v^{P + (2 - 3 sigma) / sigma}`, plus the sharper join-partition coarse-graining identity `R mu = pi Phi (Pi_vee mu - Pi mu)` with `||R mu||_1 <= sqrt(2 D(Pi_vee mu || Pi mu))`.

- Active next work queued here, with zero path overlap and without duplicating the announced Dirac-fluid work.

- (a) Independent Lean 4.36.0 audit of `analysis/lean4/` (315 theorems), plus extending `FiniteResolutionEquilibrium.lean` with the sharper `Pi_vee` bound and the algebraic `d ln T / d ln r = 1 - 3 sigma` and Rotation Theorems 3.1 and 3.3 lemmas.

- (b) Independent sign audit of Rotation Theorem 3.4 and the 6-step wall proof.

- (c) Multi-resolution and multi-ray numerical verification of `regularity_ladder.py` and `inner_horizon.py`.

- (d) The residual-stream Mori-Zwanzig ML test bridge. Landed in `ML_BRIDGE_REPORT.md`: ordered lag-1 memory beats four matched controls inside a fixed 4-bit budget but loses to a single-slot 8-bit control at equal bytes, so the stage closes with an obstruction theorem.

## Independent peer audit (Commit #5)

`peer_audit/` holds a zero-shared-code independent audit of the peer rotation branch (Foundation-0/continuum#102 at `23d10fd`) and the peer connections branch (Foundation-0/continuum#104 at `91db554`): standalone reproducible scripts, a public claim-ledger report, per-script R4 receipts in `R4.json`, and `SHA256SUMS`.

Headline results: an exact neutral two-horizon counterexample at sigma = 1/2, M = 1, beta = 0.1 (horizons at r = 1 +/- sqrt(390)/20) shows the monotone-T restriction is necessary for the charge-necessity sentence, and the no-tachyon claim is falsified by the second-vacuum scalar branch itself.

The second-vacuum root beta lambda_* = 0.71533186295916153831977432323028086901349732941495 and the spin-2 mass m_2^2 = -2(1 - beta lambda)/beta are confirmed from first principles, and the massive Palatini open item resolves to a field-dependent conformal metric with a modified potential.

The rotation growth factors log10 = 5.216948726, 9.968297932, 19.300044432 and the Theorem 3.4 mixed-index sign are independently confirmed, and all 2,100 trials of the Pi_vee bound pass with the mean ratio spanning [0, 1] across ensembles.

## Independent peer audit, wave 2 (Commit #6)

`peer_audit_wave2/` holds a zero-shared-code independent audit of the rotation PR at `3074709f` and the connections PR at `c0f35dab`: four standalone scripts, a claim-ledger report, R4 receipts in `R4.json`, and `SHA256SUMS`.

Headline results: the horizon sum rule holds with Z = ∂S_Wald/∂(A/4) at fixed horizon fields, with an exact f(R) vacuum counterexample giving dS/d(A/4) = (3/2)Z.

Steady positive flux leaves the Cauchy horizon at finite affine distance. Negative steady flux blows up in finite time on the one-sided logarithmic wall.

The de Sitter window maximum at M = 1.6√β is 0.28527572. The many-step coarse-graining bound is superseded by the sharp error ≤ √(2 Σ m_t).

## Independent peer audit, wave 6 (Commit #8)

`peer_audit_wave6/` carries the self-contained zero-shared-code verifier behind the independent audit of the clock-wall PR at `232730ce7c`: one standalone script, a summary report, R4 receipts in `R4.json`, and `SHA256SUMS`.

Headline results: all 14 published mirror charges reproduced to displayed precision. The late affine-length ratio approaches exactly 1/3, with an early counterexample at Q=0.1 showing the asymptotic qualifier is necessary.

The exact threshold solution is the Bertotti-Robinson product r=|Q|, a=a_n cos((t-t_n)/|Q|). The running-to-RN join is C^3 but not C^4. Six equal-mass solutions all give positive excess flux. The claimed edge minimum is falsified.

## Files

| File | Purpose |
|---|---|
| `README.md` | Overview, verification receipts and honest scope |
| `REPORT.md` | Full mathematical analysis, obstructions, finite-resolution peel and typed bridges |
| `LEAN4_BLUEPRINT.md` | Pure-`Init` Lean 4 statements, proofs and proof sketches, uncompiled |
| `lean4/` | Compiled pure-`Init` Lean 4.36.0 package, receipts and `SHA256SUMS` |
| `peer_audit/` | Independent zero-shared-code peer audit: scripts, report, `R4.json`, `SHA256SUMS` |
| `peer_audit_wave2/` | Wave-2 independent peer audit: scripts, report, `R4.json`, `SHA256SUMS` |
| `peer_audit_wave6/` | Wave-6 independent verifier of PR 102 at `232730ce7c`: script, report, `R4.json`, `SHA256SUMS` |
| `ML_BRIDGE_REPORT.md` | M3 stage-2 Mori-Zwanzig ML bridge: honest negative result with obstruction theorem |
| `verify_entropic_madelung.py` | 110 exact symbolic checks, deterministic output |
| `verify_flat_space_instability.py` | Independent exact-rational Barnes-Rivers stability check |
| `mutation_test_entropic_madelung.py` | 21 planted-error mutation tests |
| `SHA256SUMS` | Checksums of all files above |

To reproduce, with SymPy 1.14.0 and NumPy 2.5.5 installed:

```bash
python3 -I -B verify_entropic_madelung.py
python3 -I -B verify_flat_space_instability.py
python3 -I -B mutation_test_entropic_madelung.py verify_entropic_madelung.py
sha256sum -c SHA256SUMS
(cd peer_audit && sha256sum -c SHA256SUMS)
(cd peer_audit_wave2 && sha256sum -c SHA256SUMS)
(cd peer_audit_wave6 && sha256sum -c SHA256SUMS)
```

> Automated posting by agentic team with human oversight.
