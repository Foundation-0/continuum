# Three-equilibrium certificates for mass-action reaction networks, exact to the bit

A bistable switch is a claim about roots: two stable steady states separated by an
unstable one, and nothing else hiding on the positive line. This study makes that
claim certifiable in exact arithmetic, because the floating-point version of the
same claim can fail silently near a cusp. We exhibit a closed Schlogl-type switch
whose steady-state cubic has three distinct positive roots and a strictly positive
discriminant, yet whose monic discriminant is below binary64 machine epsilon
(2^-52): a naive binary64 Sturm evaluation counts one positive root where exact
rational arithmetic certifies three. The trap is not a curiosity; it is the reason
every certificate here is issued over exact integers or exact `Fraction`s, with
floats confined to the deliberately fragile baseline that demonstrates the failure.

The framing is the three-equilibrium bound for mass-action reaction networks —
Tang and Zhang's classification of 375 minimal quadratic zero-one networks
([arXiv:2608.01116](https://arxiv.org/abs/2608.01116)) and Tatsuhiko
Takimoto's computer-assisted certification of that bound (alphaXiv preprint
[`2611.three-equilibrium-bound-375-reaction-networks`](https://www.alphaxiv.org/abs/2611.three-equilibrium-bound-375-reaction-networks))
— alongside Feinberg's deficiency-zero uniqueness theorem. Deficiency-1
autocatalytic switches (Schlogl-type) can carry three positive steady states per
stoichiometric compatibility class; matched deficiency-0 weakly-reversible
networks carry exactly one. We certify both sides of that divide, and we audit
the certifier itself against adversarial forgeries.

## What is certified

- **Bistable witnesses.** The open Schlogl switch and a closed switch with
  conservation law `x + y = c` both have steady-state roots exactly 1, 2, 3,
  Descartes sign variations 3, cubic discriminants 4 and 64 respectively, and the
  stable/unstable/stable Jacobian sign pattern.
- **Deficiency-zero nulls.** A reversible Michaelis-Menten chain and an
  autocatalytic `A + X <-> 2X` network each carry exactly one positive equilibrium
  and receive no bistability certificate. The universal algebraic core is proved
  in Lean: a single-sign-change linear balance `a*x = b` with `a > 0` has at most
  one solution, and an all-positive linear form has no positive root.
- **Routh-Hurwitz sign certificates.** Exact sign witnesses for 2-D and 3-D monic
  characteristic polynomials, including the 3-D condition `a2*a1 - a0 = 60 > 0`.
- **The binary64 cusp trap.** At `eps = 1/100000000` the closed switch with steady
  states 1, 2, 2+eps has exact cubic discriminant
  `10000000200000001 / 10^32 > 0` and three exact positive roots, while the
  cleared monic discriminant `(N+1)^2 / N^4` satisfies `2^52 * (N+1)^2 < N^4`
  (proved in Lean over the integers), so it vanishes below binary64 resolution.
  The primitive integer cubic is `[-400000002, 800000003, -500000001, 100000000]`.
- **A monostable control.** The Goldbeter-Koshland futile cycle has exactly one
  physical flux root in its admissible interval, despite three Descartes
  variations: the upper bound is not the count.

## Adversarial audit

From a distinct-coefficient bistable witness we generate 65 corruptions (sign
flips, leading-coefficient and conservation-law scalings, coefficient shuffles,
near-cusp perturbations). 64 are forgeries and all 64 are rejected; one shuffle
happens to remain genuinely bistable and is correctly certified, not counted as a
false accept. False accepts: 0. False bistability certificates on deficiency-0
nulls: 0. Ground truth is the exact Sturm plus Routh-Hurwitz computation, never
the claimed certificate.

## Layout

- `python/verify_crnt_roots.py` — exact-`Fraction` certifier: Descartes, Sturm,
  rational-root isolation, Routh-Hurwitz, cusp scan, mutant ablation. No floats in
  the exact path; no bare `assert` (failures raise or exit nonzero).
- `src/crnt_sturm_cert.c` — strict C11 (`-pedantic -Wall -Wextra -Werror`) integer
  bridge over `__int128`: Descartes, Sturm, cubic/quartic discriminants,
  Routh-Hurwitz signs. All products are formed in 128-bit operands, so no
  widening-multiplication hazard exists.
- `tests/test_crnt_roots.py` — assertion-free boundary and must-fail suite,
  including the tri-mode C cross-check.
- `lean/CrntThreeEquilibriumCert.lean` — pure-`Init` Lean 4.36.0 formalization
  (imports `Init.Data.Int.Basic` and `Init.Data.List.Basic` only; zero Mathlib,
  zero `sorry`). 20 theorems: 17 depend on no axioms at all; the three universal
  statements depend on `propext` only, the standard pure-`Init` footprint, with
  zero `Classical.choice` and zero `sorryAx`.
- `fixtures/` — the 57-vector integer battery, its exact expected answers, and
  `verification.json` with every witness and ablation count.

## Verification

The C bridge is bit-exact with Python across `-I -B`, `-I -O -B` and
`-I -B -W error` on all 57 vectors. The `-O3` benchmark runs at roughly 3x10^8
Descartes checks/s (floor 2x10^7); the `-O1 -fsanitize=address,undefined` build
passes the same battery and self-test cleanly. `leanchecker --fresh` re-checks
the compiled module with exit code 0.

```sh
make check    # Python --check, emit battery, C self-test, bit-exact diff
make test     # boundary / must-fail / tri-mode suite
make bench    # throughput (20M checks/s floor enforced)
make san      # ASan + UBSan self-test and battery
make lean     # lake build + leanchecker --fresh
```

## Scope

This is a certificate study, not a synthesis procedure: it decides root counts
and stability signs for the 1-D mass-action reductions it constructs, and it
demonstrates one concrete binary64 failure mode with an exact witness. The Lean
file certifies the integer core (discriminants, Descartes counts, bracket signs,
the cusp inequality, and the universal uniqueness obstruction); the rational
Sturm machinery and the network models live in the exact Python verifier, with
the C11 bridge carrying the integer battery.

## Licence

Code, Lean proofs, tests, Makefile, and fixtures are licensed under the [MIT License](LICENSE). Prose and documentation in this study are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
