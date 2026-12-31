# WHY PEEL: NS388 Papers III-V and Continuum Independent Audit

**Role:** independent exact oracle, falsifier, final sealer.
**Scope:** both verification streams (Papers III-V discrete operators; continuum
coarse-graining bridge) plus the raw preprint sources they cite.
**Method:** zero-shared-code re-derivation in pure `int`/`Fraction` Python
(`verify_ns388_p345_independent.py`, 294 checks, matched nulls throughout).

## Why peel

Every claim arrives wrapped in layers: report MD, verification
script, raw source. Trust is never inherited downstream. Each layer was peeled
back to the raw `.tex` and re-derived independently; a claim survives only if
it survives all four sieves below. Two bug classes were found and
fixed by peeling: vacuous checks that pass under false claims, and report
transcriptions that dropped load-bearing hypotheses.

## T1: Provenance sieve (claim to raw source, verbatim)

- Papers III-V: every `.tex` line citation spot-checked **verbatim confirmed**,
  including `sqrt(m)` sublinear gain (III:383-385: the `.txt` OCR had mangled
  it; the original report was right), residual exponents `exp(-S^1.118)`,
  `exp(-S^1.116)exp(S^1.105)` (III:630-640), return operator `||B^2||<=C0*delta<1/2`
  (III:2837-2842), 88-dim (III:494-502), 16 readings (III:270-271), energy

  identity (III:459-462), Couette (III:534-539, 574-578), Leray symbol
  (III:613-619); IV: Type I rate (79-80), viscosity reduction (129-130), log
  corollary (209-215), clock `E=(1-n^-2)^-1` (1374-1380), direct transfer
  (1481-1494), dimension sums (1505-1512), truncation (1522-1528); V: ray
  identity (77-79), `beta_h` (128-139), units/dilation/return (233-244), pose

  dimension (252), spectral counts (273-283), kick threshold (300-303).
- Continuum: mod-10007 certificate confirmed (III:3122, table 3135-3137:
  d=4785/2802/5721); equilibrium draft located and its theorems confirmed
  (README restricts the entropy-gain identity to **permutations**);
  thesis `delta_emg` confirmed as an unexecuted proposal only.
- Result: **no fabricated citations found in either stream.**

## T2: Discrimination sieve (every check must kill mutants)

- Papers script v1 had 10+ vacuous checks: `P4-11` integer trivia passing under the
  WRONG scaling direction; `P5-03` reflexive `eq(l*m, l*m)`; `P3-13` circular
  (constructs `B_in`, then verifies its own construction: passes under a
  mutated law sign); `P3-02` `m*m>m` cannot discriminate `sqrt(m)` from
  linear `m`; `P3-06` tautological expansion; `P5-01/02/10`, `X-01/02`.

- Papers script v2 (upgraded after audit): mutant-killers verified present and running
  (off-diagonal sign flip, wrong exponent, non-symmetric S, wrong peak time,
  sqrt-vs-linear ratio discrimination, exact n>=7 threshold test). 37/37 PASS,
  3-mode byte-identical, 0 B stderr.
- Continuum: checks are discriminating (D2 equality vs D4 strict case; H1

  crossover pinned to n*=6; H6 explosion ratio pinned to an exact fraction).
- This oracle caught 12 of its OWN derivation bugs during construction
  (surrogate ties, wrong expected formula, wrong witness vector, inverted NULL
  logic): the sieve works only because nulls are matched.

## T3: Boundary sieve (thresholds tested at and beyond the edge)

- Ratio `2/n` series: diverges at n=2 (denominator 0) and n=1 (ratio 2);
  ratio `2/n^2` diverges at n=1. Convergence iff n>2 / n>=2 respectively.
- Shear generator: growth iff `|1-bk| < E_k`; **marginal (g=0) at equality**;
  oscillation beyond. Boundary inclusion falsified.
- Neumann inversions: strict `<1/4` / `<1/2` thresholds; p=1/4 converges

  (sum 4/3) but fails the strict reading: margin recorded; p=1 diverges.
- Direct transfer: `(1/n)*168/25 < 1` iff n>=7 exactly; n=6 violates
  (28/25>1); paper's n>=8 is sufficient and conservative: hypothesis is
  load-bearing and was restored to the report.
- Truncation monotonicity: decreasing iff `r < q/(q+1)`; equality at the
  boundary; hypotheses `b<a/2`, `b>2a` load-bearing.

- Critical-norm log claim: for `R < sqrt(h)`, `log(R/sqrt(h)) < 0` while a
  norm^q >= 0: claim impossible outside `K*sqrt(h) <= R <= 1`.
- Residual vs growth: `exp(-S^1.116)exp(S^1.105) -> 0` only for S>1; for
  0<S<1 the product exceeds 1 (verified exactly via cleared integer powers).
- Entropy-gain identity: **fails for non-invertible Phi**: exact

  counterexample (collapse map on uniform Z/4: gain = -ln 2 < 0, D = ln 2);
  the permutation hypothesis is load-bearing.
- G-instance ratchet: amplification 9/4 (shear) and 5/4 (total) is a
  **one-step non-normal transient**: shear2 trajectory 1/2, 9/8, 1/32, ...
  decays below initial from t=2 (eigenvalues ±1/2 exact); any "sustained
  ratchet" reading is falsified.

- Viscosity scaling: multiplies viscosity and amplitude by lambda, DIVIDES
  lifespan; both wrong directions falsified exactly.

## T4: Exactness / no-smuggling sieve

- All three scripts: zero float literals in code, zero bare asserts,
  3-mode byte-identical stdout (`-I -B`, `-I -O -B`, `-I -B -W error`),
  0 B stderr in all modes, no `__pycache__` (PYCACHE=0). Re-run independently
  by this oracle, not trusted from upstream reports.
- Matched nulls: every positive check in this oracle carries a paired NULL
  control that must be detected as negative.

- NO_FORCED_LINK registers honored: PDE existence/blowup, H^3 openness,
  ancient mild solutions, transcendental `e^{-k}` decay (rational surrogates
  used), real fractional powers of n (only cleared integer-power comparisons
  are exact), spectral values N_+=4/N=8 (infinite-dimensional), the draft's
  sharper `||R mu||_1 <= sqrt(2D)` bound (rational vs log-sum is not decidable

  by unique factorization in pure int/Fraction), and the sustained-ratchet
  reading of instance G.
- Leak scan: all audit files free of host paths, internal campaign IDs, and
  tool/model names.

## Verdict

| Stream | Claims | Citations | Check strength (post-upgrade) | Status |
|---|---|---|---|---|
| Papers v2 | most TRUE | all verbatim | discriminating (mutant-killing) | SEALED |
| Continuum | TRUE (with qualifications) | confirmed | discriminating, pinned values | SEALED |
| This oracle | 294/294 PASS | n/a | matched nulls, self-falsifying | SEALED |

Qualifications recorded, not hidden: G-instance transient (not sustained)
amplification; permutation-only entropy-gain identity; sqrt(2D) bound outside
pure exact arithmetic; P5-05 spectral values analytic. None invalidates the
verified discrete cores; all are demarcated NO_FORCED_LINK.
