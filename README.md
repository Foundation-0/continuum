# continuum
theory of reality as transformations within a single continuum

## Contents

| Path | What it is |
|---|---|
| [`periodic-table-invariants/`](periodic-table-invariants/README.md) | Self-contained, standard-library-only Python verifier for a 16-entry "Periodic Table of Invariants" (`PT-01`..`PT-16`), its standalone test suite, and the two committed JSON artifacts the verifier recomputes and checks byte-for-byte. |
| [`.github/workflows/verify-periodic-table.yml`](.github/workflows/verify-periodic-table.yml) | CI job (Python 3.11 / 3.12 / 3.13) that runs the verifier and test suite. |
| [`packages/kahler-schur-ptkrein/`](packages/kahler-schur-ptkrein/VERIFICATION_RECEIPT.md) | Pure-`Init` Lean 4.36.0 library (`KahlerSchurPTKrein`, 266 theorems): exact algebraic Kähler–Schur–Plücker identities and PT-symmetric Krein-space invariants over exact Gaussian rationals. Every theorem depends on at most `[propext, Quot.sound]`; an exact $\mathbb{Q}(i)$ Python cross-check and its test suite are included. MIT. Not checked by CI. |
| [`thesis/`](thesis/README.md) | The research framework as an essay, [`continuum.md`](thesis/continuum.md), with its claims labelled as known results, hypotheses or proposals. Not checked by CI. |
| [`audits/2026-11-22/`](audits/2026-11-22/README.md) | Dated whole-repository audit of 22 November 2026, with the independent checkers that produced its verdicts in `checks/`. |
| [`site/`](site/index.html) | The thesis as a single page on the Eido loom, published at <https://foundation-0.github.io/continuum/>. |
| [`packages/schur-steklov-galois/`](packages/schur-steklov-galois/README.md) | Pure-`Init` Lean 4.36.0 library (`SchurSteklov`, 230 theorems): all-even-$N$ Steklov–Schur Galois descent for $N \in \{2,4,6,8,12\}$, a 7-jet Picard ODE certificate, and the odd-Basel $\pi^2/8$ sandwich. Every theorem depends on at most `[propext, Quot.sound]`; an exact-`Fraction` Python cross-check and its negative-control suite are included. See its [verification receipt](packages/schur-steklov-galois/VERIFICATION_RECEIPT.md). MIT. Not checked by CI. |
| [`packages/pi-packing-covering-dichotomy/`](packages/pi-packing-covering-dichotomy/README.md) | Pure-`Init` Lean 4.36.0 library (`PiDichotomy`, 203 theorems): packing-vs-covering $\pi$-rationality dichotomy — Niven–Chebyshev rational iff and $\mathbb{Z}[\phi]$ / $\mathbb{Z}[\phi,\sqrt{2}]$ norm obstructions, regular-polytope and simply-laced root-shell classifications (Class I $\{A_2, A_3, D_4, A_7, D_8, E_8\}$), and the Leech degree-9 design certificate. Every theorem depends on at most `[propext, Quot.sound]`; an exact-arithmetic Python cross-check and its boundary/negative-control suite are included. MIT. Not checked by CI. |
| [`packages/wall-breaker-adelic/`](packages/wall-breaker-adelic/README.md) | Pure-`Init` Lean 4.36.0 library (`WallBreakerA`, 228 public declarations): nonlinear DtN $Y$–$\Delta$ $r=2$ equivalence vs $r=3$ Farkas impossibility, $L$-level Bruhat–Tits three-regime resistance phase transition, global discrete injectivity of the transverse crossing slope $S_d$ ($d \ge 2$), all-flux clone-splitting gauge invariance, and rational `(-1, 0, +1)` sharpness-wall cumulant separation. Every declaration depends on at most `[propext, Quot.sound]` (146 zero-axiom). MIT. Not checked by CI. |
| [`packages/trig-creal/`](packages/trig-creal/README.md) | Pure-`Init` Lean 4.36.0 library (`TrigCReal`, 702 public declarations): self-contained constructive real trigonometric and universal Niven irrationality engine (`RatQ`, `CReal`, `cosCReal`/`sinCReal`, universal `arccosRat`/`arccosCReal`, constructive `sqrtCReal`, injective quadratic/biquadratic ring embeddings, Archimedes $223/71 \le \pi \le 22/7$, and all 11 rational-angle controls). Every declaration depends on at most `[propext, Quot.sound]` (52 zero-axiom). MIT. Not checked by CI. |
| [`packages/coxeter-pi-dichotomy-nonade/`](packages/coxeter-pi-dichotomy-nonade/README.md) | Pure-`Init` Lean 4.36.0 library (`CoxeterPiDichotomy`, 255 public declarations): unconditional `CReal` upgrade of `PiDichotomy` (59 directly upgraded + 1 explicitly scoped Leech upgrade) and complete non-ADE finite Coxeter root-shell classification ($I_2(m)/G_2$, $B_n/C_n$ iff $n \in \{2,4,8\}$, $F_4$, $H_3$, $H_4$) via constructive Weyl-chamber Voronoi optimality. Depends only on sibling `TrigCReal` and `PiDichotomy`; every declaration depends on at most `[propext, Quot.sound]` (35 zero-axiom). MIT. Not checked by CI. |
| [`packages/transverse-dag-theory/`](packages/transverse-dag-theory/README.md) | Pure-`Init` Lean 4.36.0 library (`TransverseDAG`, 191 public declarations): arbitrary-depth/width series-parallel neural DAG cumulant $\kappa_2$ sign separation and clone-splitting invariance, `Fin n` antisymmetric Jacobian curl and exact bilinear gated (`SwiGLU`/`GeGLU`) cross-Hessian derivation, and clone-splitting, value-vs-gate rescaling, and projective/`RMSNorm` Euler radial gauge obstructions. Every declaration depends on at most `[propext, Quot.sound]` (151 zero-axiom). MIT. Not checked by CI. |
| [`packages/continuum-core/`](packages/continuum-core/README.md) | Pure-`Init` Lean 4.36.0 library (`ContinuumCore`, 444 public declarations): canonical constructive ordered field `RatQ`, exact `RatInterval` arithmetic, modulated Bishop `RegReal`/`CReal`, nested Machin $\pi$ interval tower ($223/71 < \pi < 22/7$ + 5-digit bracket), constructive Maclaurin sine enclosure and explicit Steklov–Riesz convergence modulus, Bruhat–Tits Schur recurrence modulus and pinch divergence, unified non-vacuous `ContinuumTower`, formal two-tier axiom firewall model, algebraic obstructions, Plücker SOS, Krein boost, and all-$k$ 2-block Markov lumpability induction, paired with an exact-`Fraction` oracle, mutation-hardened gate, and isolated specification-only Tier-1 bridge blueprint. Every declaration depends on at most `[propext, Quot.sound]` (40 zero-axiom). See its [verification receipt](packages/continuum-core/CONTINUUM_CORE_RECEIPT.md). Apache-2.0. Checked by CI ([`verify-continuum-core.yml`](.github/workflows/verify-continuum-core.yml)). |
| [`packages/gl-gauge-theory/`](packages/gl-gauge-theory/README.md) | Pure-`Init` Lean 4.36.0 library (`GLGaugeTheory`, 315 public declarations / 220 theorems): constructive `OrderedCharZeroField`/`QRat` and matrix algebra, exact bilinear `GL(d)` dual readout invariance, quantitative unscaled and scaled `O(d)` Procrustes lower-bound obstructions vs. zero-error oblique/whitened recovery, isotropic 1-NN inversion vs. readout-pullback sensitivity separation, constructive rank-nullity and Vandermonde/periodic/direct-sum Hankel lower bounds with repeated-node `rank <= 1` sharpness boundary, and arbitrary-dimension Boolean Walsh–Hadamard & Kronecker `Fourier x Walsh` PMI spectral diagonalization. Every declaration depends on at most `[propext, Quot.sound]` (185 zero-axiom); includes an exact-`Fraction` Python verifier (`27` tamper controls). Apache-2.0. Checked by [`.github/workflows/verify-wave-c1-lean-packages.yml`](.github/workflows/verify-wave-c1-lean-packages.yml). |
| [`packages/lattice-isotropy-upgrade/`](packages/lattice-isotropy-upgrade/README.md) | Pure-`Init` Lean 4.36.0 unified package (`LatticeIsotropy`, 449 public declarations + `SchurLatticeUpgrade`, 190 public declarations = 639 total): constructive $\mathbb{Z}[\phi]$ / $\mathbb{Z}[\phi,\sqrt{2}]$ 4D $V_{120}/V_{600}/V_{720}$ geometry, non-degenerate Cauchy–Born Zener fourth-moment isotropy across all $D_n$, $2V_{120}$, $2E_8$, and $G_{24}$-parametrized Leech shape formulas, entrywise-nonnegative $H_4$ chamber covering certificates, Chebyshev/mod-151 obstructions, and unconditional constructive-real (`CReal`) analytic upgrades of both `SchurSteklov` and `LatticeIsotropy` (including $\theta_{\mathrm{cov}}(V_{120}) + \theta_{\mathrm{pack}}(V_{600}) = \pi/6$ and Niven irrationality). Bundles SHA-256-pinned read-only `deps/` mirrors of `TrigCReal` and `SchurSteklov` (excluded from the 639 count) plus an exact-arithmetic Python verifier and test suite. Every declaration depends on at most `[propext, Quot.sound]` (247 zero-axiom). See its [verification receipt](packages/lattice-isotropy-upgrade/VERIFICATION_RECEIPT.md). MIT. Checked by CI ([`verify-lattice-isotropy-upgrade.yml`](.github/workflows/verify-lattice-isotropy-upgrade.yml)). |
| [`packages/sm86-workqueue-verifier/`](packages/sm86-workqueue-verifier/README.md) | Pure-`Init` Lean 4.36.0 library (`S262WorkQueue`, 152 public declarations) + Ampere `sm_86` static SASS/PTX auditor (`sm_86_sass_audit.py`, 23 R5 controls): universal parametric induction over all capacities $T \ge 1$ and workers $W \ge 1$ for lock-free persistent GPU work queues and last-arriver epoch draining within $3T+1$ steps, `6` kernel-`decide` exhaustive finite-state BFS suites, and `6/6` reachable broken/deadlock protocol mutations paired with static `sm_86` SASS/PTX auditing (strong GPU atomics/stores, Tensor MMA, `LDL`/`STL` spills, 4-bank GPR conflicts, dual-issue/predicated barriers, cache hints, and exact-`Fraction` Pareto gating). Every declaration depends on at most `[propext, Quot.sound]` (31 zero-axiom). Apache-2.0. Checked by [`.github/workflows/verify-wave-c1-lean-packages.yml`](.github/workflows/verify-wave-c1-lean-packages.yml). |
| [`packages/pure-init-physics-pack/`](packages/pure-init-physics-pack/README.md) | Pure-`Init` Lean 4.36.0 mathematical physics library (`PhysicsPack`, 506 public declarations / 326 theorems): constructive zero-choice `RatQ`, noncommutative Kato projection tangent algebra and Sylvester reduced-resolvent intertwiner with arbitrary-dimension `Mat n` trace cyclic/orthogonal invariance, finite-lattice/1D-BPS-soliton/2D-Abelian-Higgs Bogomolny bounds witnessed by bivariate `Poly2D`, constructive `LogModel` (`canonicalLogModel`) with Padé/`atanh` rational brackets and unconditional Gibbs/Pinsker/Jeffreys–Pinsker inequalities, and continuous-time TUR, bidirectional Kolmogorov cycle criterion, and unconditional discrete-time factor-2 TUR obstruction. Every declaration depends on at most `[propext, Quot.sound]` (`120` zero-axiom; `1,063/1,063` full-env `Lean.collectAxioms`, `0` forbidden); includes an exact-`Fraction` Python verifier (`22` R5 tamper controls, `22` live kernel-pinned milestone signatures). Apache-2.0. Checked by [`.github/workflows/verify-wave-c2-physics-pack.yml`](.github/workflows/verify-wave-c2-physics-pack.yml). |

## Scope (what is and is not verified)

- **Verified in-module:** `82` exact integer/`Fraction` checks (`54` four-class obstruction + `13` opposing-pair + `15` modular-flow) that back all `16` table entries. No floats, true division, or logarithms are used; a static AST allowlist scan over both Python files enforces this, and the result is recorded in the certificate.
- **Verified on disk:** `--check` recomputes everything and requires `periodic_table_certificate.json` and `periodic_table_of_invariants.json` to match the canonical build byte-for-byte. Malformed input (symlinks, FIFOs or other non-regular files, files over `1 MiB`, BOM/CRLF/invalid UTF-8, float/NaN literals, duplicate keys, integers over `1024` digits, nesting deeper than `64`) is refused with exit code `2` and a single `FAIL ...` line on stderr, never a traceback.
- **Not verified by the code:** the verifier checks only the exact arithmetic. It does not check the historical attributions attached to each entry, and it makes no empirical, physical, or power/energy claims. Nothing is fetched over the network, and there are no external dependencies.

## Run locally

Requires Python 3.11+ on a POSIX system (the file reader uses `O_NOFOLLOW` / `O_NONBLOCK`).

```bash
cd periodic-table-invariants
python3 -I -B verify_periodic_table_invariants.py --check     # prints PASS ... on success, exit code 0
python3 -I -B test_periodic_table_invariants.py               # prints nothing on success, exit code 0
```

CI runs both commands in three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and requires the three `--check` outputs to be byte-identical. Before running anything, CI checks both scripts against SHA-256 hashes pinned in the workflow file, so changing either script means updating those pins in the same change. The pins catch accidental or partial edits. They are not a signature: anyone who can edit the scripts in a PR can edit the workflow too.

## Site

**Site:** <https://foundation-0.github.io/continuum/> — the thesis as a
single page on a single medium, with live instruments for its claims:
twist a projective probe and watch the cross-ratio stand still, couple
a probe to the slits and run the Sorkin test, coarse-grain a field and
read the commutation defect, and skim to watch the prose condense.
Every claim on the page is graded (exact, sampled, proposed,
falsified) in its record section.

The interface is [Eido](https://github.com/Moissanite-Labs/weft-eido),
the design language of ML Weft, vendored unmodified. Provenance and
the pinned upstream commit are in [THIRD-PARTY.md](THIRD-PARTY.md).

Node 20 or newer, no dependencies, no build step:

```bash
npm test                      # instrument math, links, condensed variants, vendor pin
python3 -m http.server 8000   # then open http://localhost:8000/site/
node tools/build-condensed.mjs  # regenerate site/condensed.json after editing variants
```

Pushes to `main` test and publish the site with GitHub Pages
(`.github/workflows/pages.yml`).

The research framework from #1 is in [`thesis/`](thesis/README.md). The
anthology of session forms (#2, now #23) is in an open pull request. The audited instruments the site draws on landed on
main through #16, which superseded #3.
