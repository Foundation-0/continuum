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
| [`packages/isp-pure-init/`](packages/isp-pure-init/README.md) | Pure-`Init` Lean 4.36.0 constructive invariant-subspace, Krylov-obstruction, and unilateral shift operator library (`ISPPureInit`, 542 public declarations / 376 theorems): constructive zero-choice ordered rational field `RatQ` with finite vectors, matrices, inner product, transpose adjointness, matrix powers, and polynomial evaluation; constructive `Subspace n` and `Lat(T)` lattice closure, Lomonosov commutant invariance, commuting-involution projection splitting (`Z^2 +- XZ = 2 X^2 E_+-`), exact block-triangular reduction and block-diagonal reducing equivalences, and rational 2D rotation irreducibility (`Lat(rotMat2) = {bot, top}`); constructive Krylov subspaces `K_m(T, v)`, general 2D and 3D companion/diagonal Cayley–Hamilton, exact 2D and 3D cyclic-vector determinant dichotomies, constructive cross-product non-cyclic witnesses, complete nilpotent `J_3` unichain lattice classification (`4` nested subspaces, no 5th arbitrary subspace, no invariant complement for `span{e_0}`), contrasted with `2^3 = 8` coordinate invariant subspaces for normal `diag3`; and constructive finitely-supported sequence space `c_00(Q)` (`SeqQ`) with unilateral right/left/weighted shifts (`R^* = L`, isometry, `[L, R] = P_0 != 0`), Beurling-type strictly descending non-reducing tail chain `T_k = im(R^k)`, and exact finite-support zero-eigenvalue obstructions (strict finite-dimensional and `c_00(Q)` scope; zero $\ell^2$ completeness claim). Every declaration depends on at most `[propext, Quot.sound]` (`58` zero-axiom; `906/906` full-env `Lean.collectAxioms`, `0` forbidden); includes an exact-`Fraction` Python verifier (`31` live kernel-pinned milestone signatures, `4` R5 scientific controls, `27` tamper controls). Apache-2.0. Checked by [`.github/workflows/verify-wave-c5-isp-pure-init.yml`](.github/workflows/verify-wave-c5-isp-pure-init.yml). |
| [`packages/trig-creal/`](packages/trig-creal/README.md) | Pure-`Init` Lean 4.36.0 library (`TrigCReal`, 702 public declarations): self-contained constructive real trigonometric and universal Niven irrationality engine (`RatQ`, `CReal`, `cosCReal`/`sinCReal`, universal `arccosRat`/`arccosCReal`, constructive `sqrtCReal`, injective quadratic/biquadratic ring embeddings, Archimedes $223/71 \le \pi \le 22/7$, and all 11 rational-angle controls). Every declaration depends on at most `[propext, Quot.sound]` (52 zero-axiom). MIT. Not checked by CI. |
| [`packages/coxeter-pi-dichotomy-nonade/`](packages/coxeter-pi-dichotomy-nonade/README.md) | Pure-`Init` Lean 4.36.0 library (`CoxeterPiDichotomy`, 255 public declarations): unconditional `CReal` upgrade of `PiDichotomy` (59 directly upgraded + 1 explicitly scoped Leech upgrade) and complete non-ADE finite Coxeter root-shell classification ($I_2(m)/G_2$, $B_n/C_n$ iff $n \in \{2,4,8\}$, $F_4$, $H_3$, $H_4$) via constructive Weyl-chamber Voronoi optimality. Depends only on sibling `TrigCReal` and `PiDichotomy`; every declaration depends on at most `[propext, Quot.sound]` (35 zero-axiom). MIT. Not checked by CI. |
| [`packages/transverse-dag-theory/`](packages/transverse-dag-theory/README.md) | Pure-`Init` Lean 4.36.0 library (`TransverseDAG`, 191 public declarations): arbitrary-depth/width series-parallel neural DAG cumulant $\kappa_2$ sign separation and clone-splitting invariance, `Fin n` antisymmetric Jacobian curl and exact bilinear gated (`SwiGLU`/`GeGLU`) cross-Hessian derivation, and clone-splitting, value-vs-gate rescaling, and projective/`RMSNorm` Euler radial gauge obstructions. Every declaration depends on at most `[propext, Quot.sound]` (151 zero-axiom). MIT. Not checked by CI. |
| [`packages/gl-gauge-theory/`](packages/gl-gauge-theory/README.md) | Pure-`Init` Lean 4.36.0 library (`GLGaugeTheory`, 315 public declarations / 220 theorems): constructive `OrderedCharZeroField`/`QRat` and matrix algebra, exact bilinear `GL(d)` dual readout invariance, quantitative unscaled and scaled `O(d)` Procrustes lower-bound obstructions vs. zero-error oblique/whitened recovery, isotropic 1-NN inversion vs. readout-pullback sensitivity separation, constructive rank-nullity and Vandermonde/periodic/direct-sum Hankel lower bounds with repeated-node `rank <= 1` sharpness boundary, and arbitrary-dimension Boolean Walsh–Hadamard & Kronecker `Fourier x Walsh` PMI spectral diagonalization. Every declaration depends on at most `[propext, Quot.sound]` (185 zero-axiom); includes an exact-`Fraction` Python verifier (`27` tamper controls). Apache-2.0. Checked by [`.github/workflows/verify-wave-c1-lean-packages.yml`](.github/workflows/verify-wave-c1-lean-packages.yml). |
| [`packages/sm86-workqueue-verifier/`](packages/sm86-workqueue-verifier/README.md) | Pure-`Init` Lean 4.36.0 library (`S262WorkQueue`, 152 public declarations) + Ampere `sm_86` static SASS/PTX auditor (`sm_86_sass_audit.py`, 23 R5 controls): universal parametric induction over all capacities $T \ge 1$ and workers $W \ge 1$ for lock-free persistent GPU work queues and last-arriver epoch draining within $3T+1$ steps, `6` kernel-`decide` exhaustive finite-state BFS suites, and `6/6` reachable broken/deadlock protocol mutations paired with static `sm_86` SASS/PTX auditing (strong GPU atomics/stores, Tensor MMA, `LDL`/`STL` spills, 4-bank GPR conflicts, dual-issue/predicated barriers, cache hints, and exact-`Fraction` Pareto gating). Every declaration depends on at most `[propext, Quot.sound]` (31 zero-axiom). Apache-2.0. Checked by [`.github/workflows/verify-wave-c1-lean-packages.yml`](.github/workflows/verify-wave-c1-lean-packages.yml). |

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
