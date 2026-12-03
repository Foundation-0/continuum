# ISPPureInit: Constructive Invariant Subspace & Non-Normal Shift Theory in Pure-`Init` Lean 4.36.0

`ISPPureInit` is a zero-dependency, Pure-`Init` Lean 4.36.0 formalization (`packages = []`, zero Mathlib, zero `Float`, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`) of constructive finite-dimensional and finitely-supported sequence-space invariant-subspace, cyclic-vector, Krylov-obstruction, and unilateral shift operator theory, paired with an exact-rational (`int`/`Fraction`, zero-float) Python verification harness.

## Strict Mathematical Scope

All theorems in `ISPPureInit` operate strictly within constructive finite-dimensional rational vector spaces (`Vec n := Fin n -> RatQ`, `Mat m n`) and the constructive finitely-supported sequence space `c_00(Q)` (`SeqQ := Quot PreSeqQ.eqv`), using only the core Lean axioms `{propext, Quot.sound}` (`0` `Classical.choice`).

This repository makes **no claim** of infinite-dimensional Hilbert/Banach space completeness ($\ell^2$ norm closure, Enflo/Read counterexamples, or Fundamental Theorem of Algebra over $\mathbb{C}$). In fact, `ShiftSequenceOperator.lean` explicitly highlights the algebraic boundary between `c_00(Q)` and $\ell^2$: over `c_00(Q)`, the unilateral left shift `L` has `ker(L) = span{e_0}` at `lambda = 0` and no nonzero finitely-supported eigenvectors for any `lambda != 0`, whereas in $\ell^2$ geometric sequences `(1, lambda, lambda^2, ...)` yield an open disk of eigenvalues.

## Lean 4.36.0 Library Layout (`542` Public Declarations / `376` Theorems)

| Module | Public Decls | Theorems | Summary |
|---|---:|---:|---|
| `lean/ISPPureInit/RatQ.lean` | 258 | 178 | Constructive ordered rational field `RatQ`, finite sums `finSum`, `Vec n`, `Mat m n`, inner product `dot`, `normSq`, transpose adjointness, `matPow`, and `polyEvalMat` |
| `lean/ISPPureInit/InvariantSubspaceLattice.lean` | 92 | 66 | Constructive `Subspace n`, lattice closure of `Lat(T)` (`inter`, `sum`, `ker(p(T))`, `im(p(T))`, `U^perp` under `T^T`), Lomonosov/commutant invariance (`ker(S - lambda I)`, `im(S - lambda I)`), commuting involution projection splitting (`Z^2 +- XZ = 2 X^2 E_+-`), exact block-triangular reduction equivalence (`P^-1 T P`), and rational 2D rotation irreducibility (`rotMat2 = [[0,-1],[1,0]]` has zero rational 1D/proper invariant subspaces) |
| `lean/ISPPureInit/CyclicKrylovObstruction.lean` | 82 | 61 | Constructive Krylov subspaces `K_m(T, v)`, 2D Cayley-Hamilton, exact 2D and 3D cyclic-vector determinant dichotomies (`IsCyclic T v <-> det != 0`), constructive cross-product non-cyclic proper invariant subspace witnesses, 3D companion Cayley-Hamilton, complete unichain lattice classification for nilpotent `J_3` (`4` nested subspaces, no 5th arbitrary subspace, no invariant complement for `span{e_0}`), contrasted with `2^n` (`8` for `n = 3`) coordinate invariant subspaces for normal diagonal operators |
| `lean/ISPPureInit/ShiftSequenceOperator.lean` | 110 | 71 | Constructive `c_00(Q)` (`SeqQ`), right shift `R`, left shift `L`, weighted shifts `W_w` / `W_w^*`, rank-1 projection `P_0`, exact adjoint (`R^* = L`) and isometry (`||Rx||^2 = ||x||^2`), left-inverse / non-invertibility (`L o R = id`, `R o L = I - P_0 != id`), rank-1 commutator non-normality (`[L, R] = P_0 != 0`), Beurling-type strictly descending tail invariant chain `T_k = im(R^k)`, and exact zero-eigenvalue obstruction over `c_00(Q)` |
| `lean/VerifyAxioms.lean` | — | — | Live 1-to-1 `#print axioms` audit for all 542 public declarations |

## Verification & Standalone Regeneration

Requires Lean `4.36.0` (`lean`, `lake` on `PATH`) and Python `3.11+` (standard library only, CPU-only).

Run full live verification and 31 R5 scientific/tamper controls (three isolated Python modes):

```bash
python3 -I -B verify_isp_pure_init.py --check --test
python3 -I -O -B verify_isp_pure_init.py --check --test
python3 -I -B -W error verify_isp_pure_init.py --check --test
```

When copying this directory standalone without parent workspace anchors, regenerate the standalone verdict and report before running `--check --test`:

```bash
python3 -I -B verify_isp_pure_init.py --standalone --generate --check --test
```

## License

Apache License 2.0. See `LICENSE`.
