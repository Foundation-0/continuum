# Curvature Triad Witnesses (`CAT(-1)` / `CAT(0)` / `CAT(+1)` labels) & Sparse-Transform Crossover Simulations

Self-contained, CPU-only, pure-Python standard-library study and offline verifier covering:
1. **Curvature-triad witnesses (`CAT(-1)` / `CAT(0)` / `CAT(+1)` labels),** computed in zero-float exact rational arithmetic (`exact_triad_witnesses.py`).
2. **Live sparse-transform crossover simulations,** deterministic `float64` illustrations (dense correlated slab with `Had.16.3` + Activation-Gram error feedback; constructed cosine wave with `DCT-II`; constructed burst with Haar). The verifier recomputes every figure and checks it against a pinned value.

Figures from external datasets and models (olfactory spaces, Juno, Planck, GW150914, CHIME, NDBC, transformer SQNR tables and similar) are **not** computed or checked here. `STUDY_REPORT.md` section 4 lists them as not reproduced.

## Arithmetic Scope Transparency

- [`exact_triad_witnesses.py`](exact_triad_witnesses.py) uses **pure integer and `fractions.Fraction` arithmetic only** (`0` floats, `0` `math.*` imports, `0` `ast.Div` `/`, `0` bare `assert`s), enforced by AST verification in [`test_continuum_triad.py`](test_continuum_triad.py).
- [`verify_continuum_triad.py`](verify_continuum_triad.py) separates `exact_q_witnesses` from `live_stdlib_crossover_checks` (deterministic IEEE-754 `float64` simulations, no random numbers). The receipt has no empirical-dataset block. `overall_passed` is derived as `all(checks)`.

## Contents & Reproduction

| File | Role |
|---|---|
| [`exact_triad_witnesses.py`](exact_triad_witnesses.py) | Pure-$\mathbb{Z}/\mathbb{Q}$ (`0`-float) witnesses for `CAT(-1)` ($\delta=0$ on $\mathbb{Z}/8\mathbb{Z}$ vs $\delta=1$ on $C_4$, `78` Kozyrev eigenfunctions), `CAT(0)` ($\det G=-4$ tripod, $W(S)=P/2$, $R^4\ge n^9$), `CAT(+1)` ($S^3$ excess $+1/4, +4$, Euler $\chi=2$, Kirchhoff `1/2` vs `0`, Lindblad & Laplace), and orthogonal transforms |
| [`verify_continuum_triad.py`](verify_continuum_triad.py) | Deterministic offline verifier executing exact witnesses, live dense-vs-localized transform crossover simulations recomputed and checked against pinned values, derived `overall_passed`, and SHA-256 receipt parity |
| [`continuum_triad_receipt.json`](continuum_triad_receipt.json) | Canonical sealed JSON receipt (`payload_sha256` & `certificate_sha256`) |
| [`test_continuum_triad.py`](test_continuum_triad.py) | Assertion-free AST-hygiene, zero-leak, `O_NOFOLLOW` I/O, and R5 tamper-refusal suite, including must-fail tests for perturbed and nonsense figures (`0` stdout bytes on pass) |
| [`STUDY_REPORT.md`](STUDY_REPORT.md) | Report: exact witnesses, live simulations, and the list of figures not reproduced |

```bash
cd studies/curvature-triad-and-transform-crossover
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} verify_continuum_triad.py --check
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} test_continuum_triad.py
done
```
