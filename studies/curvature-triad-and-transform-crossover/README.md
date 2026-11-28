# Universal Curvature Triad (`CAT(-1)` $\leftrightarrow$ `CAT(0)` $\leftrightarrow$ `CAT(+1)`) & Sparse-Transform Crossover Law

Self-contained, CPU-only, pure-Python standard-library study and offline verifier unifying:
1. **Universal Metric-Curvature Triad (`CAT(-1)` $\longleftrightarrow$ `CAT(0)` $\longleftrightarrow$ `CAT(+1)`),** certified in zero-float exact rational arithmetic (`exact_triad_witnesses.py`) alongside empirical olfactory, planetary, and orbital stress tests.
2. **Non-Acoustic Multi-Domain Field Continuum (`9/9` Public Datasets at `p < 0.01`),** spanning cosmology, gravitational waves, ocean wave turbulence, planetary rings, magnetospheric induction, paleoclimate persistence, reticulated leaf venation, and 2D morphogenesis.
3. **Universal Sparse-Transform Crossover Law,** separating dense correlated weight slabs & rank-1 sinks (where global mixing `Had.16.3` / $H_{64}$ + Activation-Gram Error Feedback dominates) from continuous/localized physical & KV trajectories (where `DCT-II` / `Slepian DPSS` / `Kozyrev-Haar` dominate).

## Arithmetic Scope Transparency

- [`exact_triad_witnesses.py`](exact_triad_witnesses.py) uses **pure integer and `fractions.Fraction` arithmetic only** (`0` floats, `0` `math.*` imports, `0` `ast.Div` `/`, `0` bare `assert`s), enforced by AST verification in [`test_continuum_triad.py`](test_continuum_triad.py).
- [`verify_continuum_triad.py`](verify_continuum_triad.py) explicitly separates `exact_q_witnesses` from `live_stdlib_crossover_checks` and `empirical_continuum_benchmarks` (which use IEEE-754 `float64` statistics and deterministic simulations).

## Contents & Reproduction

| File | Role |
|---|---|
| [`exact_triad_witnesses.py`](exact_triad_witnesses.py) | Pure-$\mathbb{Z}/\mathbb{Q}$ (`0`-float) witnesses for `CAT(-1)` ($\delta=0$ on $\mathbb{Z}/8\mathbb{Z}$ vs $\delta=1$ on $C_4$, `78` Kozyrev eigenfunctions), `CAT(0)` ($\det G=-4$ tripod, $W(S)=P/2$, $R^4\ge n^9$), `CAT(+1)` ($S^3$ excess $+1/4, +4$, Euler $\chi=2$, Kirchhoff `1/2` vs `0`, Lindblad & Laplace), and orthogonal transforms |
| [`verify_continuum_triad.py`](verify_continuum_triad.py) | Deterministic offline verifier executing exact witnesses, live dense-vs-localized transform crossover simulations, empirical consistency checks, and SHA-256 receipt parity |
| [`continuum_triad_receipt.json`](continuum_triad_receipt.json) | Canonical sealed JSON receipt (`payload_sha256` & `certificate_sha256`) |
| [`test_continuum_triad.py`](test_continuum_triad.py) | Assertion-free AST-hygiene, zero-leak, `O_NOFOLLOW` I/O, and R5 tamper-refusal suite (`0` stdout bytes on pass) |
| [`STUDY_REPORT.md`](STUDY_REPORT.md) | Full mathematical & empirical report |

```bash
cd studies/curvature-triad-and-transform-crossover
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} verify_continuum_triad.py --check
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} test_continuum_triad.py
done
```
