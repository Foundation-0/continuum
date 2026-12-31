# Kerr-Newman fourth bounce replication

This study is an independent replication of the third- and fourth-peak clock-wall results for the charged, spinning black hole interior in units G = c = M = 1. It uses a separate cosine-collocation initial surface, a different spatial discretisation and a direct evolution code shared with no other package.

It answers open items from the peer check of PR 102: the grid discrepancy in test T5, the two unresolved cases at E_c = 100, the normalisation of the momentum constraint, and the curvature floor rule.

It also proves that the extra linear term in the printed auxiliary action is unavoidable, that the matrix logarithm can grow without bound even when every trace is constant, and that bounded scalar curvature does not bound the full spatial Ricci norm.

## Findings

At (Q, a, E_c) = (0.9, 0.1, 30) the largest difference between 640 and 800 points across the seven registered tests T1 to T7 is 0.0495%. The spatial curvature ratio from phase 2.1 to 2.5 is 0.640452 on the finer grid. All six fourth-peak observables agree within 1% with the earlier results for the low-spin wall 1 and both high-spin wall 0.3 controls.

The two direct runs at (0.9, 0.1, 100) reach zero expansion but lose charge and angular momentum. Their crossing times are diagnostic only and the case remains open.

Five frozen replication targets in `PREREGISTRATION.json` cover tests at wall 0.31 and two curvature ratios. Four pass locally. The wall 100 ratio remains open.

## Layout

| File | |
|---|---|
| `REPORT.md` | the full report: direct results, controls, the auxiliary obstruction, the curvature counterexample, the first-minimum check, and the five frozen predictions |
| `evolution.cpp`, `build_fast.py` | the solver, a C++17 direct evolution code |
| `initial.py` | collocates the strong Euler equation for the initial maximal slice |
| `first_minimum.py` | the rotating first-minimum expansion and finite-part quadrature |
| `replay.py` | rebuilds and reruns stored trajectories |
| `symbolic_crosscheck.py`, `symbolic.json` | the separate symbolic and quadrature check |
| `verify_bounce4.py` | the standard-library verifier: rational witnesses, saved grid comparisons, file hashes |
| `mutate_bounce4.py`, `mutations.json` | the negative controls: 200 mutations, all killed |
| `run_r4.py`, `R4.json` | the three-mode parity record |
| `PREREGISTRATION.json` | the five frozen replication targets with inclusive bands and kill gates |
| `anchors.json`, `audit.json`, `experiments.json`, `first_minimum.json`, `sources.json`, `surface.json`, `witnesses.json` | comparison data, recorded results, provenance and certificates |
| `runs/` | 77 stored run histories |
| `verification/AUDIT_LOG.md` | observations and exclusions |
| `SHA256SUMS` | checksums of every file above |

## Reproduce

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_bounce4.py
python3 -I -B mutate_bounce4.py
python3 -I -B run_r4.py
```

The verifier needs only the Python standard library. The optional evolution replay needs a C++17 compiler. The optional symbolic check needs SymPy and mpmath.

## Limits

All numerics are floating point. There is no proof of global convergence, and the inter-grid tables are differences between grids, not error bars. The calculations concern a prescribed clock and two spatial symmetries. Neither long-time stability nor physical selection of this continuation follows from a finite sequence of peaks. The two high-spin E_c = 100 crossings remain unresolved. Not peer reviewed.
