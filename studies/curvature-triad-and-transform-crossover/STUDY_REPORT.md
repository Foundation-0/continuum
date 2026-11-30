# Curvature Triad Witnesses and Sparse-Transform Crossover Simulations

## 1. Universal Metric-Curvature Triad (`CAT(-1)` $\longleftrightarrow$ `CAT(0)` $\longleftrightarrow$ `CAT(+1)`)

| Curvature Class | Exact $\mathbb{Z}/\mathbb{Q}$ Witness (`0` Floats) |
|---|---|
| **`CAT(-1)` Negative / Ultrametric** | $2$-adic $\mathbb{Z}/8\mathbb{Z}$ Gromov $\delta = 0$ vs cycle $C_4$ $\delta = 1$; `78` Vladimirov–Kozyrev $2$-adic eigenfunctions; Haytham–Khayyam hyperbolic cosine $+5/16 > 0$ |
| **`CAT(0)` Flat Euclidean** | Unit-arm tripod $\det(G) = -4$, $v^\top G v = -3$, CN slack `2`, ratio `9/4`; pointwise Cauchy directional width $W(S) = P/2$ on `(3,4,5)`, `(5,12,13)`, `(7,24,25)` (`ratio = 2`); real-tensor floor $R^4 \ge n^9$ (`19,684 > 81^{9/4} = 19,683`) |
| **`CAT(+1)` Positive ($S^3$ & $S^2$)** | Unit-quaternion $S^3$ CN excess violations $+1/4$ (orthogonal) & $+4$ (antipodal) in $(\pi/2)^2$ units; Euler $\chi = 2$ polyhedra; Kirchhoff `1/2` vs `0` loop survival; Kepler/Lindblad cube-square brackets & Laplace `1:2:4` residual `0` (`phase = 1/2` turn) |

Every entry above is computed in exact integer and `fractions.Fraction` arithmetic by `exact_triad_witnesses.py` and re-checked by `verify_continuum_triad.py --check`. Limits: the `+4` S^3 excess uses one chosen midpoint of an antipodal pair, so it is not a curvature invariant; the finite metrics are not geodesic spaces, so `CAT(k)` is not defined for them; and no witness checks a `CAT(k)` comparison-triangle inequality. The `CAT` labels name the model geometry each witness is drawn from.

---

## 2. Live Transform-Crossover Simulations (constructed illustrations)

`verify_continuum_triad.py` computes these in deterministic IEEE-754 `float64`, with no random numbers, using only the standard library. Each figure is pinned in `EXPECTED_LIVE_FIGURES` with a tolerance of `0.005 dB`, the verifier recomputes it on every `--check`, and `test_continuum_triad.py` fails if any of them is perturbed or if this report stops stating it. The signals are constructed to favor the transform being shown (the cosine wave is two DCT-II basis rows, the burst is four spikes inside one Haar support), so these are illustrations of the mechanism and are not evidence for a general law.

| Setup (4-bit unless noted) | Baseline | Candidate | Lift |
|---|---:|---:|---:|
| Dense correlated slab, rank-1 sink covariance, 8 groups of 16 columns: contiguous 4-bit groups vs `Had.16.3` + Activation-Gram error feedback (SQNR dB) | `25.7749` | `40.1212` | `+14.3463` |
| Constructed 2-component cosine wave, `d=16`: Sylvester-16 vs `DCT-II` (SQNR dB) | `17.9614` | `34.1810` | `+16.2196` |
| Constructed 4-spike burst, `d=16`, 2-regime 6-bit/2-bit: Sylvester-16 vs Haar (SQNR dB) | `25.5990` | `33.5406` | `+7.9416` |

Gates enforced by the verifier: dense-slab lift above `8 dB`, DCT-II lift above `4 dB`, Haar lift above `4 dB`. The receipt records the result of every gate in `checks`, and `overall_passed` is `all(checks)`.

---

## 3. What the receipt covers

`continuum_triad_receipt.json` holds the exact witnesses, the live figures above, and `checks`: ten named checks over the exact values and thirteen over the live figures (pins, gates, and no extra or missing keys). `overall_passed` is derived from them. A receipt whose `overall_passed` is not `all(checks)`, or whose figures differ from a fresh recomputation, is refused.

---

## 4. Figures not reproduced by this PR

An earlier revision of this study stated figures from external datasets and models. This PR contains no data, loaders, statistics, permutation tests, model runs or input digests for any of them. They could not be reproduced, so they have been removed from the receipt, the verifier, this report and the README. They are claims, not results of this PR, and they must not be cited as verified by it. The earlier text is in the history of commit `2958ad1a`.

Removed claims, by name:

- Hyperbolic `H^3` vs `R^3` stress ratios on five olfactory spaces (Dravnieks, Leffingwell, Saito, Mainland, Hallem).
- Juno JIRAM PJ4 spherical Riesz `E_1` values and permutation `p`-values on `S^2`. These were restated from a separate PR and not replayed here.
- The nine-dataset permutation-test table (all stated at `p < 0.01`): Planck 2018, GW150914, CHIME FRB, NOAA NDBC buoys, Saturn rings and ephemeris, Galileo Europa magnetometer, NOAA ITRDB tree rings, LeafVeinCNN, and Turing 2D morphogenesis.
- The Kirchhoff `alpha = 0.65` reticulated-loop cut-survival figure. The exact `1/2` vs `0` witness in section 1 stays.
- The 1.5B and 8B transformer SQNR lifts, the `H_64` vs `Slepian-Packet` rank-1 sink figures, the natural-waveform, Turing PDE, KV-trajectory, duty-cycle and odontocete dB figures, and the general crossover "law" that was built from them. The live simulations in section 2 use different, constructed setups and do not reproduce those numbers.

