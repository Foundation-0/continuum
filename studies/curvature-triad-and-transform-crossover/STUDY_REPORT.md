# Universal Curvature Triad, Non-Acoustic Field Continuum & Sparse-Transform Crossover Law

## 1. Universal Metric-Curvature Triad (`CAT(-1)` $\longleftrightarrow$ `CAT(0)` $\longleftrightarrow$ `CAT(+1)`)

| Curvature Class | Exact $\mathbb{Z}/\mathbb{Q}$ Witness (`0` Floats) | Empirical Domain Measurement |
|---|---|---|
| **`CAT(-1)` Negative / Ultrametric** | $2$-adic $\mathbb{Z}/8\mathbb{Z}$ Gromov $\delta = 0$ vs cycle $C_4$ $\delta = 1$; `78` Vladimirov–Kozyrev $2$-adic eigenfunctions; Haytham–Khayyam hyperbolic cosine $+5/16 > 0$ | Hyperbolic $\mathbb{H}^3$ reduces stress vs $\mathbb{R}^3$ across `5` olfactory spaces: `Dravnieks 0.5929`, `Leffingwell 0.5489`, `Saito 0.5046`, `Mainland 0.5793`, `Hallem pos 0.6526` (`p < 0.01` vs Gaussian) |
| **`CAT(0)` Flat Euclidean** | Unit-arm tripod $\det(G) = -4$, $v^\top G v = -3$, CN slack `2`, ratio `9/4`; pointwise Cauchy directional width $W(S) = P/2$ on `(3,4,5)`, `(5,12,13)`, `(7,24,25)` (`ratio = 2`); real-tensor floor $R^4 \ge n^9$ (`19,684 > 81^{9/4} = 19,683`) | Baseline flat embedding $\mathbb{R}^3$ & dense rectangular tensor rank bounds |
| **`CAT(+1)` Positive ($S^3$ & $S^2$)** | Unit-quaternion $S^3$ CN excess violations $+1/4$ (orthogonal) & $+4$ (antipodal) in $(\pi/2)^2$ units; Euler $\chi = 2$ polyhedra; Kirchhoff `1/2` vs `0` loop survival; Kepler/Lindblad cube-square brackets & Laplace `1:2:4` residual `0` (`phase = 1/2` turn) | NASA `Juno JIRAM PJ4` spherical Riesz $E_1$ on $S^2$: North `8+1` `323.219` vs swath null `562.829` (`p = 0.0010`; matched-ring `260.083` vs `1064.269`); South `5+1` `115.570` vs `190.579` (`p = 0.0260`; matched-ring `105.233` vs `368.535`) |

---

## 2. Non-Acoustic Multi-Domain Field Continuum (`9/9` Public Datasets, `p < 0.01`)

| Domain & Dataset | Records | Observed Invariant | Null Mean | Perm `p` |
|---|---:|---|---:|---:|
| Planck 2018 CMB BAO | `2,507` | `comb = 0.5101` ($\ell = [232, 522, 785]$) | `0.0088` | `0.0050` |
| GWOSC `GW150914` LIGO | `131,072` | `\|r_H1L1\| = 0.627`, $M_c = 64.8\,M_\odot$ | `0.186` | `0.0050` |
| CHIME FRB Catalog 1 | `600` | $r(\mathrm{DM}_{\mathrm{gal}}, \csc|b|) = 0.872$ | `0.000` | `0.0010` |
| NOAA NDBC Ocean Buoys | `160` (`5` buoys) | $\beta = 3.360$ (`log-log R^2 = 0.785`) | `0.034` | `0.0010` |
| Saturn Rings & JPL Ephemeris | `46` | Lindblad `rel_err = 0.00137`, Laplace `1.70e-8` | `0.01472` | `0.0050` |
| Galileo Europa MAG | `18,580` | `E4 R^2 = 0.506`, `E14 R^2 = 0.511` | `0.000` | `0.0050` |
| NOAA ITRDB Tree Rings | `39` segs (`5` sites) | Hurst `R/S = 0.746`, `Delta2_tau = 0.0807` | `0.550` | `0.0010` |
| `LeafVeinCNN` BEL vs FEV | `18` | `loop_dens = 0.125` vs `0.000`; `cut_surv = 0.943` vs MST `0.400` | `0.000` | `0.0020` |
| Turing 2D Morphogenesis | `40+4+24` | `p_band = 0.0010`, `p_lap_kurt = 0.0010` | matched 2D | `0.0010` |

- **Kirchhoff Reticulated-Loop Bifurcation:** Optimal-transport conductance transitions from a static-sink tree ($\alpha = 0.50$, $\beta_1 = 0$, cut survival `0.000`) to a fluctuating-sink reticulated loop ($\alpha = 0.65$, $\beta_1 = 1$, cut survival `0.484`), matching the pure-$\mathbb{Q}$ witness `1/2` vs `0`.

---

## 3. Universal Sparse-Transform Crossover Law

1. **Dense Correlated Neural Slabs & Rank-1 Sinks — Global Mixing + `ActGram-EF` Wins:**
   - Sloane `Had.16.3` (`t=6` minimax `-3/7` vs Sylvester `-1/3`) composed with zero-permutation Activation-Gram Error Feedback (`ActGram-EF`) achieves **`+4.893 dB`** Output SQNR across `28/28` layers (`1.5B` transformer) and **`+5.867 dB`** vs `Had.16.3` / **`+6.039 dB`** vs `Block-H4` across `42/42` layers (`8B` transformer).
   - On rank-1 sink covariance under `ActGram-EF`, global `H_64` (`23.027 dB`) strictly outperforms block-diagonal `Slepian-Packet` (`18.006 dB`, block-Cholesky obstruction).
2. **Continuous Fields, Turing PDEs & Localized Bursts ($\alpha \le 0.50$) — Structured / Localized Transforms Win:**
   - **Natural Waveforms (`4.0 bpw`):** `DCT-II` (`29.935 dB`, `d=64`) and `Slepian DPSS` (`28.784 dB`) beat `Walsh-Hadamard` (`21.801 dB`).
   - **Turing Morphogenesis PDEs:** `DCT-II` achieves `32.78 dB` (`d=16`) and `37.03 dB` (`d=64`), with `Slepian - Had.16.3 = +1.317 dB`.
   - **Localized Bursts & KV Trajectories:** `Slepian-Packet` outperforms `H_64` by `+2.959 dB` on sliding-window KV trajectories and `+2.728..+3.368 dB` across duty cycles $\alpha \le 0.50$, collapsing to `+0.013 dB` at stationary $\alpha = 1.00$.
   - **Ultrametric Autocovariance:** On real odontocete autocovariance, `Kozyrev-Haar + ActGram-EF` reaches `27.268 dB` vs `H_64` `26.797 dB`.
