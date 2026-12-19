# Measurements on the ordered clouds

See the [study protocol](README.md) for axes, hypotheses and decision rules. Each cell below gives the verdict and the Holm-adjusted p-value. The paired column tests a reduction in ordered-panel error with the quadratic map. The Haar column tests axis sparsity.

| Stream | Anisotropy | CAT | Spectrum | Cubic | Quadratic | Paired | Fixed wrap | Haar |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| D1 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | OBSTRUCTION 0.01754 | NULL 0.01754 | OBSTRUCTION 0.01754 | NULL 1.00000 |
| D2 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | OBSTRUCTION 0.01754 | NULL 0.11696 | OBSTRUCTION 0.01754 | NULL 1.00000 |
| D3 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | OBSTRUCTION 0.01754 | NULL 0.47368 | OBSTRUCTION 0.01754 | NULL 1.00000 |
| D4a | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | NULL 0.01754 | OBSTRUCTION 0.01754 | NULL 1.00000 |
| D4b | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | NULL 0.47368 | OBSTRUCTION 0.01754 | NULL 1.00000 |
| D5 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | NULL 0.47368 | OBSTRUCTION 0.01754 | NULL 1.00000 |
| D5b | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | NULL 0.05848 | OBSTRUCTION 0.01754 | NULL 1.00000 |
| D6 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | NULL 0.28070 | OBSTRUCTION 0.01754 | NULL 1.00000 |
| D7 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | WIN 0.01754 | NULL 0.02729 | WIN 0.01754 | NULL 1.00000 |

## Geometry and spectral certificates

Gains and losses are normalized directed join gaps. Cancellation is their sum divided by the absolute net volume change. The final two columns are the certified lower bound and the sampled minimum of the normalized spectrum.

| Stream | PR/d | After Z10 | Gain | Loss | Cancellation | Distance | Excess | Inflation | Lower | Grid |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| D1 | 0.4821 | 0.9108 | 0.2146 | 0.1837 | 12.93× | 0.4895 | 0.00687 | 0.0554 | 0.80305 | 0.80575 |
| D2 | 0.4955 | 0.8626 | 0.0902 | 0.1881 | 2.84× | 0.4599 | 0.00441 | 0.0439 | 0.84010 | 0.84147 |
| D3 | 0.4463 | 0.9472 | 0.1943 | 0.1189 | 4.15× | 0.4005 | 0.00357 | 0.0373 | 0.59870 | 0.61265 |
| D4a | 0.7419 | 0.9956 | 0.2500 | 0.2888 | 13.89× | 0.6883 | 0.0389 | 0.0991 | 0.32362 | 0.37108 |
| D4b | 0.3224 | 0.6510 | 0.1542 | 0.3221 | 2.84× | 0.6392 | 0.00776 | 0.0897 | 0.37236 | 0.40628 |
| D5 | 0.1880 | 0.6558 | 0.2461 | 0.3443 | 6.01× | 0.9033 | 0.0405 | 0.1422 | 0.32934 | 0.34431 |
| D5b | 0.1105 | 0.4030 | 0.3161 | 0.2093 | 4.92× | 1.0334 | 0.259 | 0.1643 | 0.00195 | 0.00333 |
| D6 | 0.4849 | 0.8465 | 0.2457 | 0.1974 | 9.17× | 0.6066 | 0.00402 | 0.0783 | 0.63587 | 0.65630 |
| D7 | 0.2863 | 0.6804 | 0.3767 | 0.3669 | 75.26× | 1.1564 | 0.233 | 0.2125 | 0.35544 | 0.37298 |

## Single-thread measurements

Whitening errors are relative Frobenius errors against eigh. Times are medians of seven batches of ten calls after warm-up. Speedup is baseline time divided by Z10 time. Null times cover all 512 draws, including the auxiliary operator tests.

| Stream | Thomson error | Z10 error | NS error | Z10 µs | eigh µs | NS µs | vs eigh | vs NS | Nulls s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| D1 | 1.23e-15 | 5.30e-15 | 7.28e-15 | 25.85 | 45.82 | 86.18 | 1.77× | 3.33× | 0.1857 |
| D2 | 1.22e-15 | 8.33e-15 | 1.81e-14 | 18.64 | 21.58 | 80.14 | 1.16× | 4.30× | 0.4188 |
| D3 | 3.90e-16 | 7.26e-15 | 7.38e-15 | 26.35 | 29.04 | 89.57 | 1.10× | 3.40× | 0.1725 |
| D4a | 9.69e-16 | 1.32e-15 | 1.36e-15 | 113.39 | 77.37 | 107.24 | 0.68× | 0.95× | 0.4293 |
| D4b | 3.31e-16 | 4.04e-14 | 3.97e-14 | 4.65 | 10.69 | 76.10 | 2.30× | 16.38× | 0.0366 |
| D5 | 5.03e-16 | 7.77e-15 | 8.42e-15 | 25.70 | 25.12 | 92.60 | 0.98× | 3.60× | 0.1854 |
| D5b | 1.28e-15 | 9.28e-15 | 1.46e-14 | 24.62 | 23.82 | 90.50 | 0.97× | 3.68× | 0.2313 |
| D6 | 2.19e-15 | 4.47e-15 | 8.04e-15 | 25.25 | 25.49 | 85.32 | 1.01× | 3.38× | 0.1656 |
| D7 | 5.92e-16 | 1.91e-14 | 2.86e-14 | 11.15 | 15.28 | 87.89 | 1.37× | 7.88× | 0.0544 |

## Ordered reconstruction

Gains are percentages relative to the linear smoother at each map’s own stopping probability. The last columns report the clean full-resolvent cotype ratios and the geometric-to-Cesàro comparison for the quadratic arm.

| Stream | Cubic | Cubic spiked | Quadratic | Quadratic spiked | Cubic ratio | Quadratic ratio | G/W |
|---|---:|---:|---:|---:|---:|---:|---:|
| D1 | +0.374 | +11.088 | -0.255 | +11.776 | 0.5739 | 0.9450 | 0.7771 |
| D2 | +0.001 | +9.286 | -0.501 | +9.935 | 0.6032 | 1.0008 | 0.7730 |
| D3 | +0.304 | +11.610 | -0.275 | +12.593 | 0.6017 | 0.9896 | 0.7732 |
| D4a | +0.974 | +14.365 | +0.484 | +15.722 | 0.6615 | 1.0415 | 0.7658 |
| D4b | +2.644 | +21.419 | +2.961 | +22.595 | 0.6395 | 1.0303 | 0.7764 |
| D5 | +3.895 | +18.397 | +4.453 | +19.986 | 0.6669 | 1.1569 | 0.7621 |
| D5b | +27.076 | +54.097 | +24.293 | +54.575 | 1.1643 | 1.8003 | 0.7787 |
| D6 | +3.133 | +14.972 | +3.130 | +16.588 | 0.6744 | 1.0901 | 0.7726 |
| D7 | +11.822 | +28.802 | +12.020 | +31.085 | 0.8099 | 1.2251 | 0.7773 |

## Bit budgets and relative squared errors

The budget is the fixed wrapped payload. Plain uses the same rank and precision as the fixed arm. The remaining baselines may spend up to the budget. An error of one from the zero reconstruction means no better point fit. K counts the selected nonzero wrap indices.

| Stream | Rank 95% | Bits | Index bits | Fixed | Plain | Best plain | Adaptive | K | Uniform | SVD32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| D1 | 9 | 2468 | 1284 | 0.50104 | 0.58022 | 0.31261 | 0.31261 | 0 | 0.42038 | 1.00000 |
| D2 | 9 | 1880 | 712 | 0.55804 | 0.54734 | 0.36157 | 0.36157 | 0 | 0.30125 | 1.00000 |
| D3 | 12 | 2195 | 1011 | 0.55809 | 0.58170 | 0.39066 | 0.39066 | 0 | 0.35796 | 1.00000 |
| D4a | 26 | 3603 | 2291 | 0.77198 | 0.85054 | 0.72599 | 0.72599 | 0 | 1.00000 | 1.00000 |
| D4b | 2 | 1111 | 311 | 0.11594 | 0.04700 | 0.02455 | 0.02455 | 0 | 0.34994 | 1.00000 |
| D5 | 5 | 2551 | 1367 | 0.16962 | 0.23542 | 0.08869 | 0.08869 | 0 | 0.51173 | 1.00000 |
| D5b | 3 | 1220 | 36 | 0.13288 | 0.08476 | 0.07913 | 0.07913 | 0 | 1.00000 | 1.00000 |
| D6 | 9 | 2182 | 998 | 0.55970 | 0.63309 | 0.40353 | 0.40353 | 0 | 0.31626 | 1.00000 |
| D7 | 5 | 771 | 179 | 0.24067 | 0.31597 | 0.29539 | 0.23500 | 13 | 0.32549 | 1.00000 |

![Best attainable error by payload and stream](fixtures/pareto.svg)
