# TrigCReal: Pure-`Init` Constructive Real Trigonometric & Universal Niven Irrationality Engine

Self-contained pure-`Init` Lean `4.36.0` library (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`) comprising **702** live-audited public declarations across 8 modules (`52` axiom-free, `5` `[propext]`, `1` `[Quot.sound]`, `644` `[propext, Quot.sound]`). This complete v2 engine incorporates and supersedes the earlier 416-declaration constructive-real Pisot-period baseline with zero double-counting.

## Overview of Modules

| Module | Public Decls | Scope |
| :--- | ---: | :--- |
| [`TrigCReal/RatQ.lean`](TrigCReal/RatQ.lean) | 169 | Exact rational arithmetic `RatQ` over pure `Init` (`Int` / positive `Nat` denominators, ordered field lemmas). |
| [`TrigCReal/ConstructiveReal.lean`](TrigCReal/ConstructiveReal.lean) | 103 | Bishop-style regular Cauchy reals `CReal`, nested-interval towers, and kernel-hygienic `structure le` order wrapper preventing `whnf` tower blowup. |
| [`TrigCReal/TrigSeries.lean`](TrigCReal/TrigSeries.lean) | 100 | Constructive Taylor power series for `cosCReal` and `sinCReal`, addition/subtraction/double-angle identities, Pythagorean identity, and rational Taylor brackets. |
| [`TrigCReal/ChebyshevNiven.lean`](TrigCReal/ChebyshevNiven.lean) | 44 | Homogenized Chebyshev recurrence `two_mul_cosCReal_nat_mul`, constructive `piHalf` and `piCReal`, periodicity `cosCReal_two_int_mul_pi`, and core Niven criterion. |
| [`TrigCReal/SqrtCReal.lean`](TrigCReal/SqrtCReal.lean) | 78 | Constructive square roots `sqrtCReal`, `sqrt2CReal`, `sqrt3CReal`, `sqrt5CReal`, `phiCReal`, and irrationality / algebraic independence proofs without `Classical.choice`. |
| [`TrigCReal/UniversalArccos.lean`](TrigCReal/UniversalArccos.lean) | 61 | Full-interval $[0, \pi]$ monotonicity, universal constructive `arccosCReal` / `arccosRat`, universal rational cosine (`cos_rat_irrational_over_pi`) and squared-rational cosine (`cos_sq_rat_irrational_over_pi`) irrationality over $\pi$, and Archimedes' constructive bracket $223/71 \le \pi \le 22/7$. |
| [`TrigCReal/AlgebraicBridge.lean`](TrigCReal/AlgebraicBridge.lean) | 112 | Generic `RingEmbed` framework and injective constructive embeddings $\mathbb{Z}[\sqrt{2}], \mathbb{Z}[\sqrt{3}], \mathbb{Z}[\phi], \mathbb{Z}[\phi,\sqrt{2}] \hookrightarrow \mathrm{CReal}$ with universal quadratic norm and Galois-escape irrationality criteria. |
| [`TrigCReal/RationalControls.lean`](TrigCReal/RationalControls.lean) | 35 | All 11 constructive rational-angle positive controls on `CReal` ($0, \pi, \pi/2, \pi/3, 2\pi/3, \pi/4, \pi/6, \pi/5, \pi/10, \pi/8, \pi/12$). |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | — | Live `#print axioms` audit across all 702 public declarations (`0` `Classical.choice`, `0` `sorryAx`). |

## Honest Scope Boundaries & Prior-Art Credit

- Niven's theorem (1956), Archimedes' $\pi$ bracket ($223/71 < \pi < 22/7$), Bishop constructive reals (1967), and Mathlib's classical `Mathlib.NumberTheory.Niven` are credited prior art.
- This package is a constructive, zero-Mathlib, zero-`Classical.choice` pure-`Init` formalization; it does not prove transcendence of $\pi$ or arbitrary higher-degree cyclotomic minimal-polynomial criteria beyond the quadratic and biquadratic ring embeddings formalized here.

## Reproduction

```bash
# 1. Build pure-Init Lean 4.36.0 library (0 errors, 0 warnings)
lake build

# 2. Run live #print axioms audit across all 702 public declarations
lake env lean VerifyAxioms.lean
```

## License

Licensed under the [MIT License](LICENSE).
