# WallBreakerA: Nonlinear DtN $Y$–$\Delta$ Farkas, Bruhat-Tits Capacity & Transverse Cumulant Invariants

Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`) comprising **228** live-audited public declarations (`146` axiom-free; all within `[propext, Quot.sound]`).

## Overview of Modules

| Module | Scope |
| :--- | :--- |
| [`WallBreakerA/QuadSqrt2.lean`](WallBreakerA/QuadSqrt2.lean) | Exact $\mathbb{Z}[\sqrt{2}]$ / `CharZeroSqrt2Ring` arithmetic, constructive `OrderedCharZeroField`, and rational field `qField`. |
| [`WallBreakerA/W1aYDeltaFarkas.lean`](WallBreakerA/W1aYDeltaFarkas.lean) | Exact $r=2$ ring-level $Y$–$\Delta$ boundary equivalence (`w1a_r2_ydelta_boundary_equiv_ring`), $r=3$ separation ($R_\Delta(3)=5/2$ vs $(3+2\sqrt{2})/2$), 9-row inductive Farkas impossibility ruling out positive asymmetric $\Delta$ cloaks (`w1a_farkas_no_delta_cloak_from_system`), and 3-diagonal-scalar scope boundary (`w1a_three_scalar_fit_scope_honesty`). |
| [`WallBreakerA/W1bBruhatTits.lean`](WallBreakerA/W1bBruhatTits.lean) | Exact cleared-denominator equilibrium, Kirchhoff balance, uniqueness, critical-wall trichotomy, and three-regime resistance phase transition (`< L`, `= L`, `> L` for $L \ge 2$) on $L$-level $p$-ary Bruhat-Tits trees. |
| [`WallBreakerA/W1cSlopeInjective.lean`](WallBreakerA/W1cSlopeInjective.lean) | Discrete global injectivity of the transverse crossing slope $S_d$ over all integers $d \ge 2$ (`w1c_slope_global_injective`) via exact `Nat` Bernoulli inequality on cross-multiplied inequalities. |
| [`WallBreakerA/W1cGaugeSharpness.lean`](WallBreakerA/W1cGaugeSharpness.lean) | Parametric all-flux clone-splitting gauge invariance over any `OrderedCharZeroField` and arbitrary nonlinear edge flux $\phi$, plus variance/cumulant algebraic identities and the constructive rational `(-1, 0, +1)` sharpness-wall separation triple (`w1c_sharpness_wall_cumulant_triple`). |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit across all 228 public declarations (`146` zero-axiom; every declaration within `[propext, Quot.sound]`). |

## Honest Scope Boundaries & Prior-Art Credit

- Linear $Y$–$\Delta$ equivalence (Kennelly 1899), planar resistor DtN identifiability (Curtis, Ingerman & Morrow 1998), Farkas' lemma (1902), discrete $p$-Laplacian potential theory on graphs/trees (Yamasaki 1979; Soardi 1994; Lyons & Peres 2016), and Bruhat-Tits trees (Serre 1980) are credited prior art.
- Real-analytic bridges ($\ln$-monotonicity for $S_d$, high-precision variational $C'(2), C''(2)$ derivatives, and Euler-product convergence in $\operatorname{Re}(s) > 1$) lie outside pure `Init` and are documented as external analytic boundaries rather than claimed inside the Lean kernel.

## Reproduction

```bash
# 1. Build pure-Init Lean 4.36.0 library (0 errors, 0 warnings)
lake build

# 2. Run live #print axioms audit across all 228 public declarations
lake env lean VerifyAxioms.lean
```

## License

Licensed under the [MIT License](LICENSE).
