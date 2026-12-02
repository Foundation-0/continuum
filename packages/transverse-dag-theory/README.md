# TransverseDAG: Pure-`Init` Neural DAG Cumulant Sign Laws, Bilinear Curl & Gauge Obstructions

Self-contained pure-`Init` Lean `4.36.0` library (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`) comprising **191** live-audited public declarations (`151` axiom-free, `6` `[propext]`, `34` `[propext, Quot.sound]`).

## Overview of Modules

| Module | Scope |
| :--- | :--- |
| [`TransverseDAG/FieldQ.lean`](TransverseDAG/FieldQ.lean) | Constructive `OrderedCharZeroField`, rational quotient `QRat := Quot QFrac.eqv`, and pure-`Init` `Fin n` inner-product algebra (`finSum`, `dotProd`, `sqNorm`). |
| [`TransverseDAG/DirectedDAGCumulant.lean`](TransverseDAG/DirectedDAGCumulant.lean) | Parametric cumulant sign laws over arbitrary finite `List` path-conductance distributions and arbitrary-depth/width recursive series-parallel neural DAGs (`SPNeuralDAG`) proving series $\kappa_2 \le 0$ vs parallel $\kappa_2 \ge 0$, strict series-vs-parallel separation, clone-splitting invariance, and a constructive acyclic `FiniteDAG` `(-1, 0, +1)` triple witness. |
| [`TransverseDAG/BilinearCurl.lean`](TransverseDAG/BilinearCurl.lean) | Arbitrary-dimension `Fin n` antisymmetric Jacobian curl (`jacCurl`) and bilinear defect (`curlBilinearForm`), zero-curl scalar-potential / tied-MLP theorems, exact algebraic directional-derivative and 2nd-difference cross-Hessian derivations for bilinear gated blocks (`SwiGLU`/`GeGLU`), collinearity collapse necessity, non-collinear hyperplane non-vanishing, and a 3D rational separating witness. |
| [`TransverseDAG/GaugeObstructions.lean`](TransverseDAG/GaugeObstructions.lean) | Exact algebraic gauge obstructions: neural clone-splitting 0th/1st/2nd-order blindness, `SwiGLU` value-vs-down rescaling gauge invariance vs nonlinear gate symmetry breaking, and projective / `RMSNorm` Euler radial annihilation. |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit across all 191 explicit source declarations (`0` `Classical.choice`, `0` `sorryAx`). |

## Honest Scope Boundaries & Prior-Art Credit

- Neural identifiability and bent-hyperplane theory (Rolnick & Körding 2020; Phuong & Lampert 2020; Carlini et al. 2020; Grigsby & Lindsey 2022/2023), single-block SwiGLU Hessian extraction (Shi & Fu 2026), scalar-loss HVP attribution (Zhang & Wang 2026), Transformer Wilson loops (Chang & Chang 2025), residual-stream Jacobian non-normality (Fernando & Guitchounts 2026), and $r=2$ resistive LLM circuit modeling (Chen et al. 2025; Jin et al. 2026) are credited prior art.
- Scope is purely algebraic/constructive over finite `List`s and recursive series-parallel DAGs (`SPNeuralDAG`); derivative/quotient-rule formulas for smooth activations are stipulated algebraically inside Lean (and cross-checked externally by finite differences). No general non-series-parallel DAG enumeration theorem or empirical LLM benchmark claim is made inside this formal package.

## Reproduction

```bash
# 1. Build pure-Init Lean 4.36.0 library (0 errors, 0 warnings)
lake build

# 2. Run live #print axioms audit across all 191 explicit declarations
lake env lean VerifyAxioms.lean
```

## License

Licensed under the [MIT License](LICENSE).
