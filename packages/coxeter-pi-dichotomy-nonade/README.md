# CoxeterPiDichotomy: Unconditional `CReal` Upgrade of `PiDichotomy` & Complete Non-ADE Finite Coxeter Classification

Pure-`Init` Lean `4.36.0` library (zero Mathlib, zero external Lake packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`) comprising **255** live-audited public declarations (`35` axiom-free, `15` `[propext]`, `205` `[propext, Quot.sound]`).

This package imports the sibling pure-`Init` packages [`packages/trig-creal/`](../trig-creal/) (`TrigCReal`) and [`packages/pi-packing-covering-dichotomy/`](../pi-packing-covering-dichotomy/) (`PiDichotomy`, anchored at `d02c95b9885e0f3af26aae043f353433c181da2f`), upgrading the algebraic Niven-Chebyshev predicates in `PiDichotomy` to unconditional constructive `CReal` angles and completing 100% of irreducible finite Coxeter root shells ($A_n, B_n, C_n, D_n, E_6, E_7, E_8, F_4, G_2, H_3, H_4, I_2(m)$).

## Overview of Modules

| Module | Scope |
| :--- | :--- |
| [`CoxeterPiDichotomy/NonADECoxeterGeo.lean`](CoxeterPiDichotomy/NonADECoxeterGeo.lean) | Homogenized $\mathbb{Z}[\sqrt{2}]$ / $\mathbb{Z}[\phi]$ norm obstructions and exact root-shell combinatorics for $B_n/C_n$, $F_4$ (`48` roots), and $H_3$ (`30` roots, pentagonal deep hole vs triangular shallow hole). |
| [`CoxeterPiDichotomy/NonADECoxeterVoronoi.lean`](CoxeterPiDichotomy/NonADECoxeterVoronoi.lean) | Branch-free constructive `CReal` global Weyl-chamber Voronoi optimality and attainment for $B_2$, $B_n$ ($n \ge 3$), $F_4$, and $H_3$. |
| [`CoxeterPiDichotomy/PiDichotomyUpgrade.lean`](CoxeterPiDichotomy/PiDichotomyUpgrade.lean) | 1-to-1 unconditional `CReal` upgrade of all `59` directly upgradable theorems plus the `1` explicitly scoped Leech decoupling theorem (`leech_conditional_spherical_pi_defect`) from `PiDichotomy` (with the `143` already-unconditional algebraic theorems transparently separated). |
| [`CoxeterPiDichotomy/NonADECoxeter.lean`](CoxeterPiDichotomy/NonADECoxeter.lean) | `102` new theorems classifying $I_2(m)/G_2$ (Class I), $B_n = C_n$ (Class I iff $n \in \{2,4,8\}$), $F_4 = D_4 \cup D_4^*$ (unconditional Class II), $H_3$ (unconditional Class II, proving $\theta_{\mathrm{edge}} < \theta_{\mathrm{tri}} < \theta_{\mathrm{pent}}$), and $H_4$ (unconditional Class II), unified in `all_irreducible_finite_coxeter_pi_dichotomy`. |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit across all 255 public declarations (`0` `Classical.choice`, `0` `sorryAx`). |

## Honest Scope Boundaries & Prior-Art Credit

- Classical Coxeter groups, regular polytopes, and spherical Voronoi/deep-hole geometry (Coxeter 1948; Humphreys 1990; Conway & Sloane 1999) and Niven's theorem (1956) are credited prior art.
- `PiDichotomyUpgrade` upgrades the Niven irrationality step in `leech_conditional_spherical_pi_defect` unconditionally to `CReal` while explicitly preserving the classical spherical 11-design and Voronoi facet-rationality hypotheses.

## Reproduction (Sibling Pure-`Init` Build)

`lakefile.toml` references the sibling pure-`Init` source trees (`srcDir = "../trig-creal"` and `srcDir = "../pi-packing-covering-dichotomy"`) while keeping `"packages": []` in `lake-manifest.json` (zero external downloads, zero duplicated files):

```bash
# 1. Build CoxeterPiDichotomy (automatically builds local sibling pure-Init libraries)
lake build

# 2. Run live #print axioms audit across all 255 public declarations
lake env lean VerifyAxioms.lean
```

## License

Licensed under the [MIT License](LICENSE).
