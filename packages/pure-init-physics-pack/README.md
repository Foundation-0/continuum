# PhysicsPack (Pure-Init Mathematical Physics Theorem Pack)

Self-contained, Pure-`Init` Lean `4.36.0` mathematical physics library (`0` Mathlib, `packages = []`, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`, axioms strictly bounded by `[propext, Quot.sound]`) paired with an independent exact-rational (`fractions.Fraction` / `int`, `0`-float) Python verifier, live kernel milestone type-pinning, full-environment `Lean.collectAxioms` audit, and a `22`-control negative/tamper suite.

## Mathematical Scope

The Lean library (`Lean/PhysicsPack/`) contains **`506`** explicit public declarations (**`326`** theorems; `1,063` total compiled `PhysicsPack*` constants audited via `Lean.collectAxioms` with `0` forbidden axioms) across five modules:

1. **`PhysicsPack/RatQ.lean` (`217` decls, `165` theorems)** — Constructive zero-choice quotient ordered rational field `RatQ := Quot PreRat.eqv` (with `19` allowlisted constructive arithmetic/order/decidability instances) plus finite-index sum and product algebra (`finSum`, `finProd`).
2. **`PhysicsPack/TangentAlgebra.lean` (`95` decls, `70` theorems)** — Noncommutative associative ring Lie commutator and Jacobi identity, Kato orthogonal-projection tangent algebra (`P D P = 0`, `[[D, P], P] = D`, off-diagonal lift uniqueness), reduced-resolvent uniqueness and the Sylvester adiabatic intertwiner equation `[H, R D P - P D R] = D`, arbitrary-dimension exact rational matrix algebra (`Mat n`) with cyclic and orthogonal trace invariance, explicit `n = 1` projection collapse (`proj_n1_trivial`), and concrete non-degenerate `n = 2` Kato and `n = 3` Lie matrix witnesses.
3. **`PhysicsPack/Bogomolny.lean` (`62` decls, `19` theorems)** — Exact arbitrary-lattice Bogomolny splitting (`E = ||D_±||^2 ± Q >= |Q|`, saturation iff self-dual / anti-self-dual), arbitrary-length discrete 1D chain telescoping topological boundary charge (`Q = phi_n^2 - phi_0^2`) with exact BPS soliton family `phi_k = 3^k phi_0` (`n = 3 -> E = Q = 728`), and division-free 2D Abelian-Higgs Bogomolny identity over any `CommDerivRing` (zero decay assumptions), witnessed by the genuine bivariate ring `Poly2D` (`RatQ[[x, y]]`) where `dx (dy phi1) = dy (dx phi1) != 0`, `magField != 0`, all four `covD* != 0`, `1 - |phi|^2 != 0`, `curlCurrent != 0`, and both chiral identities hold.
4. **`PhysicsPack/LogBounds.lean` (`99` decls, `57` theorems)** — Pure-`Init` ordered-vector-space `LogModel` interface (`log_one`, `log_mul`, `log_le_sub_one`, `archimedean_le`) together with a constructive Bernoulli-limit witness `canonicalLogModel : LogModel` (proving non-vacuity with `0` `Classical.choice`), universal secant bridges, exact weighted Cauchy–Schwarz over `RatQ`, Padé `[1,1]` and end-to-end `atanh` rational enclosures (`log 2 in [842/1215, 23581/34020]` width `1/6804`, `log 3 in [263/240, 923/840]`, `log 9 in [11/6, 8/3]` via `3 = (3/2)^2 * (4/3)`), unconditional Gibbs and full Pinsker (`(1/2)||p-q||_1^2 <= sum 3(p_i-q_i)^2/(2p_i+4q_i) <= klDiv L p q`), unconditional Jeffreys–Pinsker, and Bernoulli KL/Pinsker certificate (`1/8 < 9/70 <= klDiv L p q`).
5. **`PhysicsPack/CycleRate.lean` (`33` decls, `15` theorems)** — Exact continuous-time quadratic and full two-step `LogModel` Thermodynamic Uncertainty Relation (`2 <J>^2 <= V_d Sigma_quad <= V_d • Sigma_log` for every `L : LogModel`), proved stationary-distribution uniqueness `pi_i = 1/n` on arbitrary `n >= 2` uniform rings (zero baked `pi`) with exact TUR saturation, forward `kolmogorov_cycle_criterion` plus bidirectional `kolmogorov_cycle_criterion_iff` (`w i j > 0`) and telescoping potential invariance, exact discrete-time corrected quadratic identity `(Var_DT + mu^2) Sigma_quad = 2 mu^2`, and unconditional strict discrete-time factor-2 TUR obstruction over every `L : LogModel` (`p+ = 9/10, p- = 1/10 => 0 < Sigma_DT` and `Var_DT • Sigma_DT <= 96/125 < 32/25 = 2 mu^2`).

## Scope Boundaries

All formal results are algebraic, finite-dimensional, or constructive ordered-vector-space theorems in Pure-`Init` Lean `4.36.0`:

- `TangentAlgebra.lean` formalizes algebraic Kato tangent/resolvent identities and finite-dimensional `Mat n` over `RatQ` rather than infinite-dimensional Hilbert-space time-dependent PDE adiabatic convergence bounds.
- `Bogomolny.lean` formalizes finite lattices, discrete 1D soliton chains, and the division-free algebraic 2D Abelian-Higgs identity over commuting derivation rings (`Poly2D` witness) rather than Sobolev-space PDE existence theorems.
- `LogBounds.lean` formalizes discrete finite-support Gibbs/Pinsker/Jeffreys–Pinsker bounds over constructive `LogModel` (`canonicalLogModel`) rather than continuous Radon–Nikodym measure theory.
- `CycleRate.lean` formalizes finite-state continuous-time and discrete-time Markov jump networks and exact obstruction witnesses rather than continuous Langevin diffusion path integrals.

## References

- **Kato, T. (1950).** *On the Adiabatic Theorem of Quantum Mechanics.* J. Phys. Soc. Japan 5, 435–439; **Kato, T. (1966).** *Perturbation Theory for Linear Operators* (Springer); **Avron, J. E., Seiler, R., & Yaffe, L. G. (1987).** *Adiabatic theorems and applications to the quantum Hall effect.* Commun. Math. Phys. 110, 33–49.
- **Bogomolny, E. B. (1976).** *Stability of Classical Solutions.* Sov. J. Nucl. Phys. 24, 449–454; **Prasad, M. K., & Sommerfield, C. M. (1975).** Phys. Rev. Lett. 35, 760–762; **Jaffe, A., & Taubes, C. (1980).** *Vortices and Monopoles* (Birkhäuser); **Manton, N., & Sutcliffe, P. (2004).** *Topological Solitons* (Cambridge Univ. Press).
- **Kullback, S., & Leibler, R. A. (1951);** **Pinsker, M. S. (1964);** **Jeffreys, H. (1946).**
- **Kolmogorov, A. N. (1936).** *Zur Theorie der Markoffschen Ketten.* Math. Ann. 112, 155–160; **Schnakenberg, J. (1976).** Rev. Mod. Phys. 48, 571–585; **Barato, A. C., & Seifert, U. (2015).** Phys. Rev. Lett. 114, 158101; **Gingrich, T. R., Horowitz, J. M., Perunov, N., & England, J. L. (2016).** Phys. Rev. Lett. 116, 120601; **Proesmans, K., & Van den Broeck, C. (2017).** *Discrete-time thermodynamic uncertainty relation.* EPL 119, 20001.

## Prerequisites

- **Lean 4.36.0** (`lean` and `lake` on `PATH`, pinned via `Lean/lean-toolchain` to `leanprover/lean4:v4.36.0`).
- **Python 3.11+** (standard library only; zero third-party Python dependencies).

## Standalone Verification

### 1. Build and audit Lean axioms directly

```bash
cd Lean
lake build
lake env lean VerifyAxioms.lean
```

### 2. Run the live Lean 4.36.0 + exact-`Fraction` oracle + 22-control tamper verifier

`verify_physics_theorems.py` builds `Lean/` inside a clean isolated `0700` temporary directory (never leaving `.lake/` inside the repository), runs `VerifyAxioms.lean` (`506/506` public declarations), runs full-environment `Lean.collectAxioms` (`1,063/1,063` constants), verifies `22` live kernel-pinned milestone type signatures, cross-checks all exact-`Fraction` oracles, executes `22/22` negative/tamper controls, and checks strict parity against `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`:

```bash
python3 -I -B verify_physics_theorems.py --check --test
```

To verify 3x isolated deterministic parity:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_physics_theorems.py --check --test > /tmp/run1.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_physics_theorems.py --check --test > /tmp/run2.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_physics_theorems.py --check --test > /tmp/run3.json
cmp /tmp/run1.json /tmp/run2.json && cmp /tmp/run2.json /tmp/run3.json
rm -f /tmp/run1.json /tmp/run2.json /tmp/run3.json
```

## License

All files in this package (`Lean/`, `verify_physics_theorems.py`, verification receipts, documentation, and configuration metadata) are licensed under the **Apache License, Version 2.0** (`SPDX-License-Identifier: Apache-2.0`). See [`LICENSE`](LICENSE) for the full license text.
