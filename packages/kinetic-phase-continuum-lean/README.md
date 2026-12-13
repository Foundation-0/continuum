# KineticPhaseContinuum: exact moment identities for lattice stencils and algebra of stated equations of state

This self-contained Pure-`Init` Lean `4.36.0` package (`"packages": []`, zero Mathlib, literal `[]` kernel axioms across all 124 exported theorems) proves exact identities of two kinds:

1. **Moment identities for particular discrete-velocity stencils.** For the named D1Q3, D2Q9 and D2Q5 weight/velocity tables it computes weighted velocity moments exactly and compares them with the values a Gaussian has at $c_s^2 = 1/3$. These are finite sums over fixed tables.
2. **Algebraic consequences of stated formulas.** Given the van der Waals equation of state, the Carnahan–Starling and Percus–Yevick compressibility factors, and the textbook BGK viscosity formula $\nu = \frac{1}{3}(\tau - \frac{1}{2})$, it proves polynomial identities, factorizations and sign conditions that follow from those formulas.

The formulas themselves are inputs, written down as definitions. Nothing in the package derives them from a kinetic equation. See [What is not proved](#what-is-not-proved).

## What Is Proved

| Pillar | Core Theorems in [`KineticPhaseContinuum.lean`](KineticPhaseContinuum.lean) | Exact Law / Obstruction |
| :--- | :--- | :--- |
| **Lattice stencil moments & stated BGK / Prandtl constants** | `d1q3_weight_normalization`, `d1q3_fourth_moment_gaussian`, `d1q3_sixth_moment_aliasing_defect`, `d1q3_feq_mass_conservation`, `d1q3_feq_momentum_conservation`, `d1q3_feq_euler_flux_closure`, `d2q9_second_moments_isotropic`, `d2q9_fourth_moments_isotropic`, `d2q5_fourth_order_isotropy_obstruction`, `bgk_viscosity_pos_iff`, `chapman_enskog_prandtl_obstruction` | D1Q3 and D2Q9 close 2nd and 4th moments at $c_s^2 = 1/3$ ($c_s^4 = 1/9$) while D1Q3 aliases at 6th order by $-2/9$; every 5-velocity axial D2Q5 stencil satisfies $\sum w_i c_{ix}^2 c_{iy}^2 = 0 \ne c_s^4$; for the stated BGK formula, $\nu = \frac{1}{3}(\tau - \frac{1}{2}) > 0 \iff \tau > \frac{1}{2}$ (a rational sign condition); the defined constants $\operatorname{Pr}_{\mathrm{CE}} := \frac{2}{3}$ and $\operatorname{Pr}_{\mathrm{BGK}} := 1$ differ by $\frac{1}{3}$, and $\frac{2}{3}(1 - \nu_{\mathrm{ES}}) = 1$ at $\nu_{\mathrm{ES}} = -\frac{1}{2}$. |
| **van der Waals EOS algebra** | `vdw_critical_compressibility_universal`, `vdw_critical_compressibility_rat_eq_three_eighths`, `vdw_critical_isotherm_cubic_homogeneous`, `vdw_critical_isotherm_pressure_deviation`, `vdw_spinodal_zero_derivative_iff`, `vdw_spinodal_ceiling_factorization`, `vdw_spinodal_zero_pressure_limit`, `vdw_spinodal_mechanical_instability_obstruction` | Critical compressibility $Z_c = \frac{P_c V_c}{R T_c} = \frac{3}{8}$ holds independently of $(a, b, R)$; along $t_r = 1$, $v_r^2(3v_r - 1)(p_r - 1) = -3(v_r - 1)^3$; the spinodal dome $t_{\mathrm{spin}}(v_r) = \frac{(3v_r - 1)^2}{4 v_r^3}$ obeys $4v_r^3 - (3v_r - 1)^2 = (v_r - 1)^2(4v_r - 1) \ge 0$ for $v_r > \frac{1}{3}$, crosses zero pressure at $t_{\mathrm{spin}}(\frac{2}{3}) = \frac{27}{32}$, and forces $(\partial p_r / \partial v_r)_{t_r} > 0$ for $t_r < t_{\mathrm{spin}}(v_r)$. |
| **Carnahan–Starling & Percus–Yevick algebra** | `py_virial_numerator_expanded`, `carnahan_starling_convex_braid_poly`, `carnahan_starling_rat_benchmarks`, `carnahan_starling_strict_route_sandwich`, `cs_virial_factorization`, `virial_coeff_convex_braid`, `virial_route_divergence_factorization`, `virial_route_strict_divergence_ge_4` | Exact $(\frac{2}{3}, \frac{1}{3})$ convex combination $\frac{2}{3} Z_{\mathrm{PY}}^{(c)} + \frac{1}{3} Z_{\mathrm{PY}}^{(v)} = Z_{\mathrm{CS}}$ with $Z_{\mathrm{PY}}^{(v)} < Z_{\mathrm{CS}} < Z_{\mathrm{PY}}^{(c)}$ on $0 < \eta < 1$, virial coefficients $c_n = n^2 + n - 2 = (n - 1)(n + 2)$, exact $B_2 = 4, B_3 = 10$ route coincidence, and $c_n^{\mathrm{CS}} - c_n^{(v)} = (n - 2)(n - 3) > 0$ for $n \ge 4$. |

## What is not proved

- **No continuum limit.** There is no Chapman–Enskog expansion, no Knudsen-number asymptotics and no derivation of the Navier–Stokes or Euler equations. Matching the 2nd and 4th moments of a stencil to Gaussian values is a known *necessary* condition used in lattice Boltzmann design; the package checks that condition for specific tables and does not prove that it suffices for any hydrodynamic limit.
- **No H-theorem and no kinetic stability result.** `bgk_overrelaxation_negative_viscosity` shows only that the rational number $\frac{1}{3}(\tau - \frac{1}{2})$ is negative when $\tau < \frac{1}{2}$. It says nothing about entropy, an H-function or the stability of any discrete-time BGK scheme.
- **No transport-coefficient derivation.** `chapman_enskog_prandtl_obstruction` compares the defined constants $\frac{2}{3}$ and $1$ (the textbook monatomic hard-sphere and single-relaxation-time BGK Prandtl numbers) and checks the ES-BGK arithmetic. It does not compute either Prandtl number from a collision operator.
- **Equations of state are assumed, not derived.** The van der Waals, Carnahan–Starling and Percus–Yevick results are identities and inequalities that follow from the stated formulas. "Spinodal" and "mechanical instability" name the sign of the cleared derivative numerator $(\partial p_r/\partial v_r)_{t_r}$; the thermodynamic interpretation of that sign is standard background, not a theorem here.

## Arithmetic scope

In Pure-`Init` Lean without transcendental real analysis, equations of state, partial derivatives of rational isotherms, and rational virial series are formalized directly as exact cleared-denominator and constructive rational (`RatQ`) algebraic identities over signed integers (`Z`), so every theorem compiles to an empty kernel axiom list (`[]` — without `propext`, `Quot.sound`, or `Classical.choice`). [`verify_kinetic_phase_continuum.py`](verify_kinetic_phase_continuum.py) and the zero-shared-code adversarial test [`test_kinetic_phase_continuum_r5.py`](test_kinetic_phase_continuum_r5.py) replay all rational witnesses and kill 24/24 planted mutations across three isolated Python execution modes.

## Reproduction

```bash
cd packages/kinetic-phase-continuum-lean
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean > /tmp/live_axioms.txt
diff -u axioms_manifest.txt /tmp/live_axioms.txt
LEAN_NUM_THREADS=1 lake env leanchecker --fresh KineticPhaseContinuum
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms

python3 -I -B verify_kinetic_phase_continuum.py --check
python3 -I -O -B verify_kinetic_phase_continuum.py --check
python3 -I -B -W error verify_kinetic_phase_continuum.py --check

python3 -I -B test_kinetic_phase_continuum_r5.py
python3 -I -O -B test_kinetic_phase_continuum_r5.py
python3 -I -B -W error test_kinetic_phase_continuum_r5.py
```

## License

Released under the [MIT License](LICENSE).
