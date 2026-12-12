# KineticPhaseContinuum: Discrete-Velocity Kinetic Closures & Thermodynamic Phase-Stability Braid

Continuum fluid mechanics rests on two fragile algebraic handshakes: a finite discrete-velocity stencil only reproduces Navier–Stokes transport when its low-order velocity moments match Gaussian rank-2 and rank-4 tensors, and an equation of state only supports a stable homogeneous phase outside the locus where its isothermal compressibility inverts sign. This self-contained Pure-`Init` Lean `4.36.0` package (`"packages": []`, zero Mathlib, literal `[]` kernel axioms across all 124 exported theorems) formalizes both handshakes and braids them with the exact Carnahan–Starling hard-sphere virial closure.

## What Is Proved

| Pillar | Core Theorems in [`KineticPhaseContinuum.lean`](KineticPhaseContinuum.lean) | Exact Law / Obstruction |
| :--- | :--- | :--- |
| **Discrete-Velocity Boltzmann & Chapman–Enskog** | `d1q3_weight_normalization`, `d1q3_fourth_moment_gaussian`, `d1q3_sixth_moment_aliasing_defect`, `d1q3_feq_mass_conservation`, `d1q3_feq_momentum_conservation`, `d1q3_feq_euler_flux_closure`, `d2q9_second_moments_isotropic`, `d2q9_fourth_moments_isotropic`, `d2q5_fourth_order_isotropy_obstruction`, `bgk_viscosity_pos_iff`, `chapman_enskog_prandtl_obstruction` | D1Q3 and D2Q9 close 2nd and 4th moments at $c_s^2 = 1/3$ ($c_s^4 = 1/9$) while D1Q3 aliases at 6th order by $-2/9$; every 5-velocity axial D2Q5 stencil satisfies $\sum w_i c_{ix}^2 c_{iy}^2 = 0 \ne c_s^4$; BGK viscosity $\nu = \frac{1}{3}(\tau - \frac{1}{2}) > 0 \iff \tau > \frac{1}{2}$; monatomic Chapman–Enskog $\operatorname{Pr} = \frac{2}{3} \ne 1 = \operatorname{Pr}_{\mathrm{BGK}}$ (restored at ES-BGK anisotropy $\nu_{\mathrm{ES}} = -\frac{1}{2}$). |
| **van der Waals Criticality & Spinodal Dome** | `vdw_critical_compressibility_universal`, `vdw_critical_compressibility_rat_eq_three_eighths`, `vdw_critical_isotherm_cubic_homogeneous`, `vdw_critical_isotherm_pressure_deviation`, `vdw_spinodal_zero_derivative_iff`, `vdw_spinodal_ceiling_factorization`, `vdw_spinodal_zero_pressure_limit`, `vdw_spinodal_mechanical_instability_obstruction` | Critical compressibility $Z_c = \frac{P_c V_c}{R T_c} = \frac{3}{8}$ holds independently of $(a, b, R)$; along $t_r = 1$, $v_r^2(3v_r - 1)(p_r - 1) = -3(v_r - 1)^3$; the spinodal dome $t_{\mathrm{spin}}(v_r) = \frac{(3v_r - 1)^2}{4 v_r^3}$ obeys $4v_r^3 - (3v_r - 1)^2 = (v_r - 1)^2(4v_r - 1) \ge 0$ for $v_r > \frac{1}{3}$, crosses zero pressure at $t_{\mathrm{spin}}(\frac{2}{3}) = \frac{27}{32}$, and forces $(\partial p_r / \partial v_r)_{t_r} > 0$ for $t_r < t_{\mathrm{spin}}(v_r)$. |
| **Carnahan–Starling & Percus–Yevick Braid** | `py_virial_numerator_expanded`, `carnahan_starling_convex_braid_poly`, `carnahan_starling_rat_benchmarks`, `carnahan_starling_strict_route_sandwich`, `cs_virial_factorization`, `virial_coeff_convex_braid`, `virial_route_divergence_factorization`, `virial_route_strict_divergence_ge_4` | Exact $(\frac{2}{3}, \frac{1}{3})$ convex combination $\frac{2}{3} Z_{\mathrm{PY}}^{(c)} + \frac{1}{3} Z_{\mathrm{PY}}^{(v)} = Z_{\mathrm{CS}}$ with $Z_{\mathrm{PY}}^{(v)} < Z_{\mathrm{CS}} < Z_{\mathrm{PY}}^{(c)}$ on $0 < \eta < 1$, virial coefficients $c_n = n^2 + n - 2 = (n - 1)(n + 2)$, exact $B_2 = 4, B_3 = 10$ route coincidence, and $c_n^{\mathrm{CS}} - c_n^{(v)} = (n - 2)(n - 3) > 0$ for $n \ge 4$. |

## Scope Note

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
