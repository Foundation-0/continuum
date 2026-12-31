# Operator map for collective synchronisation

Every statement in the theorem tables is proved in `lean/AvianSyncPureMath.lean`, namespace `AvianSync`, under the name in the left column. The map can be used without reading the proofs: each section gives the operator, the hypotheses, the safe parameter region and the case that breaks it.

Section 9 lists what is not proved. Read it before relying on a cost estimate or on a continuum statement.

## 1. Symbols

| Symbol | Meaning | Range |
|---|---|---|
| `v_i`, `s_i` | heading and spin of agent `i`, vectors in `R^3` | `v_i · v_i = 1` in applications; the theorems keep any norm |
| `χ`, `η`, `J` | inertia, friction, stiffness | `χ > 0`, `η ≥ 0`, `J > 0` unless a row says otherwise |
| `W_ij` | coupling weight, row `i` listens to column `j` | real; symmetry is always stated when used |
| `λ` | Laplacian eigenvalue of the weight graph | `λ ≥ 0` for symmetric weights |
| `K` | mode stiffness `J λ`; in section 8, the phase coupling | `K > 0` |
| `Δt` | time step | `x = Δt² (J/χ) λ`, `a = η Δt / (2χ)`, `b = η Δt / χ` |
| `τ` | feedback delay | `τ ≥ 0` |
| `c` | wave speed `sqrt(J/χ)` | |

## 2. Limits at a glance

| Question | Exact answer | Theorem |
|---|---|---|
| Which modes oscillate? | `λ > η² / (4 J χ)` | `underdamped_root`, `overdamped_root` |
| Up to what length does the lowest nonzero mode of a free segment oscillate? | `L < 2π sqrt(Jχ) / η` | `critical_diameter` |
| Largest step, centred friction | `Δt² (J/χ) λ_max < 4`, for every `η > 0` | `leapfrog_damped_iff` |
| Largest step, one-sided friction | `Δt² (J/χ) λ_max < 4 - 2 η Δt / χ` | `explicit_friction_iff` |
| Largest delay | `τ < arctan(η / (χ ω_c)) / ω_c` at `K = J λ_max` | `delay_threshold`, `network_delay_stable` |
| Simple safe delay | `τ < η / K` | `tauCrit_lower_bound` |
| Strict modal decay on a directed graph, nonzero eigenvalue `μ` | `J χ (Im μ)² < η² Re μ` | `complex_mode_stable_iff` |
| Friction that relaxes the slowest mode fastest | `η = 2 sqrt(χ J λ_1)` | `relaxation_rate_bound`, `optimal_damping_attained` |
| Is total spin conserved from every configuration? | at `η = 0`, iff `W` is symmetric | `spin_conservation_iff_symmetric` |
| Far-field error, order `p`, ratio `ρ < 1` | `ρ^(p+1) / (1 - ρ)` relative to `Σ abs(m) / R` | `cluster_multipole_error` |
| Does a stage lock to its leader? | iff `abs(detuning) ≤ K` | `lock_exists_iff`, `chain_lock_iff` |

## 3. Spin dynamics on a weighted graph

### Operators

```
field(J, W, v)_i = J Σ_j W_ij v_j
dv_i/dt = (1/χ) s_i × v_i
ds_i/dt = v_i × field(J, W, v)_i - (η/χ) s_i
energy  = (1/(2χ)) Σ_i s_i·s_i + (J/2) Σ_i Σ_j W_ij (1 - v_i·v_j)
```

The double sum runs over ordered pairs, so an undirected edge enters twice. The predicate `IsISM χ η J W v s` says that `v`, `s` solve these equations for all times.

### Conserved and decaying quantities

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `hasDerivAt_dot` | `(f·g)' = f'·g + f·g'` | `f`, `g` differentiable |
| `linear_decay` | `y' = -a y` implies `y(t) = exp(-a t) y(0)` | |
| `spin_pair_invariants` | `v·v` constant and `s·v = exp(-η t/χ) (s·v)(0)` | any driving field `h(t)` in place of `field` |
| `ism_norm_sq_const` | `v_i·v_i` constant | none on `W` |
| `ism_spin_dot_heading` | `s_i·v_i = exp(-η t/χ) (s_i·v_i)(0)` | none on `W` |
| `ism_orthogonality_preserved` | `s_i·v_i = 0` at time 0 stays 0 | none on `W` |
| `exchange_torque_sum_zero` | `Σ_i v_i × field_i = 0` | `W` symmetric |
| `ism_total_spin` | `Σ s_i(t) = exp(-η t/χ) Σ s_i(0)` | `W` symmetric |
| `ism_total_spin_conserved` | `Σ s_i` constant | `W` symmetric, `η = 0` |
| `ism_energy_dissipation` | `dE/dt = -(η/χ²) Σ s_i·s_i` | `W` symmetric, `χ ≠ 0` |
| `ism_energy_antitone` | energy never increases | `W` symmetric, `η ≥ 0`, `χ ≠ 0` |
| `spin_conservation_iff_symmetric` | torque sum vanishes for all unit headings iff `W_ij = W_ji` | `J ≠ 0` |
| `collective_turn` | a common turn with rate `a exp(-η t/χ)` solves the system | `χ, η ≠ 0`, any `W` |

`spin_pair_invariants` covers the continuum equation at each point (`h = J ∇²v`), directed weights and delayed couplings, because it assumes nothing about `h`.

### Reversible part

```
se3Bracket((a,b),(a',b')) = (a × a', a × b' - a' × b)
lpBracket(s,v)(F,G)       = s·(F_s × G_s) + v·(F_s × G_v - G_s × F_v)
hamField(s,v)(H)          = (H_s × s + H_v × v, H_s × v)
```

| Theorem | Statement |
|---|---|
| `se3Bracket_skew`, `se3Bracket_jacobi` | the bracket is a Lie bracket |
| `hamField_generates_bracket` | `{F,H}` is the derivative of `F` along `hamField H` |
| `lpBracket_skew`, `reversible_power_zero` | `{F,G} = -{G,F}`, so `{H,H} = 0`: the reversible part does no work |
| `casimir_heading_norm`, `casimir_spin_dot_heading` | `v·v` and `s·v` commute with every observable |
| `hamField_is_ism` | gradient `(s/χ, -h)` gives the undamped spin equation |

### Dissipative part

The friction operator acts on the spin and one bath energy coordinate `e`:

```
friction(s)(a, e) = (η T r, -(η T/χ) s·r),    r = a - (e/χ) s
```

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `friction_symm` | symmetric | |
| `friction_quadratic` | quadratic form equals `η T (r·r)` | |
| `friction_psd` | positive semidefinite | `η, T ≥ 0` |
| `friction_energy_degenerate` | annihilates the energy gradient `(s/χ, 1)` | |
| `friction_entropy_drive` | on the entropy gradient `(0, 1/T)` returns `(-(η/χ) s, (η/χ²) s·s)` | `T ≠ 0` |
| `bare_friction_degenerate_iff` | without the bath coordinate the energy degeneracy holds only at `s = 0` | `η, χ ≠ 0` |

### Friction alone cannot carry waves

| Theorem | Statement |
|---|---|
| `gradient_flow_no_rotation` | if `M ≥ 0`, `H` symmetric, `w > 0` and `(MH)² x = -w x`, then `x = 0` |
| `no_magnetic_law_from_friction` | if `v × b = -M H v` for all `v`, then `b = 0` |
| `oscillator_not_gradient` | the generator `[[0,1],[-K,0]]`, `K > 0`, is never `-M H` |

An oscillating mode therefore needs a skew (inertial) part. This is an algebraic obstruction: increasing the stiffness or adding more friction does not remove it.

### Planar reduction, continuum balance, exact rotation step

| Theorem | Statement |
|---|---|
| `heading_deriv` | `(cos θ, sin θ, 0)' = (0,0,θ') × (cos θ, sin θ, 0)` |
| `planar_torque_exact` | `v × v_xx = (0, 0, θ_xx)`: the `θ_x²` term cancels |
| `planar_graph_reduction` | solutions of `χ θ_i'' + η θ_i' = J Σ_j W_ij sin(θ_j - θ_i)` give solutions of the spin system |
| `continuum_energy_balance` | `∂_t[(1/(2χ)) s·s + (J/2) v_x·v_x] + ∂_x[-J v_x·v_t] = -(η/χ²) s·s` |
| `cayley_den_pos` | the denominator `1 + a·a` is positive |
| `cayley_norm_sq`, `cayley_axis_dot` | the step below keeps `v·v` and `a·v` exactly |

```
cayley(a, v) = v + (2/(1 + a·a)) (a × v + a × (a × v))
```

The Cayley step uses only field operations, so rational headings stay rational and never need renormalising.

## 4. Modes, time steps and delay

### Damped wave equation on a graph

`χ θ'' + η θ' + J L θ = 0`, where `L` is the graph Laplacian. A Laplacian eigenvector `u` reduces it to one quadratic.

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `telegrapher_mode` | `exp(zt) u` is a mode iff `χ z² + η z + J λ = 0` | `L u = λ u`, `u ≠ 0`, complex `λ` allowed |
| `exists_complex_sqrt` | every complex number has a square root | |
| `dispersion_iff` | with `z = -iω`: `(ω + iη/(2χ))² = (J/χ) λ - (η/(2χ))²` | `χ ≠ 0` |
| `quad_root_parts` | real and imaginary parts of a real quadratic at a complex root | |
| `underdamped_root` | `Re z = -η/(2χ)`, `(Im z)² = (J/χ) λ - (η/(2χ))²` | `λ > η²/(4Jχ)` |
| `overdamped_root` | every root is real | `λ < η²/(4Jχ)` |
| `slow_rate_bounds` | slow rate lies in `[Jλ/η, 2Jλ/η]` | `0 < λ`, `4χJλ ≤ η²` |
| `critical_diameter` | `(π/L)² > η²/(4Jχ)` iff `L < 2π sqrt(Jχ)/η` | lowest nonzero mode of a segment with free ends |
| `transit_crossover` | `L/c < η L²/J` iff `L > sqrt(Jχ)/η` | |
| `relaxation_rate_bound` | some root has `Re z ≥ -sqrt(K/χ)`, whatever `η` is | |
| `optimal_damping_attained` | with `η = 2 sqrt(χ K_1)` every root of every mode `K ≥ K_1` has `Re z = -sqrt(K_1/χ)` | |

The two lengths differ by the factor `2π`. The first separates oscillating from non-oscillating behaviour of the lowest mode; the second compares the two time scales `L/c` and `η L²/J`.

### Time stepping

```
centred friction:   (1+a) u_{n+2} - 2 u_{n+1} + (1-a) u_n + Δt² (J/χ) L u_{n+1} = 0
one-sided friction: root equation z² - (2 - b - x) z + (1 - b) = 0
```

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `leapfrog_mode` | on an eigenvector the scheme is `(1+a) z² - (2-x) z + (1-a) = 0` | |
| `jury_lt` | both roots of `z² - p z + q` satisfy `‖z‖ < 1` iff `abs(p) < 1 + q` and `q < 1` | `p`, `q` real |
| `leapfrog_damped_iff` | decay iff `0 < x < 4`, with no dependence on `a` | `a > 0` |
| `leapfrog_unimodular_iff` | all roots have modulus one iff `0 ≤ x ≤ 4` | `η = 0` |
| `leapfrog_endpoint_growth` | at `x = 4` the orbit `n (-1)^n` is an unbounded solution | `η = 0` |
| `explicit_friction_iff` | decay iff `0 < b` and `0 < x < 4 - 2b` | |

At `x = 4` unit modulus does not give bounded orbits, so an undamped design needs the strict inequality.

### Directed graphs

| Theorem | Statement |
|---|---|
| `complex_mode_stable_iff` | `z² + b z + (p + iq) = 0`, `b > 0`: both roots have `Re z < 0` iff `q² < b² p` |
| `complex_mode_undamped_unstable` | `b = 0`, `q ≠ 0`: some root has `Re z > 0` |
| `local_update_cone` | after `n` local updates the value at `i` depends only on data within `n` hops |

With `b = η/χ` and `p + iq = (J/χ) μ` the first row becomes `J χ (Im μ)² < η² Re μ`. The third row applies to any local rule, linear or not: on a graph of diameter `D`, no local rule spreads information across in fewer than `D` steps.

### Delayed feedback

`χ θ'' + η θ' + K θ(t - τ) = 0`, with characteristic function `delayChar = χ z² + η z + K exp(-τ z)`.

```
omegaC  = sqrt((sqrt(η⁴ + 4 χ² K²) - η²) / (2 χ²))
tauCrit = arctan(η / (χ omegaC)) / omegaC
```

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `omegaC_spec` | `omegaC > 0` and `χ² ω⁴ + η² ω² = K²` | |
| `delayChar_parts`, `delayChar_of_parts` | a root is the same as its two real equations | |
| `tauCrit_nonneg`, `tauCrit_undamped` | `tauCrit ≥ 0`; it is 0 when `η = 0` | |
| `delay_crossing` | at `τ = tauCrit`, `z = i omegaC` is a root | |
| `delay_root_im_le` | a root with `Re z ≥ 0` has `Im z ≤ omegaC` | `τ ≥ 0` |
| `delay_quadrant_free` | no root with `Re z ≥ 0`, `Im z ≥ 0` | `0 ≤ τ < tauCrit` |
| `delay_stable_below` | every root has `Re z < 0` | `0 ≤ τ < tauCrit` |
| `delay_unstable_above` | some root has `Re z > 0` | `τ > tauCrit` |
| `delay_threshold` | all roots have `Re z < 0` iff `τ < tauCrit` | `τ ≥ 0` |
| `undamped_delay_unstable` | some root has `Re z > 0` for every `τ > 0` | `η = 0` |
| `omegaC_mono`, `tauCrit_antitone` | `omegaC` rises and `tauCrit` falls with `K` | |
| `tauCrit_lower_bound` | `η/K ≤ tauCrit` | |
| `network_delay_stable` | all modes `0 < K ≤ K_max` are stable when `τ < tauCrit(K_max)` | `τ ≥ 0` |

The mode `K = 0` (a uniform rotation of the whole group) always has the root `z = 0`. It is neutral, and the delay theorems do not cover it.

## 5. Kernels and the loxodromic subgroup

### Operators

```
γ = κ - i k,   γ² = (-χ ω² - i η ω) / J,   κ > 0
transfer(γ, x) = exp(-γ x)
green1(γ, x)   = transfer(γ, |x|) / (2γ)          solves -G'' + γ² G = δ on the line
green3(γ, r)   = exp(-γ r) / (4π r)
loxo(z)        = diag(exp(z/2), exp(-z/2))        acts on m as m → exp(z) m
```

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `decaying_root_exists_unique` | exactly one `γ` with `γ² = D`, `Re γ > 0` | `Re D > 0` or `Im D ≠ 0` |
| `re_im_ext` | equality of `a + bi` and `c + di` splits into parts | |
| `telegrapher_symbol_iff` | the equation for `γ` is `κ² - k² = -χω²/J` and `2κk = ηω/J` | `J ≠ 0` |
| `attenuation_bound` | `κ² < η²/(4Jχ)` at every frequency `ω ≠ 0` | `κ > 0` |
| `transfer_deriv`, `transfer_add` | `T' = -γ T`; `T(x+y) = T(x) T(y)` | |
| `green1_ratio` | `green1(x)/green1(0) = transfer(abs(x))` | `γ ≠ 0` |
| `green1_factor` | for `x ≥ y ≥ z` the normalised kernel from `z` to `x` is the product of the two pieces | `γ ≠ 0` |
| `green1_backtrack_defect` | going out by `p` and back by `q` gives `T(abs(p-q)) T(2 min(p,q))`, never `T(abs(p-q))` | `Re γ > 0`, `p, q > 0` |
| `green1_weak` | `∫ G (-φ'' + γ² φ) = φ(0)` over `[-R, R]` | `φ`, `φ'` vanish at `±R` |
| `loxo_det`, `loxo_add`, `loxo_action` | determinant 1; `loxo(z+w) = loxo(z) loxo(w)`; action by `exp z` | |
| `green1_is_loxodromic` | `(green1(x)/green1(0)) m` is the action of `loxo(x(-κ + ik))` on `m` | `κ ≠ 0`, `x ≥ 0` |

In one dimension the normalised kernel is a one-parameter subgroup with radial rate `-κ` and twist `k` per unit length. One complex number per link is enough to transport it, provided the points are visited in order.

### Where the factorisation stops

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `green3_radial` | `r G` satisfies the one-dimensional equation | |
| `green3_defect` | `G(r+s) = 4π (rs/(r+s)) G(r) G(s)` | `r, s > 0` |
| `cauchy_kernel_injective` | the matrix `1/(r_i + s_j)` is injective | distinct positive points |
| `green3_full_rank` | the matrix `green3(r_i + s_j)` is injective at every size `N` | distinct positive points |
| `green3_not_separable` | `green3(r+s)` is not `a(r) b(s)` | |
| `unitary_obstruction` | if `A* P A = P` with `P` positive definite, every eigenvalue of `A` has modulus 1 | |
| `loxodromic_no_inner_product` | no positive definite `P` is invariant under `loxo z` | `Re z ≠ 0` |
| `parabolic_no_inner_product` | none for `[[1,1],[0,1]]` either, although its eigenvalues are 1 | |
| `twisted_loxodromic_no_form` | not even an indefinite invariant form on `C²` | `Re z ≠ 0`, `exp(i Im z) ≠ 1` |
| `hermitian_det_invariant` | `det(A X A*) = det X` | `det A = 1` |
| `hermitian_det_minkowski` | `det [[t+z, x-iy],[x+iy, t-z]] = t² - x² - y² - z²` | |

Full rank at every size for these distinct positive radius-sum samples excludes a fixed-rank separable representation exact on all such inputs; it does not exclude approximation, rank-deficient special configurations or arbitrary nonlinear state representations. The structure that survives is the determinant form on Hermitian matrices, of signature `(1,3)`.

## 6. Neighbour graphs

### Operators

```
closer(d)(i,j)  = { l ≠ i : d(i,l) < d(i,j) }
knn(d, k)(i,j)  : j ≠ i and card closer(d)(i,j) < k          (i lists j)
lap(W)          = diag(row sums) - W
metricAdj(X, r) : i ≠ j and dist(X_i, X_j) ≤ r
unionRel(R)     : R(i,j) or R(j,i)
mutualRel(R)    : R(i,j) and R(j,i)
```

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `knn_order_invariant` | a strictly increasing function of the distances leaves `knn` unchanged | |
| `knn_similarity_invariant` | so does any map scaling all distances by one factor | factor `> 0` |
| `knn_homothety_invariant` | so does `x → αRx + t` | `α > 0`, `R` a linear isometry |
| `knn_laplacian_homothety_invariant` | the Laplacian is the same matrix, hence the same spectrum | as above |
| `closer_card_lt` | at most `N - 2` points are strictly closer than a given neighbour | |
| `knn_out_degree` | every out-degree equals `k` | distances from `i` pairwise distinct, `k + 1 ≤ N` |
| `metric_disconnects` | for fixed `r` some dilation removes every edge | points distinct, `r > 0` |
| `metric_completes` | for fixed `r` some contraction gives the complete graph | `r > 0` |
| `edgeless_laplacian_zero` | without edges the Laplacian is 0 | |
| `knn_reciprocal_of_card_le_two` | with at most two points the relation is reciprocal | |
| `unionRel_symm`, `mutualRel_symm` | both symmetrisations are symmetric | |
| `union_reach_iff_weak` | reachability in the union graph is weak connectivity of the directed graph | |
| `union_knn_restores_spin`, `mutual_knn_restores_spin` | total torque vanishes for either symmetrisation | any relation, any headings |

### Counterexamples

| Theorem | Data | What fails |
|---|---|---|
| `knn_not_reciprocal`, `knn_not_reciprocal_real` | points 0, 2, 3 on a line, `k = 1` | 0 lists 2, but 2 lists 3 |
| `directed_knn_breaks_spin` | the same points | total torque is nonzero for some unit headings |
| `mutual_can_disconnect` | points 0, 1, 3, `k = 1` | the mutual graph isolates the last point; the union graph is connected |
| `union_can_disconnect` | points 0, 1, 10, 11, `k = 1` | even the union graph splits |
| `row_normalised_not_symmetric` | path on three vertices | dividing rows by degree destroys the symmetry of `W` |
| `flock5_table`, `flock5Lap_eq` | points (1,1), (3,3), (4,3), (3,0), (0,2), `k = 2` | adjacency table and Laplacian written out |
| `directed_knn_complex_eigenvalue` | the same five points | the Laplacian has a non-real eigenvalue |
| `directed_flock_flutter` | the same five points, `η = 0` | a mode grows for every `χ, J > 0` |

Three points is the smallest size at which reciprocity can fail. The union rule keeps weak connectivity and restores the zero torque sum; it does not create connectivity that the directed graph lacks. Dividing by the degree after symmetrising undoes the repair.

## 7. Far field and projection

### Operators

```
cb(n)        = binom(2n, n) / 4^n
zonal(n, t)  = Σ_{a+b=n} cb(a) cb(b) cos((a - b) t)          Legendre polynomial at cos t
farField(p, x, y) = Σ_{n ≤ p} zonal(n, angle(x,y)) ‖y‖^n / ‖x‖^(n+1)
proj(w, ρ)(x, u)  = ∫_0^∞ ρ(x + r u) w(r) dr
shadow(x, A)      = { u : x + r u ∈ A for some r > 0 }
```

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `centralBinom_convolution` | `Σ_{a+b=n} binom(2a,a) binom(2b,b) = 4^n` | |
| `cb_nonneg`, `cb_le_one`, `cb_convolution` | `0 ≤ cb ≤ 1` and the convolution square is 1 | |
| `zonal_abs_le_one`, `zonal_aligned` | `abs(zonal) ≤ 1`, with value 1 at `t = 0` | |
| `zonal_generating` | `Σ zonal(n,t) r^n = 1/sqrt(1 - 2r cos t + r²)` | `0 ≤ r < 1` |
| `geometric_tail` | `Σ_{n>p} r^n = r^(p+1)/(1-r)` | `0 ≤ r < 1` |
| `zonal_truncation` | remainder of order `p` is at most `r^(p+1)/(1-r)` | `0 ≤ r < 1` |
| `zonal_truncation_sharp` | equality when source and target are aligned | `0 ≤ r < 1` |
| `multipole_point` | `abs(1/‖x-y‖ - farField) ≤ (1/‖x‖) ρ^(p+1)/(1-ρ)`, `ρ = ‖y‖/‖x‖` | `‖y‖ < ‖x‖` |
| `cluster_multipole_error` | cluster of radius `a` at distance `R`: error at most `(Σ abs(m_i)/R) ρ^(p+1)/(1-ρ)`, `ρ = a/R` | `0 ≤ a < R`, signed masses allowed |
| `inverse_square_tail` | for `1/(1-r)²` the remainder is `r^(p+1)/(1-r) (p + 1 + 1/(1-r))` | `r < 1` |
| `inverse_square_no_uniform_constant` | no constant `C`, independent of `p`, bounds it by `C r^(p+1)/(1-r)` | `0 < r < 1` |
| `harmonic_count` | `Σ_{n≤p} (2n+1) = (p+1)²` | |
| `cost_crossover` | `N(k + (p+1)²) < N(N-1)` iff `k + (p+1)² < N - 1` | `N > 0` |
| `proj_dilation` | with weight `r^m`, dilating the density by `α` about the observer multiplies `proj` by `α^(m+1)` | `α > 0` |
| `shadow_union`, `shadow_dilation` | shadows respect unions and ignore dilation about the observer | `α > 0` |
| `shadow_occluded` | a body inside a dilated copy of `A` adds nothing to the shadow of `A` | `α > 0` |
| `shadow_additive_iff` | counts of two finite shadows add iff they are disjoint | |

The constant 1 in the truncation bound cannot be lowered, since aligned points attain it. For the aligned inverse-square example, the exact tail has its factor `p + 1 + 1/(1-r)`; no general off-axis tail is established here.

A projection is not a sum over bodies once two of them share a direction. Pairwise superposition is valid for potentials and invalid for silhouettes.

## 8. Phase locking and schedules

### Phase locking

`ψ' = d - K sin ψ`, with detuning `d` and coupling `K > 0`.

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `lock_exists_iff` | a constant solution exists iff `abs(d) ≤ K` | |
| `lock_stable` | a constant solution with slope `-sqrt(K² - d²) < 0` | `abs(d) < K` |
| `phase_slip` | `ψ(t) ≥ ψ(0) + (d - K) t` for `t ≥ 0`, unbounded when `d > K` | |
| `lock_exact_solution` | `ψ(t) = 2 arctan(c exp(-K t))` | `d = 0` |
| `chain_lock_iff` | a one-way chain locks to frequency `ω_0` iff `abs(ω_0 - ω_i) ≤ K` at each stage | any length, any phase lags |
| `bidirectional_lock_iff` | a two-way chain locks to `Ω` iff `Σ_j (ω_j - Ω) = 0` and every partial sum has `abs ≤ K` | |

A one-way chain does not accumulate detuning, while a two-way chain does: its condition is on partial sums, so many small detunings of one sign can exceed `K`.

### Wavefront and barrier schedules

`T(i,k)` is the duration of stage `i` on wave `k`, over the rationals.

```
wave(i,k)         = max(wave(i-1,k), wave(i,k-1)) + T(i,k)      missing terms omitted
barrier           : cycle m runs all jobs with i + k = m and lasts c(m) ≥ T(i,k)
runMax(t)(i)      = max(t_0, ..., t_i)
spike(M,a,b)(i,k) = b if k mod M = i, else a
slowCount(M,i,k)  = i + floor((k + M - i)/M)
```

| Theorem | Statement | Extra hypotheses |
|---|---|---|
| `wave_le_barrier` | `wave(i,k) ≤ Σ_{m ≤ i+k} c(m)` | `c` covers all jobs, `i < M` |
| `wave_ge_stage_work` | `wave(i,k) ≥ Σ_{m ≤ k} T(i,m)` | `T ≥ 0` |
| `wave_constant` | `wave(i,k) = Σ_{j ≤ i} t_j + k runMax(t)(i)` | durations independent of `k` |
| `constant_gap` | against a barrier with every cycle of length `runMax(t)(i)`, the wavefront saves `Σ_{j ≤ i} (runMax(t)(i) - t_j)`, independent of `k` | as above |
| `slowCount_wave_step`, `slowCount_stage_step` | `slowCount` grows by at least 1 on entering a slow job | `i < M`; `i + 1 < M` |
| `wave_spike_bound` | `wave ≤ (i+k+1) a + (b-a) slowCount(M,i,k)` | `a ≤ b`, `i < M` |
| `slow_job_every_cycle` | every cycle `m ≥ M` contains a slow job | `M` odd |
| `rotating_delay_gap` | over `Mq` waves the barrier loses at least `(b-a)((M-1)q - M)` | `M` odd, `q ≥ 1`, `a ≤ b` |
| `static_period_iff` | per-stage finish-before-next-start inequality iff `P ≥ T(i,k)` for all jobs; no cross-stage precedence is established | |

With constant durations the wavefront saves a fixed amount once. The saving grows with the number of waves only when the slow job moves between stages. For the rotating delay the loss per wave tends to at least `(b-a)(1 - 1/M)`.

## 9. What is not proved

- **Existence of solutions.** The spin theorems start from a given solution. `collective_turn` shows that the hypotheses can be met; general well-posedness is not formalised.
- **Continuum equation.** The continuum results are pointwise identities under stated differentiability, in one space dimension for `continuum_energy_balance` and `planar_torque_exact`.
- **Segment spectrum.** The lowest nonzero free-segment eigenvalue `(π/L)²` is an input, not derived by the formalisation.
- **Transit times.** `transit_crossover` compares the expressions `L/c` and `ηL²/J`. It does not derive an arrival time from the partial differential equation.
- **Cost of the far field.** `farField` uses the angle between each source and the target. The addition theorem that splits it into `2n + 1` products of source and target factors is not formalised, and `cost_crossover` is arithmetic on assumed counts. It does not count the work of building expansions.
- **Screened kernels.** The far-field bound covers `1/r`. The aligned `1/r²` kernel has its own tail. No bound is given for `exp(-γr)/r`.
- **Nonlinear stability.** `lock_stable` is a linearisation; basins of attraction appear only for `d = 0`, through the exact solution.
- **Combined limits.** Step size, delay and directed coupling are treated one at a time. Delay on a graph with non-real eigenvalues is not treated.
- **Even `M`.** For even `M`, a cycle can miss every slow job (the script exhibits `M = 4`), so `rotating_delay_gap` is stated for odd `M` only.

## 10. Worked instance

Take `χ = 1`, `η = 4` and a graph with `J λ_max = 15`. The delay data are exact because 9, 12, 15 is a right triangle.

| Quantity | Value | Source |
|---|---|---|
| modes that oscillate | `Jλ > 4` | `underdamped_root` |
| largest centred step | `Δt < 2/sqrt(15)`, about 0.516 | `leapfrog_damped_iff` |
| largest one-sided step | `15 Δt² + 8 Δt < 4`, about 0.314 | `explicit_friction_iff` |
| crossing frequency | `omegaC = 3` | `omegaC_spec` |
| largest delay | `arctan(4/3)/3`, about 0.309 | `delay_threshold` |
| simple safe delay | `4/15`, about 0.267 | `tauCrit_lower_bound` |

Procedure for a new instance:

1. Build the neighbour relation with `knn` and symmetrise it with `unionRel`. Check connectivity separately.
2. Compute `λ_1` (smallest nonzero) and `λ_max`. The displayed strict modal criterion concerns nonzero eigenvalues only; zero eigenvalues (including their multiplicity) require separate analysis. No general stability statement for the zero modes follows from it.
3. Choose `η`. The value `2 sqrt(χ J λ_1)` gives the best worst-case relaxation rate.
4. Choose `Δt` from the row for the friction scheme in use, at `λ_max`.
5. Bound the delay by `tauCrit` at `K = J λ_max`. With `η = 0` there is no admissible positive delay.
