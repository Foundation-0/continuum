# Finite resolution, equilibrium and their limits: exact identities and obstructions for an entropic Madelung action

Work-in-progress draft for collaboration alongside #101 and #102. The mathematical claims below are staged with exact symbolic checks. Section 1.5 records an independent zero-shared-code confirmation and credits the published prior art.

## Labels and scope

- **Proved**: a complete argument is given here.

- **Checked**: also confirmed by `verify_entropic_madelung.py` (SymPy and exact rational arithmetic, no floating point) or by `verify_flat_space_instability.py` (exact `Fraction` arithmetic and Barnes-Rivers projectors).

- **4x4 model**: the action in the source session, with `X = alpha M g^-1 - beta Ric g^-1`.

- **Three-block theory**: the curvature operator `R + Ric + Riem` of Bianconi's Gravity from Entropy.

- No novelty claim is made. Most results are standard facts applied to this model.

## Part 1. The three algebraic obstructions and their resolution

### 1.1 Auxiliary action

Let `Y = I + X` and let `H` be an invertible endomorphism field.

- Printed: `L_p = Tr[ln H - H + I - (H-I)X]`
- Repaired: `L_r = Tr[ln H - H + I - HX]`

**Theorem 1.1 (proved, checked).** Both have stationary equation `H^-1 = I + X`. On shell, `L_r = -Tr ln(I+X)` and `L_p = Tr X - Tr ln(I+X)`.

*Proof.* `delta Tr ln H = Tr H^-1 delta H`, so both variations are `Tr[(H^-1 - I - X) delta H]`. On shell `H + HX = I`, hence `Tr(-H + I - HX) = 0`. The printed action has `+Tr X` in addition.

The source agrees with the repair. Equation (50) of Gravity from Entropy reads `L = -Tr ln Theta - Tr G(Y - Theta)`. Eliminating `Theta = G^-1` gives `Tr[ln G - G + I - GX]`, which is `L_r`.

**Expansion.** `-Tr ln(I+X) = -Tr X + 1/2 Tr X^2 - 1/3 Tr X^3 + O(X^4)`. The Einstein-Hilbert and Klein-Gordon terms are exactly `-Tr X`. The printed action therefore starts at `1/2 Tr X^2` and contains neither.

**Theorem 1.2 (proved).** No invertible local field redefinition that fixes the flat vacuum absorbs `Tr X`.

*Proof.* `H` is algebraic, so its stationary value does not depend on its parametrisation. `L_p` has a stationary point at `X = 0` and `-Tr ln(I+X)` does not; an invertible change preserves stationary points. The scalar substitution `y = (1+x)exp(-x) - 1` does turn one into the other, but `y'(0) = 0`, so it is not invertible.

At `g = eta, phi = 0`, the second variation in the `phi` direction is the Klein-Gordon form for `L_r` and zero for `L_p`, since `X` is already quadratic in `phi`.

**The cosmological constant term is a separate defect.** Varying a local `Lambda` in the printed `-2 beta Lambda sqrt(-g)` gives `sqrt(-g) = 0`. Two prescriptions work: the auxiliary-volume form `L_Lambda = (6 beta Lambda / omega)(omega - sqrt|g|)` of Gravity from Entropy, or the covariant addition `2 beta integral Lambda(partial_mu tau^mu - sqrt(-g))`.

In both, `Lambda` multiplies only the volume and cannot cancel `Tr X`.

**Theorem 1.3 (proved, checked).** For positive `Y`, the printed on-shell value is `Tr Y - n - ln det Y`, twice the relative entropy of the Gaussian with covariance `Y` to the standard one. It is nonnegative and vanishes exactly at `X = 0`.

**Theorem 1.4 (proved).** A divergence cannot have Einstein-Hilbert as its leading term. If `D(X)` is differentiable at `0` with `D >= 0 = D(0)`, its linear term vanishes.

These two readings exclude each other. An action that measures mismatch and is least when geometry and matter agree has no Einstein-Hilbert term. An action with that term takes both signs and is only stationary. They coincide only under `Tr X = 0`, which removes the Einstein-Hilbert term.

### 1.2 One action, all equations

Variables: `g` Lorentzian with signature `(-+++)`, `H` a `g`-self-adjoint endomorphism field, `rho = u^2 >= 0`, `theta` the phase, constants `alpha, beta`, fixed `Lambda`, compact-support variations.

    S = ell^-4 integral sqrt(-g) { Tr[ln H - H + I - H X] - 2 beta Lambda }
    X = alpha g^-1 M - beta g^-1 Ric
    M_{mu nu} = N_{mu nu} + (m^2 c^2 / hbar^2) rho g_{mu nu}
    N_{mu nu} = rho theta_mu theta_nu / hbar^2 + rho_mu rho_nu / (4 rho)

Write `P^{mu nu} = H^mu_lambda g^{lambda nu}`, which is symmetric.

**Theorem 1.5 (proved; checked in cosmological and static spherical geometries).** The Euler-Lagrange equations are:

| Field | Equation |
|---|---|
| `H` | `H^-1 = I + X` |
| `theta` | `nabla_mu(rho P^{mu nu} nabla_nu theta) = 0` |
| `rho` | `P^{mu nu} theta_mu theta_nu / hbar^2 + (m^2 c^2 / hbar^2) Tr H - rho^-1/2 nabla_mu(P^{mu nu} nabla_nu sqrt rho) = 0` |
| `g` | `(H Ric)_{(mu nu)} - 1/2 g_{mu nu} Tr(H g^-1 Ric) + D_{mu nu} + (Lambda_H + Lambda)g_{mu nu} = (alpha/beta)[(HN)_{(mu nu)} - 1/2 g_{mu nu} Tr(H g^-1 M)]` |

with `Lambda_H = (1/2 beta) Tr(H - I - ln H)` and

    D_{mu nu} = 1/2 [ g_{mu nu} nabla_a nabla_b P^{ab} + Box P_{mu nu} - 2 nabla_a nabla_{(mu} P_{nu)}^a ].

The source needs these corrections: the printed action weights matter by `H - I`, so its phase and density equations vanish at `H = I`; the Bohm term has coefficient `1/sqrt rho`, not `1/(2 sqrt rho)`, with no remainder; `Tr(m^2 rho I) = 4 m^2 rho`, so at `H = I` the mass is `2m`, not `m`; `alpha/beta = 16 pi G / c^4` for kinetic term `-|grad phi|^2` and `8 pi G / c^4` for `-1/2 |grad phi|^2`.

A boundary term for fixed-metric problems is not derived here.

The equations are dependent. Coordinate invariance gives `nabla^mu E_{mu nu} = 0` whenever the other equations hold. Where `grad rho` and `grad theta` are linearly independent, the `H` and `g` equations imply the two matter equations.

**Theorem 1.6 (proved, checked). Exact vacuum branch.** Let `Ric = lambda g` with `beta lambda < 1` and `phi = 0`. Then `H = (1 - beta lambda)^-1 I` is constant, `D = 0`, and all equations hold iff `Lambda = -lambda/(1 - beta lambda) - (2/beta) ln(1 - beta lambda) = lambda - beta^2 lambda^3/3 + O(beta^3)`.

For `Lambda = 0`, every Ricci-flat metric is an exact solution with `H = I`.

### 1.3 Domain of the logarithm

**Theorem 1.7 (proved, checked). `det > 0` is strictly weaker than positivity.** `diag(-1,-2)` has determinant `2` and no real logarithm. A real logarithm commutes with it and is diagonal, so its exponential has positive entries. `diag(-1,-2,1,1)` is the 4x4 case.

**Theorem 1.8 (proved). The auxiliary form knows the correct domain in Riemannian signature.** For symmetric `Y`, the supremum over `H > 0` of `ln det H - Tr H Y + n` is `-ln det Y` if `Y > 0`, and `+infinity` otherwise.

*Proof.* For `Y > 0` the function is strictly concave with maximum at `H = Y^-1`. If `v^T Y v <= 0` for some `v` nonzero, take `H = I + s v v^T`; the value grows like `ln(1 + s|v|^2)` and is unbounded.

**Theorem 1.9 (proved, checked). The signature decides whether the wall can be passed.**

- Riemannian: the component of `{det Y > 0}` connected to `I` is the positive cone, because eigenvalues are real and cannot reach zero.
- Lorentzian: `R(p) = [[cos p, -sin p], [sin p, cos p]]` is self-adjoint for `diag(-1,1)`, has `det R(p) = 1` for all `p`, and joins `I` to `-I`. The density `-ln det` is zero along the path.

- From `-I` one continues to `diag(-1,-1-s)` with positive determinant and no real logarithm for `s > 0`.

Four consequences: `det G > 0` as printed fails even in vacuum since `det g < 0`; the condition belongs on `Y = g^-1 G`; a correct Lorentzian domain excludes eigenvalues in `(-infinity, 0]`; the stationary `H` is a saddle, not a maximum. Finite action is not a barrier: `integral_0^1 -ln z dz = 1`, so an eigenvalue can reach zero at finite action.

### 1.4 Rotating horizons

Let `Delta(r,a) = Delta_0(r) + a^2 Delta_2(r) + O(a^4)` and `kappa_- = Delta'(r_-)/(2(r_-^2 + a^2))`, up to sign.

**Theorem 1.10 (proved, checked).** Let `Delta` be `C^2` jointly in `r` and `s = a^2`, with `Delta_0(r_0) = 0` and `Delta_0'(r_0)` nonzero. For small `a` there is a unique root near `r_0` and

    r_-(a) = r_0 - a^2 Delta_2(r_0)/Delta_0'(r_0) + O(a^4)
    Delta'(r_-(a),a) = Delta_0'(r_0) + a^2[Delta_2'(r_0) - Delta_2(r_0) Delta_0''(r_0)/Delta_0'(r_0)] + O(a^4)

So `kappa_-(a)` stays nonzero for small `a` when `r_0 > 0`.

**Theorem 1.11 (proved).** With `Delta(0) > 0`, `Delta > 0` at large `r`, `Delta` analytic, and only positive zeros `r_- < r_+` with `r_+` simple, the inner root has odd order. So `kappa_- = 0` needs order at least `3`, not `2`. `Delta(0) = a^2 > 0` holds for `Delta = r^2 - 2 m(r) r + a^2` with `m` regular at `0`.

**Theorem 1.12 (proved).** A degenerate static branch does not stay degenerate. If `Delta_0` has a triple root at `r_0` with `Delta_2(r_0)` nonzero, the root moves by order `a^{2/3}` and becomes simple. A double root splits or disappears at order `a`.

**Theorem 1.13 (proved, checked). Counterexample to the central claim.** In the repaired 4x4 model with `Lambda = 0`, Kerr with `0 < a < M`, `phi = 0` and `H = I` is an exact solution. Along it `Y = I`, so `det Y = 1` and the logarithm is never near its wall; `kappa_- = -sqrt(M^2 - a^2)/(2 M r_-)` is nonzero; the ring singularity and the region `g_phiphi < 0` near it remain.

Kerr Ricci-flatness is checked at four rational points; in general it is the classical theorem.

Every vacuum Einstein spacetime solves the 4x4 model with `H = I`, so the model contains every vacuum inner-horizon instability unchanged. In the three-block theory Kerr is not an exact solution, since the 2-form block contains the Riemann tensor.

Two normalizations of the curvature operator on 2-forms appear in this analysis. In the pair-sum normalization over unordered pairs `i < j`, the Kerr eigenvalues are `2z, -z, -z` and conjugates with `z = M/(r - i a cos theta)^3`; the corresponding quadratic action gives `m_2^2 = -5/(2 beta)` and `m_0^2 = 10/(17 beta)`.

In the full double-sum normalization `V |-> R_{mn}^{rs} V_{rs}` used in Section 1.5 and in `verify_flat_space_instability.py`, the eigenvalues are `4z, -2z, -2z` and conjugates, and the same quadratic action gives Pereira's `m_2^2 = -6/(5 beta)` and `m_0^2 = 3/(5 beta)`.

The eigenvalues are complex off the equator in either normalization. That does not put Kerr outside the minimal real-analytic Lorentzian logarithm domain.

As clarified in Foundation-0/continuum#104 section 3, that domain excludes only eigenvalues on `(-infty, 0]`, which Kerr satisfies away from measure-zero surfaces such as the equatorial ring where the eigenvalue winds once. Gravity from Entropy asks for the stricter Hermitian positivity condition, which does fail when complex conjugate eigenvalues appear off the equator.

### 1.5 Linearized vacuum stability, independent check and prior art

**Theorem 1.14 (checked by two independent scripts).** Linearise about flat space with `phi = 0`.

| Model | Quadratic action | Spin-2 mode `m^2` | Scalar mode `m^2` |
|---|---|---|---|
| Repaired 4x4 | `beta[R + (beta/2) Ric^2]` | `-2/beta` | `+1/beta` |
| Three-block theory | `3 beta[R + (5 beta/6) Ric^2]` | `-6/(5 beta)` | `+3/(5 beta)` |

For either sign of `beta`, one mode has negative squared mass and grows at a rate of order `|beta|^-1/2`. The derivation uses `-Tr ln(I - beta Q) = beta Tr Q + 1/2 beta^2 Tr Q^2 + O(beta^3)`, `Tr Q = 3R`, `Tr Q^2 = R^2 + Ric^2 + Riem^2`, and the Gauss-Bonnet identity to replace `Riem^2` by `4 Ric^2 - R^2`.

For `R + b Ric^2`, the field equations give spin-2 mass `-1/b` and scalar mass `1/(2b)`. The check script varies the metric directly for all four values.

**Independent zero-shared-code check.** `verify_flat_space_instability.py` builds the Fourier Hessian directly on the ten covariant metric components using exact `Fraction` arithmetic. It verifies the gauge-invariant Barnes-Rivers `P_0, P_2` bilinear table at four momenta and 100 ordered basis pairs each, plus ranks `5 + 1` and four gauge directions.

It also checks the Euler density cancellation and masses extracted from harmonic amplitudes. The script passes R4 3/3 with byte-identical stdout.

**General 4D nonnegative-weight formula.** Let `(x, y, u)` weight the scalar, Ricci and two-form traces outside the logarithms, with `c = x + y + u`. Through quadratic order and after discarding the Euler density, the coefficients are `a = x - u` for `R^2` and `b = y + 4u` for `Ric^2`. The Barnes-Rivers poles are

    m_0^2 = c / [beta (3a + b)] = c / [beta (3x + y + u)],
    m_2^2 = -2c / [beta b] = -2c / [beta (y + 4u)].

For `(1,1,1)` this gives `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta) = -2 m_0^2`. For `(0,1,0)` it gives `m_0^2 = 1/beta` and `m_2^2 = -2/beta`. Whenever `c > 0` and the weights are nonnegative with `b > 0`, both `3a + b = 3x + y + u > 0` and `b > 0`, so `m_0^2` and `m_2^2` have opposite signs. Signed Euler weights `(1,-4,1)` remove both poles at this order.

**Prior art and attribution.** The pole structure of `R + a R^2 + b Ric^2` is classical: Barnes, Rivers, and Stelle (1977, 1978). The specific application to Bianconi's entropic action, including `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta)` and the nonnegative-weight sign obstruction, was published by Pereira (2026) and confirmed by Gohar (2026).

Bianconi's original paper leaves the stability question open. No priority claim is made here; the scripts are independent exact-rational confirmations.

Possible ways out: treat `beta` as a perturbative coupling and discard modes at scale `|beta|^-1/2`, or change the relative weights of the blocks so the `Ric^2` coefficient vanishes. The linear term `3 beta R` agrees with equation (45) of Gravity from Entropy.

References: [Bianconi, Gravity from entropy](https://arxiv.org/abs/2408.14391); [Pereira, Vacuum Gravity from Entropy](https://arxiv.org/abs/2607.18518); [Gohar, Gravity from generalized entropy](https://arxiv.org/abs/2610.19106); [Stelle 1977](https://doi.org/10.1103/PhysRevD.16.953); [Stelle 1978](https://doi.org/10.1007/BF00760427).

## Part 2. The follow-up questions

### 2.1 The explicit rotating ansatz

Take `theta = -E t + S(r, theta) + n hbar phi` on a Kerr-type metric with any `m(r)` and `K(r) = (r^2 + a^2)E - a n hbar`. Then (checked)

    Sigma |grad theta|^2 = Delta S_r^2 + S_theta^2 - K^2/Delta + (a E sin theta - n hbar / sin theta)^2

Regularity at a horizon requires `S_r = +/- K/Delta + regular`, unless `K = 0` there. Winding fixes `J = n hbar N` for conserved charge `N`, so `a = n hbar N/(M c)`; the source case `a = n hbar/(M c)` is the single-quantum instance. Winding does not quantise `a` by itself.

**Theorem 2.1 (proved).** On the Kerr branch with `H = I`, a nonzero separable mode `phi = R(r) Theta(theta) exp(i(n phi - E t/hbar))` with real `E`, nonzero integer `n`, decay at infinity, and regularity on the future outer horizon cannot be regular at the inner horizon.

*Proof sketch.* The radial flux `Delta(R* R' - R R*')` is constant and zero by decay. At the outer horizon the regular solution has flux proportional to `K(r_+)|R|^2`, so `E = n hbar Omega_+`. Then `K(r_-)` is nonzero and the indicial exponents are purely imaginary, giving oscillatory `R` near `r_-`.

Since `grad sqrt rho` is orthogonal to `grad theta`, one eigenvalue of `Y` tends to `-infinity` along a sequence and leaves the logarithm domain before `r_-`.

The synchronisation condition `E = n hbar Omega_+` is known for scalar hair. This is a test-field statement; the back-reacted problem with `rho` nonzero is open. The ansatz supplies no mechanism sending `kappa_-` to zero.

### 2.2 The inner-horizon fork and the paper outline

Neither `kappa_- = 0` nor the mass-growth attractor is forced by the 4x4 model. The Kerr counterexample rules out the first; the attractor belongs to a particular mass function in a spherically symmetric model and is not derived here.

The Newman-Janis step works for Schwarzschild because Kerr is Ricci-flat and solves the equations; for any other seed its output is only a candidate until substituted into Theorem 1.5.

Suggested paper title: *Finite resolution, equilibrium and their limits: exact identities and obstructions for an entropic Madelung action.*

Outline: finite resolution; the arrow of time; skew and symmetric parts; the repaired action and its four equations; obstructions in Lorentzian signature, rotating horizons and vacuum stability; open problems.

Leave out claims the analysis does not support: dark matter or dark energy predictions, resolution of singularities or of the information paradox, Bell correlations, cosmic censorship, and shadow or ringdown signatures.

Acceptance status against the source README criteria: the action is reconstructed for the 4x4 model except the boundary term; the static and rotating branches are solved exactly in vacuum; `kappa_-` is nonzero and singular; flat vacuum is linearly unstable; the strongest statement is the obstruction set above. The massive rotating branch with back-reaction remains open.

## Part 3. Why-peel: equilibrium and its limits

### 3.1 Entropy at finite resolution is exact

`X` is a finite set, `Phi` a permutation, `Pi` the average over blocks of a partition, `H(mu) = -sum mu ln mu`.

**Theorem 3.1 (proved, checked).**

    H(Phi mu) = H(mu),     H(Pi mu) - H(mu) = D(mu || Pi mu) >= 0,   zero iff mu = Pi mu.

*Proof.* A permutation reorders the sum. `ln Pi mu` is constant on blocks and `Pi mu` has the same block masses as `mu`, so `sum Pi mu ln Pi mu = sum mu ln Pi mu`. The same argument holds for an invertible measure-preserving map on a probability space with `Pi = E[.|G]`.

Consequences: for a coarser `Pi_2`, `D(mu || Pi_2 mu) = D(mu || Pi_1 mu) + D(Pi_1 mu || Pi_2 mu)`. For a point mass, `H = 0` at all times and resolved entropy is `ln|block|`; all of it is resolution. The entropy of the block law itself can only fall (`ln 4` to `ln 2` for four equal states in two blocks), so the first reading is required.

**Bridge to coarse dynamics (proved, checked).** Let `pi` give block masses and `Phi_macro = pi Phi s` with `s` the even lift. Then `R mu = pi Phi mu - Phi_macro pi mu = pi Phi(mu - Pi mu)` and `|R mu|_1 <= |mu - Pi mu|_1 <= sqrt(2 D(mu || Pi mu))`.

Since `Phi_macro` is stochastic and a contraction, `|pi Phi^T mu_0 - Phi_macro^T pi mu_0|_1 <= sum_{t<T} sqrt(2[H(Pi mu_t) - H(mu_0)])`. Hidden entropy bounds the error of the coarse law.

**Bridge to driven currents (proved, checked).** Take nine states `(b,k)` with `b,k` in `Z/3`; states with `k = 0,1` move to `b+1` and states with `k = 2` move to `b-1`. This is a permutation preserving the uniform measure. Its block flows are `2/9` forwards and `1/9` backwards, so fine equilibrium does not imply coarse detailed balance.

A sufficient condition for balance is a time reversal mapping every block to itself. The discrete dissipation `2/9` is a strict lower bound for Schnakenberg entropy production `(ln 2)/3`.

### 3.2 The arrow of time is not in the equilibrium principle

**Theorem 3.2 (proved, checked).** Let `mu_0 = Pi mu_0`.

1. For every permutation `Psi`, `H(Pi Psi mu_0) >= H(mu_0)`, including `Phi^t` and `Phi^-t`.
2. If a reversal `J` with `J Phi J^-1 = Phi^-1` permutes blocks of equal size and fixes `mu_0`, then `H(Pi mu_t) = H(Pi mu_-t)` for all `t`.
3. On a finite space `t -> H(Pi mu_t)` is periodic. If it is monotone, it is constant.

An example is the cat map on `(Z/15)^2` with 3x3 cells: resolved entropy is symmetric forwards and backwards, rises at once, and returns to its initial value at `t = 20`.

What does give an arrow is averaging again after every step, `mu_{t+1} = Pi Phi mu_t`, for which `H(mu_{t+1}) - H(mu_t) = D(Phi mu_t || Pi Phi mu_t) >= 0`. The direction lies in the order of evolve then forget.

**Exact memory identity (proved by induction, checked).** With `U = Phi` and `Q = 1 - Pi`,

    Pi U^{t+1} = sum_{s=0}^{t} [Pi U (Q U)^s Pi] U^{t-s} + Pi U (Q U)^t Q.

This is the finite-resolution Mori-Zwanzig decomposition. The `s = 0` term is `Phi_macro`; the rest is memory and the last term is the initial hidden part. If the defect `R = Pi U Q` is zero, all memory vanishes. A strict arrow needs either a special initial state or repeated loss of hidden information.

### 3.3 Forces and GENERIC

**Theorem 3.3 (proved, checked).** Let `x_dot = M(x) grad S` with `M` symmetric and `M >= 0`.

1. `S_dot = grad S . M grad S >= 0`, and every periodic orbit is a rest point.
2. At a critical point of `S`, the linearisation `M Hess S` has real spectrum.

So no such flow is an oscillator, for any `S` and `M`. The positive sign is what matters: with indefinite `M = diag(1,-1)` and `S = x p`, the oscillator is `M grad S`.

**GENERIC.** Let `x_dot = L grad E + M grad S` with `L` skew, `M >= 0`, `L grad S = 0` and `M grad E = 0`. Then `E_dot = 0` and `S_dot >= 0`. A maximum of `S` at fixed `E` with `grad S = b grad E`, `b` nonzero, is a rest point.

The equilibrium does not determine `L`: on the driven ring the same uniform state is stationary with current `0` or `1/3`. Each of the three directed edges carries current `1/9` (`2/9` forward minus `1/9` backward), so the total over all three edges is `3 * (1/9) = 1/3`; this matches the per-edge `1/9` reported in the companion finite-resolution study.

Relaxation, diffusion and friction come from `M`. Inertia, oscillation and magnetic forces need `L`. The quantum potential is the variation of the Fisher term `(hbar^2/8m) integral |grad rho|^2/rho`, while the motion needs the skew pairing of `rho` and `theta`.

Three extended principles do give conservative dynamics: stationary action (stationary, not always minimal, as the oscillator second variation shows); Madelung (`rho_t = delta E/delta theta`, `theta_t = -delta E/delta rho` with the Fisher term); and maximum path entropy (a symmetric reference measure with symmetric constraints gives a unique symmetric maximiser, so a steady current requires a time-odd constraint).

### 3.4 Squarefree words, sampling, double slit, winding

**Theorem 3.4 (known; proof included, checked).** The set `A` of 0-1 sequences whose support misses a residue class mod `p^2` for every prime `p` is the orbit closure of the squarefree indicator `mu^2(n)`, and its topological entropy is `(6/pi^2) ln 2`.

The lower bound counts squarefree subsets of `{1..N}`; the upper bound fixes a missed class mod `p^2` for each prime `p <= z` and lets `z` grow. The Kolmogorov-Sinai entropy for the measure sampled by `mu^2(n)` is `0`, while the unique measure of maximal entropy has entropy `(6/pi^2) ln 2`.

The source flow is called deterministic in that subject only when topological entropy is zero, so `mu^2` is not deterministic.

Aliasing shows that finite sampling can make motion look discrete; it does not show that discreteness is only apparent.

For the double slit, a linear stochastic route preserves the Markov condition and obeys the local classical bound; a nonlinear action route gives an intensity-dependent third-order interference of the form of a quartic model, with third cumulant `36 eta` at three unit amplitudes, but its Born-rule and no-signalling claims remain unproved.

**Theorem 3.5 (proved, checked). Integer winding is an extra condition.** The hydrodynamic action depends on `theta` only through `d theta`, and variations of `theta` are single-valued, so its equations hold for any winding. In the plane, `u = sin(k r)/sqrt r` with winding `1/2` is an exact solution.

Quantisation needs the statement that `d theta / 2 pi hbar` has integer periods, or that `phi` is a function. On a ring, single-valued functions on the double cover split into integer and half-integer windings.

### False-bedrock sieve

| Obstruction | Error or bug | Change of basis or ansatz | Dual or inverse view | Certificate | Result |
|---|---|---|---|---|---|
| Leftover `Tr X` | Sign slip against equation (50) | Redefinitions fail (1.2) | Twice Gaussian relative entropy (1.3) | Divergence and Einstein-Hilbert exclude each other (1.4) | False bedrock; 1.4 lies beneath |
| Local `Lambda` variation | Prescription omitted | Volume as a divergence | Prescription fixes it | None needed | False bedrock |
| `det > 0` as domain | Wrong object, `det g < 0` | Riemannian: enough on connected regions; Lorentzian: not | Fenchel dual finds the cone (1.8) | Determinant-1 path from `I` to `-I` (1.9) | Bedrock in Lorentzian signature |
| `kappa_- = 0` forced | Double root contradicts the cited paper | Conformal factor and slow rotation | Impose it, then order at least 3 | Kerr is exact (1.13) | Refuted in the 4x4 model |
| Growing vacuum mode | Two methods agree | Any sign of `beta` | `(g,H)` form has the same solutions | Opposite-sign masses (1.14), independently checked | Bedrock unless `beta` is perturbative |
| Arrow of time | None | Changing `Pi` keeps the symmetry | Reversal gives the same curve | Theorem 3.2 | Bedrock: needs an initial condition or repeated forgetting |
| Conservative forces | None | Indefinite `M` removes the obstruction | String and imaginary-time pictures | Theorem 3.3 for `M >= 0` | Bedrock for true gradient flows; `L` is an input |
| Winding quantisation | None | Any real winding is stationary | Double cover gives half-integers | Theorem 3.5 | Bedrock: a condition on `phi`, not an equation |

**Thesis after the peel.** At finite resolution, entropy growth is exactly the information hidden below the resolution. Equilibrium fixes where a system can rest and, with a positive operator, how it relaxes. It does not fix a direction of time, the reversible part of the motion, or the winding of a phase.

Those are an initial condition, a skew operator and an integrality condition.

## Part 4. Verification, typed bridges and limits

### Bare-operator table

| Objects | Hypotheses | Identity or obstruction | Where |
|---|---|---|---|
| Permutation `Phi`, block average `Pi`, law `mu` | Finite set | `H(Pi Phi mu) - H(mu) = D(Phi mu || Pi Phi mu) >= 0` | 3.1 |
| Nested averages `Pi_2 <= Pi_1` | None | `D(mu || Pi_2 mu) = D(mu || Pi_1 mu) + D(Pi_1 mu || Pi_2 mu)` | 3.1 |
| Block map `pi`, even lift `s` | `Phi_macro = pi Phi s` | `|(pi Phi - Phi_macro pi)mu|_1 <= sqrt(2 D(mu || Pi mu))` | 3.1 |
| `U`, projections `Pi + Q = 1` | None | `Pi U^{t+1} = sum Pi U (Q U)^s Pi U^{t-s} + Pi U (Q U)^t Q` | 3.2 |
| `Phi`, reversal `J` | `J` permutes equal blocks, fixes `mu_0 = Pi mu_0` | Resolved entropy is even in `t` | 3.2 |
| `M >= 0`, function `S` | Symmetric `M` | `M grad S` has no periodic orbit; `M Hess S` has real spectrum | 3.3 |
| `L` skew, `M >= 0` | `L grad S = 0 = M grad E` | `E_dot = 0`, `S_dot >= 0`; `L` not determined by rest points | 3.3 |
| Invertible `H`, any `X` | `H(I+X) = I` | `Tr(-H+I-HX) = 0`; the printed variant leaves `Tr X` | 1.1 |
| `D >= 0 = D(0)` | Differentiable at `0` | No linear term | 1.4 |
| Self-adjoint `Y` | Definite form | Component of `{det>0}` at `I` is the positive cone | 1.9 |
| Self-adjoint `Y` | Indefinite form | Determinant-1 path from `I` to `-I` | 1.9 |
| `F(g) = -Tr ln(I - beta Ric)` | `Ric = lambda g`, `beta lambda < 1` | Stationary with constant `Lambda(lambda)`; `lambda = 0` gives `Lambda = 0` | 1.6 |
| Same, about flat metric | `beta` nonzero | Extra modes with squared masses of opposite sign | 1.5 |
| `Delta_0 + s Delta_2` | `Delta_0(r_0) = 0`, `Delta_0'(r_0)` nonzero | Root and slope expansion; slope stays nonzero | 1.10 |
| Analytic `Delta`, `Delta(0) > 0`, zeros `r_- < r_+` | `r_+` simple | Order of `r_-` is odd | 1.11 |
| Closed 1-form in a stationary action | Variations are exact | Periods are free | 3.5 |

### Typed bridges

| Target | Bridge | Public file reference |
|---|---|---|
| `continuum` retrodiction study | Entropy excess bounds the coarse commutation defect; per-step telescope is in the Lean blueprint | `studies/physics_retrodiction_s1/PhysicsRetrodictionS1.lean` |
| `definition` current and flow study | Driven ring as image of a uniform permutation; zero dissipation iff balance; no gradient flow turns | `Current.lean`, `Markov.lean`, `Entropy.lean`, `Flow.lean`, `Examples.lean` |
| `continuum` double-slit package | Half-integer winding as the signed two-lift sector; nonlinear action has quartic-model form | `double_slit_continuum_observer.py` |
| `continuum` synthesis report | Entropy chain rule as Bregman-Pythagoras | `SYNTHESIS_REPORT.md` |

No bridge from the matrix-log action to the `definition` current study or to the double-slit package is claimed beyond these.

### Verification receipt

With SymPy 1.14.0: `python -I -B verify_entropic_madelung.py` gives `110/110` checks passed in each of `-I -B`, `-I -O -B`, and `-I -B -W error`, with byte-identical stdout. `python -I -B mutation_test_entropic_madelung.py verify_entropic_madelung.py` catches `21/21` planted errors.

`verify_flat_space_instability.py` passes R4 3/3 with byte-identical stdout, using exact `Fraction` arithmetic on the ten covariant metric components.

The check scripts use exact symbolic and rational arithmetic, no floating point, and no bare asserts. They cover the algebraic identities, field equations in two symmetry classes, horizon expansions, Kerr curvature at rational points, the finite-resolution identities, and the Barnes-Rivers flat-space poles for general weights.

The proof steps that are not machine-checked are the variation identity, the induction, the WKB and flux steps, and the general analytic continuation of the projector formulas beyond the four tested momenta.

`LEAN4_BLUEPRINT.md` holds pure-`Init` statements, proofs and proof sketches. It is staged as specification only: zero Lean files are compiled in this draft commit, so no theorem there is reported as formally proved.

### Limits

- The metric equation is derived in general and checked by machine in cosmological and static spherical geometries.

- The vortex theorem is a test-field statement; no solution with `rho` nonzero and back-reaction is found or excluded.

- The three-block results are the flat-space linear stability and Kerr background facts; no rotating solution of that theory is studied.

- Gravity from Entropy, Pereira, Gohar, Stelle, Sarnak, and Peckner were read in the parts cited, not in full.
