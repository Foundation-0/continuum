# Industrial operators

Put two equal weights on opposite sides of a wheel. They can balance on a stand and still make the wheel wobble if one sits near the front and the other near the back. The stand tells you the weights cancel. The wobble tells you there is a second thing to measure: where along the axle each weight sits. Rounding errors in a computer can cancel in one measurement and still build up in another.

The same question comes up in structures, in parts made layer by layer and in material removed by a cutter. Which quantity does a change preserve, and where does its effect go? Eight domains motivate proposed neural-network experiments. Lean checks algebraic statements and Python checks specific examples with exact numbers in seven of those domains. D2 (spherical designs and stochastic rounding) is proposal-only; neither verifier checks it.

## What counts as a transfer

Each cross-domain test asks which equation survives a change of setting and where its assumptions fail. The equations and finite checks below give the evidence for the mathematical claims. The Stage 1 protocols are proposed experiments. The certificate groups related calculations by proof topic, so its key mapping appears at the end.

### Shared Stage 1 protocol

Use a dense decoder and a decoder that routes tokens among expert subnetworks where the protocol calls for routing. Freeze the checkpoint, tokenizer, context length, device and kernel settings. Use 128 calibration sequences and 256 disjoint held-out sequences of 1,024 tokens each. Record the split and run three paired seeds. Keep the highest-precision run as a reference.

For compression, match effective bits per weight, including scales, masks and indices. Also match nonzero count or operation count when the protocol specifies it. Report held-out token log loss and perplexity, divergence from reference token probabilities (KL divergence), and reference-to-test expert selection changes. Report paired effects by seed with a 95% interval resampled by sequence.

Measure latency after 20 warm-up runs with 100 timed runs in the same batch and sequence settings. Record median and 95th-percentile latency, device memory and any extra index or transform work. Choose thresholds on calibration data and evaluate them once on the held-out set. Report one-sided failures and missing instrumentation with the metric they affect.

## D1. Structural stability and blocked elimination

Fix a perimeter error `y` and let the core error `x` vary in the quadratic form `a x² + 2bxy + cy²`. When `a > 0` and `ac > b²`, the minimum occurs at `x = −by/a`. The remaining coefficient `c − b²/a` is positive and at most `c`. The gap `b²/a` vanishes exactly when `b = 0`. The example `(a,b,c) = (4,2,5)` gives `4 < 5`.

For a positive definite block matrix, a fixed perimeter vector `y` gives the core solve `A t = −B y`. Completing the square leaves `yᵀ(C − BᵀA⁻¹B)y` and a nonnegative core error term `(x−t)ᵀA(x−t)`. The Lean block theorem accepts the solve and positivity as hypotheses and gives a unique minimizer. The coupling drop vanishes exactly when the coupling functional vanishes.

For orthogonal projections `P` and `I−P`, subtracting `(I−P)ΔWP` from a perturbation `ΔW` removes that off-block component and preserves the other three blocks. A separate two-mode pencil has determinant `gh(r−p)(s−p)` for `g,h>0` and `r<s`. It is positive before `r`, zero there and negative between `r` and `s`.

**Where the analogy stops.** A falling structure exchanges gravitational potential for motion and may fracture irreversibly. The frozen calibration quadratic `H = XᵀX` has no inertia term `Mẍ`, and order effects there come from committing discrete roundings.

Propagated error, expert changes or recurrence can create state-dependent effects. The modal sign test gives no threshold for those systems without a model of their own.

Mechanical buckling and metallurgical grain laws also supply no model for the activity of a biological wiring diagram. A wiring diagram needs its own state, update rule and evidence before either operator can be used.

**Stage 1.** At 3 and 4 bits, compare natural column order, activation order and highest-curvature-first block order for Hessian-aware sequential rounding. Cross the order ablation with projection onto protected router and attention directions, with directions fitted from calibration activations. Keep damping, the solve budget and the quantizer fixed.

Advance the block method if held-out KL falls at least 5% and the expert selection change rate falls at least 25% where routing applies. Recheck both after timing the projection. Use the magnitude of the off-block perturbation as a diagnostic. Compare layer-local and propagated evaluation to identify where any change enters.

## D2. Sports balls, symmetry and dither

A spherical `t`-design has the same average as the sphere for all polynomials of degree at most `t`. This makes the mean of each nonconstant spherical harmonic of those degrees zero. The 12 icosahedron vertices give the 5-design example on `S²`. Cubic face directions reach degree 3. The degree-4 harmonic `x⁴+y⁴+z⁴−3(x²+y²+z²)²/5` equals `2/5` on each face direction.

On `S³`, the 24-cell shell and 600-cell shell supply degree-5 and degree-11 design examples. Antipodal pairing gives 12 and 60 directions for the corresponding even-moment tests. Panel seams and dimples motivate the symmetry question. The spherical calculations apply to the stated point sets with equal weights.

For adjacent rounding levels `a ≤ x ≤ b`, choose `b` with probability `(x−a)/(b−a)` and `a` otherwise. The mean is `x` and the error variance is `(x−a)(b−x)`. This gives an exact way to test whether a contracting loop escapes the fixed points introduced by deterministic rounding.

**Where the analogy stops.** Boundary-layer transition and wake separation involve fluid dynamics. The rounding result comes from two discrete outcomes and their probabilities. A design can match directional moments and still be a poor weight codebook. Radial spread, unused binary slots and the cost of decoding irrational coordinates each need independent checks.

For example, a standard four-dimensional Gaussian has a spread of radii while the 600-cell shell has one radius. The 120 codewords leave eight of 128 seven-bit slots unused. Eight-dimensional lattice or four-dimensional block baselines can offer different radial coverage and simpler decoding.

**Stage 1.** On a fixed rank-four adapter slice, compare the 12- and 60-direction even-moment frames with Gaussian, random orthogonal and matched-evaluation controls. Measure quartic and sixth-degree integration errors on known polynomials before measuring estimator variance and held-out adaptation loss. Label a subsampled frame as a separate arm and withdraw its complete-design claim.

For stochastic rounding, run the same contracting fixed-point update across initial states inside and outside the deterministic dead zone. Compare time to exit the drift plateau, steady-state mean squared error and held-out bits per byte. Drop dither if the plateau persists or costs over 0.005 bits per byte. Keep spherical integration and codebook performance as separate outcomes.

## D3. Wheel balance and aperiodic pitch

Static balance imposes `Σ mᵢrᵢ = 0`. Couple balance also imposes `Σ mᵢrᵢzᵢ = 0`, where `zᵢ` is axial position. Two opposed radial offsets at opposite axial positions give zero static sum and couple `2mrz`. At distinct planes `z,w`, corrections that match a prescribed force `F` and moment `M` satisfy `v = (M−zF)/(w−z)` and `u = F−v`.

A linear depth model that accumulates the running bias has terminal response `nΣeᵢ−Σieᵢ` for indices starting at zero. Cancelling both moments cancels that response. The verifier checks examples where cancelling only the unweighted sum leaves a nonzero response.

Uniform marks put spectral power on a comb of frequencies. The finite pitch check puts four marks on a grid of 20 points. It compares uniform spacing with windows from the Fibonacci substitution `0→01, 1→0`. The Fibonacci marks lower the peak-to-average power in bins 1 through 9. The full nonzero band ties because both grids retain a peak. The check gives no all-band suppression law.

**Where the analogy stops.** A rigid wheel's couple depends on physical mass positions and angular speed. The depth moment is tied to the stated linear accumulator. Attention and nonlinear updates change how errors travel. A local Jacobian can estimate that response and must be checked against actual perturbations.

**Stage 1.** Compare zero-, one- and two-moment calibration at equal bit budget and correction rank. Use an exact linear chain first, then early-to-late residual windows in a decoder. Log bias, terminal drift and held-out KL. Advance two-moment calibration only with at least a 5% gain on the prespecified KL metric and a measured decline in drift.

For pitch, compare fixed 128-channel groups with equal-budget Fibonacci boundaries on 64- and 128-wide attention heads. Include fixed groups with a Walsh–Hadamard transform as a baseline. Log the error spectrum by head, KL and throughput. Drop aperiodic boundaries if they fail to beat that baseline on KL or cost more than 5% throughput.

## D4. Bearings, boundary grids and repeating offsets

A model edge profile for contact pressure behaves like `(1−u²)⁻¹ᐟ²` as `|u|` approaches one. Logarithmic crowning uses a profile proportional to `−log(1−u²)`. The verifier borrows this shape for quantizer levels, using rational bounds for inverse levels and checking both tail gains and central losses against uniform levels.

The Stribeck-type cost `μ(v)=A exp(−v/vₛ)+Bv` has positive second derivative for positive coefficients. The stationary point `vₛ log(A/(Bvₛ))` minimizes the cost if it lies inside the interval. Otherwise the minimum is at an endpoint. At half-life steps the exact forward difference is `B−A/2ʲ⁺¹` after scaling the step. The verifier checks both kinds of optima.

Preload can bias a mechanism outside a backlash dead zone. For repeating offsets across `n` banks, stride `s` visits `n/gcd(n,s)` distinct banks, with each occupied bank hit `gcd(n,s)` times in `n` steps. Coprime counts give both a full return cycle and `lcm(n,s)=ns`.

**Where the analogy stops.** Elastic half-space edge conditions create the pressure singularity. Heavy-tailed neural channels may follow a different law or behave differently after clipping. The exponential-plus-linear curve has different scaling from two power laws, so its endpoints need their own check. Preload, stride and register layout can change bias, contention and overhead independently.

**Stage 1.** At 3 and 4 bits, compare uniform round-to-nearest, normal-quantile levels and bounded logarithmic grids. Select the 22 heaviest-tail channels on calibration data, then score held-out tail and central errors separately. Drop the logarithmic grid if it fails to beat the best matched baseline on tail MSE or costs more than one extra lookup operation per group.

In a fixed-point loop, compare no offset, a fixed offset and stochastic rounding at matched state width. Report plateaus and bias after subtracting the offset. In a kernel microbenchmark compare stride 1, 16, 31, 32 and 33 for the same 32-bank layout. Keep useful traffic and occupancy matched and check predicted conflicts against measured conflicts and throughput.

## D5. Gyroscopes and protected state

For `I₁<I₂<I₃`, set `L²=ΣLᵢ²` and `T=ΣLᵢ²/(2Iᵢ)`. Then `T−L²/(2I₃)` is the sum of two nonnegative terms, `Lᵢ²(1/Iᵢ−1/I₃)/2` for `i=1,2`. Its zeros lie on the maximum-inertia axis. The analogous upper gap vanishes on the minimum-inertia axis.

With `g=I⁻¹L`, the flow `L̇=L×g` keeps `L²` and `T` fixed. Adding `γL×(L×g)` for `γ>0` leaves `L²` fixed and contributes `−γ|L×g|²` to `Ṫ`. Other principal axes are also stationary. Magnetic spin precession with Landau–Lifshitz damping has the same single- and double-cross-product structure when written with its energy gradient.

The exact discrete test contracts a stereographic coordinate inside one hemisphere using rational Cayley rotations, which preserve squared norm.

A ring precession model gives phase `−2θ/(n²+1)`, or `−2θ/5` for `n=2`. A ratio-based readout cancels a shared nonzero gain. Euler coordinates lose rank where `cos θ=0`. Unit quaternions describe rotations without that local coordinate failure, with opposite quaternions representing the same rotation.

**Where the analogy stops.** Motion on a fixed-norm sphere does not make useful information safe. Relaxing to one axis can erase two coordinates carrying information. Protect a subspace or test a separate slow channel. Common gain cancellation assumes the same gain in both terms and a nonzero denominator.

**Stage 1.** Compare a norm-preserving rotation update with and without alignment damping and with and without a protected channel. Test both floating and fixed-point arithmetic over 1,024 recurrent steps. Log norm error and the energy gap, inject shared gains and then independent gains, and score retrieval in the protected channels at the same state width.

Require machine-precision norm preservation in floating arithmetic and exact squared norm at each step for the fixed-point claim. Require zero phase change under shared gain where the readout is defined, and a rollout score improvement over the undamped control. A rounding implementation that misses exact conservation fails that version of the test.

## D6. Clocks, acoustic diffusers, mirror mounts and grain size

### Clocks and cyclic averages

A complete orbit of a character on `N` equally spaced rotations averages to one when its harmonic is a multiple of `N` and to zero otherwise. In the conjugate-impulse model the pair `(a+ib)(a−ib)=a²+b²` stays real and positive for nonzero input. Lean also proves orbit cancellation for an additive rotation whose only fixed vector is zero.

**Where the analogy stops.** Averaging needs the complete orbit of the mode being measured. Unequal or state-dependent samples can leave bias. Conjugate phase cancellation assumes the same scalar representation and does not extend to arbitrary ordered updates. The certificate includes two shear matrices whose order changes the product.

**Stage 1.** Compare a fixed activation frame, a complete four-frame rotation orbit and a random four-frame order for quantized activations or cached keys and values. Match visits, precision and averaging cost. Measure first-mode bias, held-out KL and latency. Drop the transfer if the full orbit fails to lower directional bias or the extra pass erases the gain at matched latency.

### Prime quadratic-residue diffusers

Let `ω` be a primitive `p`-th root for odd prime `p` and use the sequence `ψₙ=ωⁿ²`. For nonzero shift `d`, the differences `(m+d)²−m²=2dm+d²` permute the residues modulo `p`. Summing `ω` over this permutation yields zero. The zero-shift autocorrelation is `p`. Its discrete Fourier transform gives power `p` in every bin.

Lean proves the residue permutation and the additive conditional form of the power argument. Python checks `p=3,5,7,11,13` in the cyclotomic ring using `1+ω+…+ωᵖ⁻¹=0`, including both direct spectral power and the autocorrelation route.

**Where the analogy stops.** Flat complex spectral power gives no cheap real transform by itself. Complex multiplication, packing, memory traffic and data conversion can erase the benefit compared with a real add-and-subtract transform.

**Stage 1.** At widths `p·2ᵏ` for `p=3,5,7,11`, compare a prime-factor transform with zero-padded Walsh–Hadamard and identity baselines. Use the same quantizer, effective precision and timing budget. Advance only if signal-to-quantization-noise ratio and held-out KL improve at matched latency, including padding and packing work.

### Whippletrees and balanced reductions

A balanced binary midpoint tree at depth `k` gives each of its `2ᵏ` leaves weight `2⁻ᵏ`. An affine signal `a+bx` averages to `a+b x̄`, so the centred affine residual vanishes. The package proves that binary model and checks the loss of normalized total weight if one leaf drops out. Physical mirror mounts can use unequal branch ratios for other leaf counts.

**Where the analogy stops.** Equal weights are a consequence of the intact support model. A statically determinate mount has no spare load path. Losing a leaf without repair breaks the averaging law, and a generic numerical reduction also depends on rounding and operation order.

**Stage 1.** Compare a serial sum and a balanced tree at equal accumulator width against a high-precision reference. Inject affine drift and single missing inputs in distinct trials. Record residual drift, missing-input sensitivity and throughput. Accept an intact-tree averaging gain only when it survives the matched-width comparison. Any failure recovery needs a separate experiment.

### Hall–Petch and a two-sided cost

The grain model motivates a compliance `c₁d¹ᐟ²+c₂d⁻²`. After rescaling and putting `u=d¹ᐟ²`, subtract the minimum from `4u+u⁻⁴`. The gap equals `(u−1)²(4u³+3u²+2u+1)/u⁴`. It is nonnegative for `u>0` and vanishes only at `u=1`. The exact grid also checks feasible integer group sizes.

**Where the analogy stops.** Dislocation pile-up and grain-boundary motion describe a material. The transfer is the shape of a possible cost with a small-group metadata penalty and a large-group distortion penalty. Exponents and coefficients need measurements for the network and device.

**Stage 1.** At matched effective precision, sweep group sizes 16, 32, 64, 128 and 256. Fit positive inverse and direct power terms on calibration, then predict the lowest-cost feasible group size before scoring held-out data. Compare with a fixed 128-group baseline and an exhaustive held-out curve for diagnosis. Drop the model if its choice costs over 5% more than the measured optimum.

## D7. Additive manufacturing

### Periodic implicit surfaces

For `g=sin x cos y+sin y cos z+sin z cos x`, shifting all three angles by `π` preserves `g` and simultaneous sign reversal sends it to `−g`. Each summand gives `−2` under the Laplacian. The simpler field `cos x+cos y+cos z` has eigenvalue `−1` and magnitude at most 3.

With `s=sin²x+sin²y+sin²z`, Cauchy–Schwarz gives `g²≤s(3−s)`. The identity `9−4s(3−s)=(2s−3)²≥0` gives `|g|≤3/2`, with equality at three angles of `π/4`. Lean proves the cleared square and Python checks 343 rational sine-cosine triples. A depth-dependent threshold `t(z)` changes the local volume selected by `g−t(z)>0`.

**Where the analogy stops.** A trigonometric gyroid level set is an implicit model for the geometry. Its bound gives neither minimal curvature for every level nor percolation for every threshold. Weight indices have no intrinsic three-dimensional metric. A basis or index permutation can break a connectivity claim, and a connected mask can still admit rank-deficient weights.

**Stage 1.** Fix a head-grid or discrete cosine basis before fitting a scalar threshold schedule. Compare random, two-of-four and periodic masks at the same nonzero count. Measure zero rows and columns, skip-graph reachability, numerical rank and encoded mask bytes. Require perplexity within 0.5% of the best baseline, at least 10-fold lower mask metadata and zero dead rows or columns.

### Smooth Boolean operations

The Rvachev intersection is `(x+y−√(x²+y²−2αxy))/(1+α)` for `−1<α≤1`. At `α=1` it is `min(x,y)`, whose gradient has unit norm off the line where the inputs tie. At `α=0`, write `r=√(x²+y²)` and use the plus sign for the union. Their product is `2xy`. Accounting for the sign of `x+y`, the intersection is positive exactly when both inputs are positive.

On the positive interior its squared gradient is `3−2(x+y)/r`. Along `x=y>0` this is `v=3−2√2=(√2−1)²`, and `(v−3)²=8`. Lean proves the polynomial identities with a free variable `r` representing `√2` in the diagonal calculation. The exact Python check encodes coefficients of `1` and `√2` and bounds `v` between 0.171572 and 0.171574.

**Where the analogy stops.** A smooth sign-exact intersection can preserve sign while changing distances. Here the Eikonal condition `|∇f|=1` fails even inside the positive quadrant. The smooth formula for `α<1` also needs care at the origin, where the square-root term can lack a derivative.

**Stage 1.** Hold routing compute and expert count fixed. Compare straight-through minimum, a sampled soft router and Rvachev gates with `α=0,1/2,9/10`. Oversample near equal positive inputs in a synthetic test, then measure gradient norm, dead experts, expert shares and held-out KL in the routed decoder. Drop the gate if gradient loss creates dead experts or fails to improve KL over the best baseline.

### Density penalties and the Helmholtz filter

The SIMP material interpolation uses `E(ρ)=ρᵖE₀` to penalize intermediate densities. The cited elasticity threshold evaluates to 3 at Poisson ratio `ν=1/3`. For a unit-spaced grid in `d` dimensions, the centred Laplacian has eigenvalue `−4d` on the checkerboard and zero on constants.

The filter `(I−ℓ²Δ)⁻¹` therefore keeps constants and scales that alternating mode by `1/(1+4dℓ²)`. At `ℓ=1` the factor is `1/5` in one dimension and `1/9` in two. Lean verifies the rational evaluations. Python applies the actual stencil on periodic grids of side four.

**Where the analogy stops.** The material exponent comes from elasticity assumptions. A neural loss supplies its own cost surface, and raising a density to a power neither forces discrete choices nor guarantees a good discrete allocation. The quoted attenuation applies to that grid and mode. A chain with different boundaries or a skip graph needs its own operator.

**Stage 1.** Compare greedy allocation, an unfiltered density schedule, and the same schedule with filtering. Sweep `p=1,2,3,4` and `ℓ=0,1,2` using calibration only. Round to the same discrete bit menu and total effective budget. Require at least 5% lower held-out KL than the best greedy or unfiltered baseline and no remaining alternating spikes above three times the median layer error.

### Overhang and access to earlier layers

For a radial boundary `f(r(z),z)=0` with `fᵣ≠0`, implicit differentiation gives `r′=−f_z/fᵣ`. A bound `|r′|≤c` limits lateral change across layer spacing `Δz` to `cΔz`. With outward radial growth, the one-sided version bounds the direction that creates an overhang. The slope threshold here is a geometric input.

On a general footprint, motion normal to the contour gives the slope magnitude `|∂_z f|/|∇_{xy} f|` where the in-plane gradient is nonzero. A bound `c=tan θ` describes a cone with opening angle measured from the vertical.

**Where the analogy stops.** In a build, support depends on gravity and process heat flow. In a network, a skip connection can carry a usable direction past its immediate neighbour. A nearest-layer constraint discards that path. Reachability on the actual skip graph is the transferable question.

**Stage 1.** Compare greedy allocation, an adjacent-only slope constraint and a skip-graph constraint on the first five layers and a longer window. Use calibration Jacobians to measure dependence on retained directions for each live edge.

Sweep slope bounds at equal bit budget. Drop the graph rule if it fails to beat unconstrained held-out KL or if removed directions still carry large measured influence.

### Rotation schedules and scan order

For `N` layers and spin `2m`, the phase average is `S_N=(1/N)Σ exp(2imkθ)` for `0≤k<N`. At `90°`, spin 2 cancels for even `N` and spin 4 adds coherently. For spin 4 and `N=18` the nonresonant magnitude is `|sin(36θ)|/(18|sin(2θ)|)`.

The verifier bounds the ratio with alternating Taylor sums, Machin's formula for `π` and a rational bracket for `√5`. For `θ=67°` it lies between `73/1000` and `74/1000`. For `θ=180°/φ²` it lies between `57/1000` and `59/1000`. Higher spins or other depths require separate checks. For example, spin 360 at 67° resonates because `360·67°` is a multiple of `360°`.

**Where the analogy stops.** Folding a rotation through linear weights and preserving an entire nonlinear block are different algebraic conditions. Normalization, gates and attention may prevent rotation folding. Without a valid fold, account for online rotation cost. A locality-preserving scan can also scatter adjacent lanes across memory if it ignores tile layout.

**Stage 1.** At matched precision, compare a repeated Walsh–Hadamard frame, an independently seeded rotation and per-layer Givens rotations at 67° and the golden angle. Verify unchanged full-precision outputs for each claimed fold before quantizing. Measure spin-4 phase coherence, activation kurtosis, KL and latency. Require at least a 3% reduction on the chosen KL or kurtosis metric within the common timing budget.

For scan order, compare row-major, Morton and Hilbert order on identical 16×16 tiles, with lane order within each tile fixed. Measure cache traffic and throughput at matched occupancy. Compare with a within-tile reorder to see whether any locality gain survives the loss of contiguous access.

## D8. Reductive manufacturing and its additive dual

Layer deposition builds material up, and machining carves it down. In mathematical morphology, closing fills gaps and opening removes protrusions. Complementation and footprint reflection give an exact duality. The geometry and process comparisons pair the additive overhang limit with the cutting curvature limit, and interlayer hatch rotation with chatter stability and symmetric removal across cutting passes.

### Opening, closing and stock for finishing

Opening erodes by the cutter footprint and then dilates. Closing dilates and then erodes. Lean represents the footprint by the relation between a cutter center and each point it covers. Reversing that relation reflects the footprint, giving `(Sᶜ ∘ B)ᶜ = S • (−B)`. Opening is anti-extensive, closing is extensive, and both are idempotent.

For `S = {0,1,2,3,6}` and `B = {−1,0,1}`, the opening leaves `{0,1,2,3}`. In the machining analogy a radius `r` cannot reach features above curvature `1/r`. Leave positive stock during roughing and use a smaller cutter on the residual region.

**Stage 1.** Quantize most weights at 2 or 3 bits, then retain 4-bit or half-precision weights in outlier regions selected by loss sensitivity. Identify candidate spikes for Qwen2.5-1.5B using calibration data before testing. Require at least 10% less held-out KL divergence than single-pass uniform quantization at equal effective bits per weight.

**Structural limits kill.** Minkowski opening acts on metric sets in Euclidean space. A weight tensor represents an algebraic linear map. Its candidate finishing regions come from loss sensitivity such as `Hᵢᵢ(Δwᵢ)²`. A cutter radius measures a physical boundary.

### Regenerative chatter

In the linear delay model, `m x″ + c x′ + k x = Kₜ b[x(t−τ)−x(t)]`. Set `m = k = 1` and damping ratio `ζ = c/(2√(mk)) = 1/4` (so `c = 1/2`). For frequency ratio `u`, let `t = u²` and `D(t) = (1−t)² + t/4`. The real transfer is `(1−t)/D(t)`. The cleared numerator of its gap above `−4/5` is `5(1−t) + 4D(t) = (2t−3)²`. Equality occurs at `t = 3/2`, corresponding to `u = √(3/2)`. Evaluating the transfer at `u = 3/2` gives `−10/17`.

For `Kₛ > 0` on the negative-real branch, the critical-depth formula `−1/(2Kₛ Re G)` gives the exact lower envelope `5/(8Kₛ)`. The delayed regeneration factor `1−exp(−iωτ)` vanishes at `ωτ ≡ 0 mod 2π`. The checked bounds concern the real transfer and depth formula.

**Stage 1.** Vary delay and step schedule in iterative pruning, multi-pass quantization-aware training or feedback between compression passes. Compare residual oscillation with static learning-rate decay. Drop the analogy if varying the delay fails to shift the oscillation phase or frequency relative to the baseline.

**Structural limits kill.** Machining chatter uses a continuous-time linear delay equation and a fixed spindle frequency. SGD and quantization-aware training use discrete, nonlinear, stochastic updates whose transfer behavior changes with training.

### Constant scallop height and curvature

For cutter radius `R > 0`, step-over `s` and height `0 ≤ h ≤ R`, the chord relation `(R−h)² = R²−(s/2)²` encodes the nonnegative square-root branch. It is equivalent to `8Rh = s² + 4h²`, which gives `h = s²/(8R) + h²/(2R)`. At `(R,s,h) = (5,6,1)`, the correction to the leading term is `1/10`.

The effective inverse radius is `1/R+κ` for convex curvature and `1/R−κ` for concave curvature of magnitude `κ ≥ 0`. Convex curvature tightens the small-height step-over `s ≈ √(8hRₑff)`. The concave inverse radius reaches zero at `κ = 1/R`, the gouge wall for this local model.

**Stage 1.** Set step size proportional to `Hᵢᵢ^(−1/2)` at positive curvature and test a separate rule for nonpositive curvature. Compare sign-aware and unsigned `|Hᵢᵢ|` bit allocation on Nanbeige or Qwen at the same effective rate. Drop the sign split if it fails to improve the held-out result.

**Structural limits kill.** A scallop is a two-dimensional chord error on a smooth surface. A negative eigenvalue of the high-dimensional loss Hessian gives a saddle escape direction. It supplies no bound on safe quantization step size.

### Bilateral skinning and Stoney bending moment

For locked-in stress `σ(z) = 3z²−1`, the primitives for stress and first moment about the original midplane are `z³−z` and `3z⁴/4−z²/2`. The full plate on `[−1,1]` has zero force and moment. Bilateral removal of the outer halves leaves `[−1/2,1/2]` with force `−3/4` and zero moment. A force change is possible because the force density is even. The moment density is odd.

Removing only the upper skin leaves `[−1,1/2]` with force `−3/8` and bending moment `−21/64`. The cleared statements are `8F = −3` and `64M = −21`. These resultants describe the retained stress before relaxation.

**Stage 1.** Prune paired positive and negative weight tails or paired early and late layers to cancel a first moment. Compare residual-stream drift against magnitude-only asymmetric pruning at the same sparsity. Use a fourfold drift reduction as the retention threshold.

**Structural limits kill.** Plate bowing follows elastic flexure, with `M = EI/R_bow`. The transferable calculation is a linear residual-stream moment. LayerNorm and attention can break its cancellation, and the network has no continuum bending stiffness.

### Taylor tool life and the two-sided cost

Taylor's `V Tⁿ = C` gives a cost model `A/V + B V^(1/n−1)` that trades machining time against wear. At `n = 1/3`, `A = 2` and `B = 1`, the normalized cost is `J(V) = 2/V + V²` for `V > 0`. The cleared gap is `2 + V³ − 3V = (V−1)²(V+2) ≥ 0` and vanishes exactly at `V = 1`. For positive `A,B` with the same exponent, the minimizing speed rescales to `(A/(2B))^(1/3)`.

**Stage 1.** Sweep effective compression rate against throughput and accuracy. Test the predicted interior minimum against the measured tradeoff. Drop the model if the accuracy cost is nonconvex or has multiple modes.

**Structural limits kill.** The empirical Taylor exponent fits physical tool wear, including thermally driven carbide wear. Accuracy can fall abruptly at compression thresholds where a smooth power law has no predictive value.

## Evidence and declaration map

| Exploration section | Certificate key and boundary |
| --- | --- |
| D1 | `D1` checks scalar and block quadratics, sequential rounding and orthogonal projection. |
| D2 | Spherical designs and stochastic rounding motivate proposed comparisons; no Lean or Python check for this exploration domain. |
| D3 | `D2` checks two moments and finite pitch spectra. |
| D4 | `D3` checks bank periods, bounded companding grids and the sampled friction curve. |
| D5 | `D4` checks discrete Cayley descent and continuous tangent identities at sample points. |
| D6 | `D3` checks the two-sided window. `D5` checks diffuser spectra. `D6` checks cyclic averaging and balanced trees. |
| D7 | `D7` checks four additive manufacturing calculations. The overhang and architecture experiments remain proposals. |
| D8 | `D8` checks reflected complement duality, the chatter floor, scallop height and curvature, skinning resultants and Taylor's minimum. |

The declaration inventory below records every named declaration written in the Lean source, with its exact signature. It uses names relative to `Industrial` except for `Nat.Prime`. Variables supplied by a namespace or section follow the definitions in [the Lean source](IndustrialOperators.lean).

The inventory contains 90 declarations, including 70 theorems and 20 definitions.

### Scalar arithmetic and the prime predicate

```lean
def Nat.Prime (p : Nat) : Prop
theorem mulSwap (a b c : Rat) : a * (b * c) = b * (a * c)
theorem subZero : a - b = 0 ↔ a = b
theorem posChain (h : a < b) (k : b < c) : a < c
theorem addPos (h : 0 < a) (k : 0 < b) : 0 < a + b
theorem square (x : Rat) : 0 ≤ x*x ∧ (x*x = 0 ↔ x = 0)
theorem scaledSquare (h : 0 < a) (x : Rat) :
    0 ≤ a*(x*x) ∧ (a*(x*x) = 0 ↔ x = 0)
theorem sumZero (h : 0 ≤ a) (k : 0 ≤ b) : a+b = 0 ↔ a = 0 ∧ b = 0
theorem cancelMul (h : c ≠ 0) (e : a * c = b * c) : a = b
theorem subSwap (a b : Rat) : a - (a - b) = b
```

### Structural stability

```lean
def schur (a b c : Rat)
theorem contraction (ha : 0 < a) (hd : b*b < a*c) :
    0 < schur a b c ∧ schur a b c ≤ c ∧ c - schur a b c = b*b/a ∧
    (0 < c - schur a b c ↔ b ≠ 0) ∧ (b = 0 ↔ schur a b c = c)
theorem hinge : b = 0 ↔ ∀ u v : Rat, u*b*v = 0
def energy (a b c x y : Rat)
theorem twice (x : Rat) : 2*x = x+x
theorem completion (ha : 0 < a) (b c x y : Rat) :
    energy a b c x y = schur a b c*(y*y) + a*((x - (-(b/a)*y))*(x - (-(b/a)*y)))
theorem minimum (ha : 0 < a) (hd : b*b < a*c) (x y : Rat) :
    energy a b c (-(b/a)*y) y = schur a b c*(y*y) ∧
    schur a b c*(y*y) ≤ c*(y*y) ∧ schur a b c*(y*y) ≤ energy a b c x y ∧
    (energy a b c x y = schur a b c*(y*y) ↔ x = -(b/a)*y)
def detP (g h r s p : Rat)
theorem firstRoot {g h r s : Rat} (hg : 0 < g) (hh : 0 < h) (hrs : r < s) :
    (∀ p, p < r → 0 < detP g h r s p) ∧ detP g h r s r = 0 ∧
    (∀ p, r < p → p < s → detP g h r s p < 0)
theorem blockMinimum {V : Type} [Sub V] [Zero V] (base : ∀ u : V, u-0 = u) (A : V → V → Rat) (t : V) (f : V → Rat)
    (q : Rat) (sym : ∀ u v, A u v = A v u)
    (lin : ∀ u v w, A (u-v) w = A u w - A v w)
    (pd : ∀ u v, 0 ≤ A (u-v) (u-v) ∧ (A (u-v) (u-v) = 0 ↔ u = v))
    (solve : ∀ u, A u t = -f u)
    (spd : ∀ u, 0 < A u u + 2*f u + q) (x : V) :
    0 < q - A t t ∧ q - A t t ≤ q ∧
    q - A t t ≤ A x x + 2*f x + q ∧
    (A x x + 2*f x + q = q - A t t ↔ x = t)
theorem blockHinge {V : Type} [Zero V] (A : V → V → Rat) (t : V) (f : V → Rat)
    (base : ∀ u, A u 0 = 0) (pd : ∀ u, A u u = 0 → u = 0)
    (solve : ∀ u, A u t = -f u) : A t t = 0 ↔ ∀ u, f u = 0
```

### Two-plane balance

```lean
theorem couple (hm : 0 < a) (hr : 0 < b) (hz : 0 < c) :
    a*b+a*(-b) = 0 ∧ a*b*c+a*(-b)*(-c) = 2*a*b*c ∧ 0 < 2*a*b*c
def plane2 (z w F M : Rat)
theorem twoPlanes (z w F M : Rat) (hz : z ≠ w) :
    w-z ≠ 0 ∧ ∀ u v : Rat, (u+v = F ∧ z*u+w*v = M) ↔
      (u = F-plane2 z w F M ∧ v = plane2 z w F M)
```

### Two-sided cost and repeating offsets

```lean
theorem subBalance {d : Rat} (e : a+d = c+b) : a-b = c-d
theorem subMul (a b c : Rat) : (a-b)*c = a*c-b*c
def poly (u : Rat)
theorem hallIdentity (u : Rat) : 4*u^5 + 1 - 5*u^4 = (u-1)^2 * poly u
theorem hallWindow (h : 0 < x) :
    0 ≤ 4*x^5 + 1 - 5*x^4 ∧ (4*x^5 + 1 - 5*x^4 = 0 ↔ x = 1)
theorem beat {m n : Nat} (h : Nat.gcd m n = 1) : Nat.lcm m n = m*n
theorem collision : Nat.lcm 6 8 = 24 ∧ 24 < 6*8 ∧ 6*4 % 8 = 0
```

### Rotating energy and phase

```lean
def spin (i j k x y z : Rat)
def normSq (x y z : Rat)
theorem subSum (a b c d : Rat) : (a+b)-(c+d) = (a-c)+(b-d)
theorem divSum (a b c : Rat) : (a+b)/c = a/c+b/c
theorem termGap {i k : Rat} (hi : 0 < i) (hk : 0 < k) (j x : Rat) :
    2*i*j*k*(x*x/(2*i)-x*x/(2*k)) = j*(k-i)*(x*x)
theorem weights {d e f : Rat} (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (idn : d*(b-a) = e*(x*x) + f*(y*y)) :
    a ≤ b ∧ (a = b ↔ x = 0 ∧ y = 0)
theorem major {i j k : Rat} (hi : 0 < i) (ij : i < j) (jk : j < k) (x y z : Rat) :
    2*i*j*k*(spin i j k x y z - normSq x y z/(2*k)) =
      j*(k-i)*(x*x) + i*(k-j)*(y*y) ∧
    normSq x y z/(2*k) ≤ spin i j k x y z ∧
    (normSq x y z/(2*k) = spin i j k x y z ↔ x = 0 ∧ y = 0)
theorem minor {i j k : Rat} (hi : 0 < i) (ij : i < j) (jk : j < k) (x y z : Rat) :
    2*i*j*k*(normSq x y z/(2*i) - spin i j k x y z) =
      k*(j-i)*(y*y) + j*(k-i)*(z*z) ∧
    spin i j k x y z ≤ normSq x y z/(2*i) ∧
    (spin i j k x y z = normSq x y z/(2*i) ↔ y = 0 ∧ z = 0)
def bryan (n angle : Rat)
theorem ringPhase (n angle gain : Rat) (hg : gain ≠ 0) :
    bryan n (gain*angle/gain) = bryan n angle ∧
    bryan 2 angle = -2*angle/5
```

### Diffuser residues and spectrum

```lean
theorem primeByCheck {p : Nat} (h : 2 ≤ p)
    (test : ∀ n : Fin (p+1), n.val ∣ p → n.val = 1 ∨ n.val = p) : Nat.Prime p
theorem coprimeShift {p d : Nat} (hp : Nat.Prime p) (hd : d % p ≠ 0) :
    Nat.Coprime p d
theorem dvdDiff {p u v : Nat} (h : u % p = v % p) : p ∣ u-v
theorem affineLE {p a b m n : Nat} (hc : Nat.Coprime p a) (hm : m < p)
    (e : (a*m+b)%p = (a*n+b)%p) : m ≤ n
theorem permRange {p : Nat} {f : Nat → Nat} (bound : ∀ m, f m < p)
    (inj : ∀ m n, m < p → n < p → f m = f n → m = n) :
    ((List.range p).map f).Perm (List.range p)
theorem diffSquare (m d : Nat) : (m+d)^2-m^2 = 2*d*m+d^2
def chirpDiff (p d m : Nat)
theorem qrd {p : Nat} (hp : Nat.Prime p) (odd : p ≠ 2) (d : Nat) (hd : d%p ≠ 0) :
    ((List.range p).map (chirpDiff p d)).Perm (List.range p)
theorem qrdFamily (p : Nat) (h : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (d : Nat) (hd : d%p ≠ 0) :
    ((List.range p).map (chirpDiff p d)).Perm (List.range p)
theorem permSum (swap : ∀ a b c : T, a+(b+c) = b+(a+c))
    {u v : List T} (e : u.Perm v) : u.sum = v.sum
theorem cyclic (R : T → T) (f : Nat → T) (n : Nat)
    (swap : ∀ a b c : T, a+(b+c) = b+(a+c))
    (cancel : ∀ a b c : T, a+b = a+c → b = c)
    (rz : R 0 = 0) (lin : ∀ a b, R (a+b) = R a + R b)
    (fixed : ∀ v, R v = v → v = 0) (step : ∀ i, R (f i) = f (i+1))
    (wrap : f n = f 0) : ((List.range n).map f).sum = 0
theorem qrdCancel {p : Nat} (hp : Nat.Prime p) (odd : p ≠ 2) (d : Nat) (hd : d%p ≠ 0)
    (swap : ∀ a b c : T, a+(b+c) = b+(a+c)) (f : Nat → T)
    (zero : ((List.range p).map f).sum = 0) :
    ((List.range p).map (f ∘ chirpDiff p d)).sum = 0
theorem zeroSum (right : ∀ a : T, a+0 = a) {l : List Nat} {f : Nat → T}
    (h : ∀ i, i ∈ l → f i = 0) : (l.map f).sum = 0
def corr (p : Nat) (f : Nat → T) (d : Nat)
theorem qrdPower {p : Nat} (hp : Nat.Prime p) (odd : p ≠ 2)
    (swap : ∀ a b c : T, a+(b+c) = b+(a+c)) (right : ∀ a : T, a+0 = a)
    (f : Nat → T) (zero : ((List.range p).map f).sum = 0)
    (twist : Nat → T → T) (origin : ∀ x, twist 0 x = x) (tz : ∀ d, twist d 0 = 0) :
    ((List.range p).map (fun d => twist d (corr p f d))).sum =
      (List.replicate p (f 0)).sum
```

### Conjugate impulses and balanced trees

```lean
theorem airy (a b : Rat) (h : a ≠ 0 ∨ b ≠ 0) :
    a*a-b*(-b) = a*a+b*b ∧ a*(-b)+b*a = 0 ∧ 0 < a*a+b*b
def tree : Nat → (Nat → Rat) → Rat
def leaves : Nat → (Nat → Rat) → Rat
theorem equalWeights (k : Nat) (f : Nat → Rat) :
    tree k f = leaves k (fun i => (1/(2:Rat)^k)*f i)
theorem constantTree (k : Nat) (a : Rat) : tree k (fun _ => a) = a
theorem weightSum (k : Nat) : leaves k (fun _ => 1/(2:Rat)^k) = 1
theorem tilt (k : Nat) (f : Nat → Rat) (a b : Rat) :
    tree k (fun i => a+b*f i) = a+b*tree k f
theorem centered (k : Nat) (f : Nat → Rat) (a b : Rat) :
    tree k (fun i => a+b*f i-(a+b*tree k f)) = 0
theorem lostSupport (k : Nat) :
    leaves k (fun _ => 1/(2:Rat)^k) - 1/(2:Rat)^k < 1 ∧
    ¬ ∃ l r : Rat, l+r = 1 ∧ l = r ∧ r = 0
```

### Additive manufacturing

```lean
theorem subSquare (u v : Rat) :
    (u-v)*(u-v) = u*u+v*v-2*(u*v)
theorem gyroidCeiling (s : Rat) :
    9 - 4*s*(3-s) = (2*s-3)^2 ∧ 0 ≤ (2*s-3)^2
theorem rvachevProduct (x y r : Rat) (h : r*r = x*x+y*y) :
    (x+y-r)*(x+y+r) = 2*x*y
theorem rvachevDiagonal (r : Rat) :
    (2-r)^2 = 2*(3-2*r)+(r*r-2) ∧ ((3-2*r)-3)^2-8 = 4*(r*r-2)
theorem helmholtzNyquist :
    1 / (1+4*1*(1:Rat)^2) = 1/5 ∧ 1 / (1+4*2*(1:Rat)^2) = 1/9
```

### Reductive manufacturing

```lean
def minkowskiDilate {α : Type u} (cover : α → α → Prop) (S : α → Prop) (y : α) : Prop
def minkowskiErode {α : Type u} (cover : α → α → Prop) (S : α → Prop) (x : α) : Prop
def minkowskiOpen {α : Type u} (cover : α → α → Prop) (S : α → Prop) : α → Prop
def minkowskiClose {α : Type u} (cover : α → α → Prop) (S : α → Prop) : α → Prop
theorem minkowskiOpening {α : Type u} (cover : α → α → Prop) (S : α → Prop) :
    (∀ y, minkowskiOpen cover S y → S y) ∧
    minkowskiOpen cover (minkowskiOpen cover S) = minkowskiOpen cover S
theorem minkowskiClosing {α : Type u} (cover : α → α → Prop) (S : α → Prop) :
    (∀ x, S x → minkowskiClose cover S x) ∧
    minkowskiClose cover (minkowskiClose cover S) = minkowskiClose cover S
theorem minkowskiComplement {α : Type u} (cover : α → α → Prop) (S : α → Prop) :
    (fun x => ¬ minkowskiOpen cover (fun y => ¬ S y) x) =
      minkowskiClose (fun x y => cover y x) S
theorem minkowskiReflection (B : Int → Prop) (x y : Int) :
    B (x-y) ↔ (fun d => B (-d)) (y-x)
def chatterDen (t : Rat) : Rat
theorem chatterSquare (t : Rat) :
    5*(1-t) + 4*chatterDen t = (2*(1-t)+1)^2 ∧ 0 ≤ (2*(1-t)+1)^2
theorem chatterTransfer (t : Rat) (ht : 0 ≤ t) :
    -(4/5 : Rat) ≤ (1-t)/chatterDen t
theorem chatterAttainment :
    (1-3/2)/chatterDen (3/2) = -(4/5 : Rat) ∧
    (1-(3/2 : Rat)^2)/chatterDen ((3/2)^2) = -(10/17 : Rat)
theorem chatterDepthFloor (K g : Rat) (hK : 0 < K) (hg : g < 0) (floor : -(4/5 : Rat) ≤ g) :
    5/(8*K) ≤ 1/(2*K*(-g)) ∧
    1/(2*K*(-(-(4/5 : Rat)))) = 5/(8*K)
theorem scallopIdentity (R s h : Rat) :
    (R-h)^2 = R^2-(s/2)^2 ↔ 8*R*h = s^2+4*h^2
theorem scallopHeight (R s h : Rat) (hR : 0 < R) (chord : (R-h)^2 = R^2-(s/2)^2) :
    h = s^2/(8*R)+h^2/(2*R)
theorem scallopCurvature (R κ : Rat) (hR : 0 < R) (hκ : 0 ≤ κ) :
    1/R ≤ 1/R+κ ∧ 0 < 1/R ∧
    (0 < 1/R-κ ↔ κ < 1/R) ∧ (1/R-κ = 0 ↔ κ = 1/R)
def skinForcePrimitive (z : Rat) : Rat
def skinMomentPrimitive (z : Rat) : Rat
theorem skinningWitness :
    (skinForcePrimitive 1-skinForcePrimitive (-1) = 0 ∧
      skinMomentPrimitive 1-skinMomentPrimitive (-1) = 0) ∧
    (8*(skinForcePrimitive (1/2)-skinForcePrimitive (-(1/2))) = -6 ∧
      skinMomentPrimitive (1/2)-skinMomentPrimitive (-(1/2)) = 0) ∧
    (8*(skinForcePrimitive (1/2)-skinForcePrimitive (-1)) = -3 ∧
      64*(skinMomentPrimitive (1/2)-skinMomentPrimitive (-1)) = -21 ∧
      skinMomentPrimitive (1/2)-skinMomentPrimitive (-1) ≠ 0)
theorem taylorToolLife (V : Rat) (hV : 0 < V) :
    2+V^3-3*V = (V-1)^2*(V+2) ∧
    0 ≤ 2+V^3-3*V ∧ (2+V^3-3*V = 0 ↔ V = 1)
```
