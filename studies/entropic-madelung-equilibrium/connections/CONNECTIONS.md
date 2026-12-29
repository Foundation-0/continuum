# Where the entropic Madelung packages touch open problems

**Status:** working notes, 2026-12-29. Not peer reviewed. No novelty is claimed.

These notes work through PR #101 (the transcript, at `5cc964c`), PR #102 (the refutation and the repaired wall, at `f50f816`) and PR #103 (the obstruction set and the finite-resolution identities, at `24ac825`). The question is which of their ideas connect to live questions in neighbouring fields, and whether any of them moves such a question. Eight bridges were tested by calculation. Each claim carries a label.

- **CHECKED**: confirmed by [`check_connections.py`](check_connections.py) (sympy, 19 checks).
- **COMPUTED**: numerical, reproducible with [`regularity_ladder.py`](regularity_ladder.py).
- **HAND**: derived by hand here, not machine-checked.
- **KNOWN**: in the literature. See the caveat on sources in section 8.
- **OPEN**: a question, or a reading that has not been tested.

## 0. Summary

| Idea in the PRs | Field it belongs to | What the calculations here add |
|---|---|---|
| Repaired logarithmic wall (#102) | Regular black holes from pure gravity; strong cosmic censorship | The coupling switches off at exactly the blueshift rate. The smoothness criterion is confirmed on three further walls. With exponential tails, tested at seven decay rates, there is a threshold near γ = κ₋/2 (section 1) |
| Repaired wall against Bianconi's operator (#102, #103) | Gravity from Entropy | The wall variable ψ is an eigenvalue of the Riemann block. The repaired solution lies inside the full 2-form domain. With rotation the wall shrinks from a sphere to a ring (section 2) |
| Growing vacuum mode (#102 section 5, #103 section 1.5) | Quadratic gravity, Born–Infeld gravity | No positive block weights remove it. The scalar block alone is a healthy f(R) model. The Palatini form is healthy but equal to general relativity (section 3) |
| De Sitter core from the logarithm (transcript) | Non-perturbative vacua | A second de Sitter vacuum exists at βλ = 0.7153. It is the top of a hill, not a core (section 3.3) |
| Divergence against Einstein–Hilbert (#103, 1.3 and 1.4) | Entanglement and gravity | Same split as the first law of entanglement. In Lorentzian signature the divergence is not even bounded below (section 4) |
| Finite-resolution identities (#103 Part 3) | Statistical mechanics, quantum information, model reduction | Mapping only; these are classical cases of known identities (section 5) |
| Vortex theorems (#102 Theorem 3, #103 2.1 and 3.5) | Hairy black holes, foundations of quantum hydrodynamics | Mapping only; both match known results (section 6) |

The strongest link is the first. Whether inner horizons are stable in quasi-topological gravity is an open question in the 2026 literature, and the thin-shell method used to study it is disputed. #102's continuous-flux system addresses that question directly, and the tests below support its criterion beyond the cases it was derived for.

## 1. Inner horizons of regular black holes

### 1.1 Where the repaired wall sits (KNOWN)

Field equations of the form h(ψ) = 2M/r³ come from quasi-topological gravity: Bueno, Cano and Hennigar in D ≥ 5, and four-dimensional non-polynomial versions by Bueno, Cano, Hennigar and Murcia and by Borissova and Carballo-Rubio. The reduction to a two-dimensional Horndeski theory that #102 uses is theirs. The same function h gives a generalised Friedmann equation, studied by Borissova and Magueijo, which matches row 10 of #102's table.

Three facts from that literature frame #102's result.

1. **The first horn of the transcript's fork is closed in this class.** Di Filippo, Kolář and Kubizňák build regular black holes with κ₋ = 0 in quasi-topological gravity, with a triple inner root as #102 Theorem 2 and #103 Theorem 1.11 require. They prove that this is possible only at special values of the mass, in every such theory. #102 Theorem 2(b) gives the reason in one line: a shift of the mass leaves the wall unchanged and makes the root simple.
2. **The second horn is open.** Frolov and Zelnikov study mass inflation in these black holes with colliding thin null shells. Di Filippo, Kubizňák and Srinivasan argue that such shells do not exist in these theories and conclude that the stability of the inner horizon is unresolved.
3. Bonanno, Khosravi and Saueressig note that a tamed inner horizon violates strong cosmic censorship, so the spacetime may not be globally hyperbolic. Section 1.5 returns to this.

### 1.2 The coupling switches off at the blueshift rate (HAND, CHECKED, COMPUTED)

Write the wall through its saturation curve ψ(H), where H = 2M/r³ is the curvature general relativity would have. Then 1/h′ = dψ/dH =: w. For the logarithm, ψ = (1 − e^{−βH})/β and w = W = e^{−βH}.

Along an outgoing ray, #102's limit for M_v and the horizon condition r₋²(1 − W₋) = β combine to

    d(βH)/dv → κ₋ (r₋/r_∞)³,     so     W ≈ exp[−κ₋ (r₋/r_∞)³ v].

The gravitational coupling therefore decays at the rate at which the ingoing flux is blueshifted, up to the factor (r₋/r_∞)³ ≥ 1. This sharpens the bound W ≤ Ce^{−cv} in Step 6 of #102's proof. #102's own run confirms it: the measured rate of ln W between v = 202 and 240 is 0.885, against 0.886 predicted once the finite-time correction to M_v is included.

For a general wall the statement is R_VV ∝ L a² ψ′(H(v)) with H growing linearly in v. **Smoothness is decided by how fast ψ(H) saturates.**

### 1.3 A regularity ladder for algebraic walls (COMPUTED)

Take ψ = H/(1 + (βH)ⁿ)^{1/n}, so that w ~ H^{−N} with N = n + 1. The case n = 1 is the Hayward-type function of #102. Its corollary predicts R_VV ~ v^{P−N} for ingoing flux L ~ v^{−P}. With P = 4 and β = 0.5:

| n | N | Predicted exponent | Measured, successive intervals up to v = 1200 |
|---|---|---|---|
| 1 | 2 | 2 | 1.57, 1.67, 1.73, 1.77, 1.80 |
| 2 | 3 | 1 | 0.82, 0.86, 0.88, 0.90, 0.91 |
| 3 | 4 | 0 | −0.22, −0.17, −0.14, −0.12, −0.11 |
| 4 | 5 | −1 | −1.26, −1.21, −1.17, −1.15, −1.13 |

All four approach the predicted value from below at the same slow rate, which #102 attributes to M = cv − O(ln v). Only n = 1 was tested before.

**Consequence (HAND).** By Step 4 of #102, the regular coordinate satisfies V_* − V ~ v^{1−P}. So

    R_VV ~ (V_* − V)^{−s},     s = (P − N)/(P − 1) < 1.

The curvature diverges for P > N but is integrable. The radius function is then C¹ with Hölder exponent 1 − s. Compare the three cases.

| Theory | Regularity of the metric at the Cauchy horizon |
|---|---|
| General relativity | continuous, Christoffel symbols not square-integrable |
| Algebraic wall, P > N | C¹, curvature integrable, not C² |
| Logarithmic wall | C^∞ (#102) |

The general relativity row is the expected generic behaviour. Poisson and Israel take P = 12 for the quadrupole tail, so an algebraic wall with small N is in the middle row.

### 1.4 Exponential tails: a threshold near γ = κ₋/2 (HAND, COMPUTED)

Take L = L₀e^{−γv}. This violates hypothesis (B) of #102's theorem, so the following is a prediction from its formulas, not a consequence of the theorem. Repeating the derivation of (5) with this flux gives F₀ = 2W₋L/(r₋(κ − γ)) for γ < κ. Then, with c = (r₋/r_∞)³ and μ₀ the power-law limit of M_v:

| Regime | Mass | ln W | ln R_VV |
|---|---|---|---|
| γ < κ | M_v → (1 − γ/κ) μ₀ | rate −(κ − γ)c | rate γ − (κ − γ)c |
| γ > κ | bounded | constant | rate 2κ − γ |

`regularity_ladder.py` confirms all three columns for γ/κ = 0.2, 0.35, 0.5, 0.65, 0.8, 1.5 and 2.5, to four digits.

| γ/κ | M_v/μ₀ | d ln W/dv ÷ κ | d ln R_VV/dv ÷ κ | Predicted | R_VV |
|---|---|---|---|---|---|
| 0.20 | 0.8000 | −0.8082 | −0.6082 | −0.6082 | bounded |
| 0.50 | 0.5000 | −0.5052 | −0.0052 | −0.0052 | bounded |
| 0.65 | 0.3500 | −0.3537 | +0.2963 | +0.2963 | diverges |
| 1.50 | 0 | 0 | +0.4999 | +0.5000 | diverges |
| 2.50 | 0 | 0 | −0.5001 | −0.5000 | bounded |

So the logarithmic wall leaves R_VV bounded for γ/κ < c/(1 + c), which is just above 1/2, and for γ/κ > 2. Between them it diverges. General relativity has only the upper window.

Exponential tails are what black holes in de Sitter space have, and there the ratio of the decay rate to κ₋ decides strong cosmic censorship (Cardoso and co-authors). The model here is asymptotically flat and the tail is put in by hand, so this is a pointer, not a result about de Sitter black holes.

**The pattern.** A wall has to saturate one class faster than the tail decays. Against power-law tails, algebraic saturation is marginal and the logarithm is smooth. Against exponential tails, the logarithm is marginal.

### 1.5 What this means for determinism (OPEN)

In all of these theories the Cauchy horizon is more regular than in general relativity. For any bounded-curvature wall the metric is at least C¹, so the formulation of strong cosmic censorship due to Christodoulou, which asks that the metric not extend with square-integrable Christoffel symbols, fails on geometric grounds. In general relativity it is mass inflation that makes that formulation plausible.

So #102's theorem trades a singularity for a loss of predictability, and its smooth extension is not unique. One feature of the model may restore a boundary: at the Cauchy horizon M → ∞ and w → 0, so the field equation degenerates and the dust energy diverges. Whether w = 0 is a regular surface or the edge of the theory is the question that decides how to read the result.

Two remarks for anyone testing #102's proof.

- The ray reported by `inner_horizon.py` starts below r₋, where F < 0 (r = 0.7188 against r₋ = 0.7387 in the logarithmic run). It becomes trapped once the growing mass moves the inner apparent horizon inward towards √β. The numerics therefore cover rays outside the rectangle of the theorem, which assumes the region stays trapped throughout. The agreement suggests that the theorem extends to them.
- The rate in section 1.2 is an exact target for Step 6, in place of an unspecified constant c.

## 2. The repaired wall and Bianconi's operator

#102 presents the repaired wall as a different action from Gravity from Entropy. The two are closer than that.

**ψ is an eigenvalue of the Riemann block (CHECKED).** In any spherically symmetric spacetime, static or not,

    R^{θφ}_{θφ} = (1 − (∇r)²)/r² = ψ,

and the 2-form tangent to the spheres is an eigen-2-form of the curvature operator. The repaired wall W = 1 − βψ is that one eigenvalue of I − βRiem, in the pair-sum normalisation. In the double-sum normalisation of #103 section 1.5, replace β by 2β.

**Where Schwarzschild leaves the domain (CHECKED).** The four distinct eigenvalues on a static metric are −f″/2, −f′/2r (twice) and (1 − f)/r². On Schwarzschild they are (2, −1, −1, 2)M/r³. So 1 − βK reaches zero at r³ = 2βM, the radius where the curvature becomes of order 1/β.

**The repaired solution never leaves it (CHECKED).** On f = 1 − (r²/β)(1 − e^{−y}), with y = 2βM/r³, every eigenvalue has the form

    βK = 1 − e^{−y} q(y),     q = 1 + 9y²/2,   1 + 3y/2,   1 + 3y/2,   1.

Each q is at least 1, so βK < 1 for every r > 0 and in every sector, with equality only at the centre. The wall eigenvalues 1 − βK lie in (0, 2.58]. So the solution of the single-eigenvalue theory satisfies the wall of the whole Riemann block, although only one eigenvalue was imposed.

The quasi-topological theory can then be read as the second-order relative of the Riemann block: it keeps one eigenvalue and has no extra modes. This is a reading, not a derivation. One test is available: #102 reports from arXiv:2602.13694 that the full theory corrects Schwarzschild at order r⁻⁴, and the repaired wall gives f = 1 − 2M/r + 2βM²/r⁴. Comparing the two coefficients needs the paper's text.

**With rotation the wall shrinks to a ring (CHECKED on the Kerr background).** On Kerr the eigenvalues are (2z, −z, −z) and conjugates with z = M/(r − ia cos ϑ)³ (#103, 1.13). The eigenvalue 1 − ρ₀³/(r − ia cos ϑ)³, with ρ₀³ = 2βM in the pair-sum normalisation, vanishes for r > 0 only at r = ρ₀ on the equator. For a = 0 the zero set is a sphere. For any a ≠ 0 it is a ring, and the eigenvalue winds once in the complex plane around it.

Three consequences for a rotating version of the repaired wall, the item both PRs list as open:

- A wall built from eigenvalues of the Riemann block encloses nothing once a ≠ 0. The determinant of the block is a product of conjugate pairs. It is never negative and vanishes only on rings.
- #103 says positivity "already fails" on Kerr because the eigenvalues are not real. The domain condition stated in #102, that no eigenvalue lies on (−∞, 0], is the right one. Kerr meets it except on surfaces of measure zero: the equatorial disc r < ρ₀ for the first eigenvalue, and cones near the ring for the other pair (HAND). The trace of the logarithm is real and continuous across them.
- A rotating wall needs a real invariant that sees the mass. Mass inflation shows up in the boost-invariant Coulomb part of the curvature, which is why ψ sees it although #102 Theorem 4 shows that Ricci eigenvalues miss the blueshift. The modulus of the complex Coulomb scalar is the natural candidate. Nothing here tests it.

## 3. Can a logarithmic wall be both healthy and active?

Both PRs find a growing spin-2 mode, and #103 asks whether other block weights would remove it.

### 3.1 No positive weights remove it (CHECKED)

Give the scalar, Ricci and Riemann blocks weights w₀, w₁, w₂ and put A = w₀ + w₁ + w₂. About flat space

    m₂² = −2A / (β(w₁ + 4w₂)),     m₀² = A / (β(3w₀ + w₁ + w₂)).

The weights (0,1,0) and (1,1,1) give the four masses of #103 Theorem 1.14, which agree with Pereira's. For non-negative weights the spin-2 mass squared is negative whenever that mode exists. It is absent only on w₁ + 4w₂ = 0, which for non-negative weights means w₁ = w₂ = 0.

This is the old problem of determinant actions in the metric formalism (Deser and Gibbons, for Born–Infeld gravity) and of quadratic gravity (Stelle).

### 3.2 Three healthy alternatives (CHECKED, KNOWN)

| Construction | Extra modes | Does the wall act in vacuum? |
|---|---|---|
| Metric formalism, Ricci or Riemann block | growing spin-2 mode | Ricci: not on the branch connected to general relativity (#102 Theorem 1, Corollary 1.2). Riemann: yes |
| Scalar block alone: f(R) = −ln(1 − βR)/β | one scalar, m₀² = 1/(3β) > 0 | no, since R = 0 on Kerr |
| Palatini form of the 4×4 model | none | no, anywhere |
| Quasi-topological h(ψ) | none in the spherical sector | yes |

*Scalar block.* On the domain βR < 1, f′ = 1/(1 − βR) > 0 and f″ > 0, which are the standard conditions for an f(R) model to have no ghost and no tachyon. The effective coupling is G/f′ = G(1 − βR), so gravity switches off linearly at the wall.

*Palatini form (HAND, CHECKED).* Let the connection be independent, as in Eddington-inspired Born–Infeld gravity. The connection is then the Levi-Civita connection of

    q = G̃ / √det(G̃g⁻¹),     G̃ = g + αM − βRic,

so **the matter-induced metric of the transcript is the connection metric, up to a conformal factor**. For m = 0 the metric equation is X(I + X)⁻¹ = cI, which forces X = ξI with ξ constant. Then q is a constant multiple of g, and the equations are those of general relativity with a massless scalar and a cosmological constant. This holds for every solution. The Palatini form removes the growing mode and the mechanism together.

**In all four rows the effective coupling is the wall function itself.** It is H = (I + X)⁻¹ in the 4×4 model, 1/f′ = 1 − βR in the scalar block and 1/h′ = W in the repaired wall. A logarithmic action is a theory in which gravity switches off at a limiting curvature. That idea is due to Markov and Mukhanov, and the scale-dependent coupling of asymptotic safety is a current version of it.

### 3.3 A second de Sitter vacuum, on top of a hill (CHECKED)

#103 Theorem 1.6 gives Λ as a function of λ on the branch Ric = λg. That function is not one-to-one. It rises to its maximum (2 ln 2 − 1)/β at βλ = 1/2 and falls to −∞ at the wall. For Λ = 0 there is a second vacuum,

    Ric = λ*g,     βλ* = 0.7153,     W = 0.2847 I.

This answers part of the first open item of #102 section 7. The vacuum is not a power series in β, so Corollary 1.2 does not exclude it, and every Einstein space with this λ is an exact solution.

It does not give the de Sitter core the transcript wanted. Linearising the lapse constraint about de Sitter gives a scalar mode obeying δ̈ + 3Hδ̇ + m²δ = 0 with

    m² = (1 − 2βλ)/β   (Ricci block),     m² = (1 − 2βR)/(3β)   (scalar block).

Both reduce to the flat-space scalar masses at zero curvature. Both vanish where the two vacua merge, and both are negative on the second vacuum. For the scalar block the second vacuum is exactly the maximum of the scalaron potential (e^χ − 1 − χ)e^{−2χ}/2β, which falls to zero on one side at flat space and on the other at the wall, χ → ∞. The spin-2 mode remains on this branch, with m₂² = −2(1 − βλ)/β (HAND).

## 4. A divergence or an action

#103 proves that the transcript's printed action is, on shell, a true divergence, Tr Y − n − ln det Y, and that a divergence cannot begin with the Einstein–Hilbert term (Theorems 1.3 and 1.4).

**The same split in the literature (KNOWN).** Jacobson's entanglement equilibrium, and the holographic derivations by Lashkari, Van Raamsdonk, Faulkner and co-authors, obtain the Einstein equation from the vanishing of the linear term of a relative entropy, the first law of entanglement. The quadratic remainder is Fisher information, which equals canonical energy. So the Einstein–Hilbert term is the linear term that a divergence must lack, and the divergence proper begins at ½Tr X².

**What the printed action is (HAND).** To leading order ½Tr X² is the squared norm of the trace-reversed Einstein equations, X = (αM − βRic)g⁻¹, in the affine-invariant metric on symmetric matrices. Its zeros are exactly the solutions of general relativity with the scalar field. For m = 0 the same set is stationary for the repaired action, by #102 Theorem 1. The two readings share the sector X = 0 and differ everywhere else.

**In Lorentzian signature the divergence is not bounded below (CHECKED).** Along #103's determinant-one path of rotations, Tr Y − 2 − ln det Y = 2 cos p − 2 ≤ 0. The property that makes it a divergence, a minimum at Y = I, holds in Riemannian signature only. This joins Theorems 1.3 and 1.9 of #103: the equilibrium reading fails on signature even before dynamics is considered.

## 5. The finite-resolution identities

These results of #103 Part 3 are classical cases of identities in active use. The connections may help place the planned paper.

| Result in #103 | Known as | Open question it touches |
|---|---|---|
| 3.1: H(Πμ) − H(μ) = D(μ‖Πμ), and the chain rule | Observational entropy (Šafránek, Deutsch, Aguirre); relative entropy of coherence and of asymmetry, which are the quantum versions with Π a conditional expectation | Second-law statements for isolated quantum systems |
| 3.1 bridge: coarse error ≤ √(2D) | Approximate lumpability of Markov chains; information closure | Error bounds for Mori–Zwanzig closures in reduced models; when a coarse description is autonomous |
| 3.2: memory identity | Discrete-time Mori–Zwanzig, as in data-driven Koopman learning | The same |
| 3.2: no arrow without an initial condition | Loschmidt and Zermelo; the Past Hypothesis | None new |
| 3.3: gradient flows do not oscillate | GENERIC and metriplectic dynamics | Whether gravity can be an entropic force and conservative (Visser; Carney and co-authors) |
| 3.4: squarefree flow | B-free systems (Sarnak, Peckner) | None new |
| Double-slit routes | Sorkin's third-order interference and its tests | Signalling in nonlinear extensions |

The bound in the second row is the item most likely to be useful outside this study. As stated, its cumulative form stops being informative once the hidden entropy is of order one. A sharper version would use only the part of μ − Πμ that the dynamics moves between blocks.

Theorem 3.3 also bears on the transcript's starting point. An equilibrium principle with a positive operator cannot give orbits; the reversible part is an input. This is the content of the long-running objection to entropic gravity, and #103's result is a clean finite-dimensional form of it.

## 6. The vortex theorems

- **#103 Theorem 3.5 is Wallstrom's objection.** The Madelung equations hold for any winding, and integer circulation is a separate condition. Wallstrom raised this in 1994 against deriving the Schrödinger equation from hydrodynamic or stochastic mechanics, and it is still the standard test for such programmes. The half-integer solution in #103 is of the kind he used.
- **#102 Theorem 3 and #103 Theorem 2.1 match the interior of hairy black holes.** Brihaye, Herdeiro and Radu argue that Kerr black holes with synchronised hair have no regular inner horizon, for the reason given in both PRs: synchronisation cannot hold at both horizons. Both PRs should cite it.
- The Newtonian limit of the transcript's system is the Schrödinger–Poisson system of fuzzy dark matter, where quantised vortex lines with empty cores are studied (Hui and co-authors). That is where the vortex ideas have observational content. The black-hole interior is not.

## 7. What to do next, in order of expected value

1. **De Sitter version of section 1.4.** Add a cosmological constant to the repaired wall and compute the decay rate of perturbations and κ₋ for the static solution. This asks whether the bounded window γ/κ₋ < 1/2 is reached, and connects the model to the existing literature on strong cosmic censorship.
2. **A scattering matter model.** The dust energy diverges at the Cauchy horizon while the geometry stays smooth. A scalar field in the same reduced system would show whether the decay of the coupling survives backscatter.
3. **Rotation through a real invariant** (section 2), tested first in the slow-rotation expansion of a four-dimensional non-polynomial theory. The ring result rules out eigenvalue walls.
4. **The r⁻⁴ coefficient** against arXiv:2602.13694 (section 2).
5. **Extend #102's theorem** to exponential tails and to rays that start below r₋ (sections 1.4 and 1.5). The numerics say both hold.
6. **Sharpen the closure bound** of #103 section 3.1 (section 5).

## 8. Reproduction, sources and limits

```bash
python3 -m pip install "sympy==1.14.0" numpy
python3 -I -B check_connections.py      # about 10 s, 19 checks
python3 -I -B regularity_ladder.py      # about 2 min on 4 cores
```

`regularity_ladder.py` uses the integration scheme of `inner_horizon.py` from PR #102 with a different wall function and flux law. The files here do not depend on the other two branches.

**Limits.**

- Sections 1.3 and 1.4 are numerical, at one value of β and one resolution, on the last outgoing ray. The Hölder statement in 1.3 and the reading in 1.5 are derived from #102's estimates and inherit their status.
- Section 1.4 is outside the hypotheses of #102's theorem.
- The spin-2 mass on the second vacuum (3.3) and the Palatini reduction for m ≠ 0 are not machine-checked. For m ≠ 0 the Palatini metric equation still forces X to be a multiple of the identity, now depending on the density, which suggests general relativity with a modified scalar potential.
- The rotating statement in section 2 is about the Kerr background, which is not a solution of the three-block theory.

**Sources.** arXiv was not reachable from this environment. The first group was confirmed on 2026-12-29 through search summaries of abstracts. The second group is cited from memory and was not re-read. All of them need checking against the text before publication.

Confirmed through search summaries:

- Bueno, Cano, Hennigar, *Regular black holes from pure gravity*, [arXiv:2403.04827](https://arxiv.org/abs/2403.04827). Whether the static metric of #102 appears there could not be confirmed.
- Bueno, Cano, Hennigar, Murcia, *Regular black hole formation in four-dimensional non-polynomial gravities*, [arXiv:2509.19016](https://arxiv.org/abs/2509.19016)
- Borissova, Carballo-Rubio, *Regular black holes from pure gravity in four dimensions*, [arXiv:2602.16773](https://arxiv.org/abs/2602.16773)
- Borissova, Magueijo, on non-singular cosmologies in these theories, [arXiv:2603.17654](https://arxiv.org/abs/2603.17654)
- Di Filippo, Kolář, Kubizňák, *Inner-extremal regular black holes from pure gravity*, [arXiv:2404.07058](https://arxiv.org/abs/2404.07058)
- Carballo-Rubio et al., *Regular black holes without mass inflation instability*, [arXiv:2205.13556](https://arxiv.org/abs/2205.13556)
- Frolov, Zelnikov, on mass inflation with thin shells in quasi-topological gravity, [arXiv:2601.01861](https://arxiv.org/abs/2601.01861)
- Di Filippo, Kubizňák, Srinivasan, *Mass inflation and thin shells in quasi-topological gravity*, [arXiv:2604.27980](https://arxiv.org/abs/2604.27980)
- Bonanno, Khosravi, Saueressig, *Regular black holes with stable cores*, [arXiv:2010.04226](https://arxiv.org/abs/2010.04226)
- Pereira, *Vacuum Gravity from Entropy: Stability, Spectra, and Exact Waves*, [arXiv:2607.18518](https://arxiv.org/abs/2607.18518)
- Brihaye, Herdeiro, Radu, *Inside black holes with synchronized hair*, [arXiv:1605.08901](https://arxiv.org/abs/1605.08901)
- Cardoso et al., *Quasinormal modes and strong cosmic censorship*, [arXiv:1711.10502](https://arxiv.org/abs/1711.10502)

From memory:

- Deser and Gibbons (1998) on Born–Infeld–Einstein actions; Bañados and Ferreira (2010) on Eddington-inspired Born–Infeld gravity; Stelle (1977) on quadratic gravity
- Markov and Mukhanov (1985) on a limiting curvature from a vanishing coupling
- Poisson and Israel (1990) and Ori (1991) on mass inflation; Christodoulou's formulation of strong cosmic censorship; Dafermos, and Luk and Oh, on the spherical models
- Jacobson (1995, 2015); Lashkari, McDermott, Van Raamsdonk (2013); Faulkner et al. (2013); Lashkari and Van Raamsdonk (2015)
- Šafránek, Deutsch, Aguirre (2019) on observational entropy; Baumgratz, Cramer, Plenio (2014) on coherence
- Grmela and Öttinger (1997) on GENERIC; Visser (2011) on conservative entropic forces; Carney et al. (2025) on entropic forces in quantum mechanics
- Wallstrom (1994); Sorkin (1994); Hui et al. (2021) on vortices in light dark matter
