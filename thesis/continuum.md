# On Relational Perception: A Framework for Reading the Continuum

Every scientific instrument and every formal language shares an unspoken pathology: they assume the universe is made of *things* sitting at *points* evolving along an external *clock*. We slice a seamless, wave-like continuum with arbitrary grids, label the resulting fragments with human nouns, and then wonder why our deepest theories fracture at the seams.

This is a structural mismatch as much as a technical limitation. The finite strings over any finite alphabet form a countable set ($\aleph_0$), whereas the continuum is uncountable ($\mathfrak{c} > \aleph_0$, Cantor). Whatever a symbol system can name is therefore a countable sliver of the continuum; reading that cardinality gap as a statement about physical reality is the working premise of this essay, not a theorem. The answer is to keep rigor and rebuild mathematics and empiricism around a single realization: **what is real is the invariant that survives every change of net, more than the sample any one net captures.**

## I. Dissolving the Frame: From Objects to Invariants

To perceive the continuum on its own terms, four inherited habits must be replaced at the root.

**1. Replace points with overlapping relations.**
A point in $\mathbb{R}^n$ is an idealization: heuristically, resolving one exactly would take unbounded energy. In pointless topology (the theory of locales and sites), space is defined by regions and how they overlap, with points as a derived notion. In category theory, the Yoneda lemma shows that an object of a fixed category is determined up to isomorphism by the web of morphisms it has with every other object of that category. We can learn what a phenomenon is by mapping how it transforms under every possible interaction.

**2. Replace external clocks with intrinsic flow.**
A ticking reference clock imposes an outside rhythm on a system. Quantum statistical mechanics offers an alternative: Tomita–Takesaki modular theory shows that a faithful normal state $\omega$ on a von Neumann algebra generates its own one-parameter automorphism group,

$$\sigma_s^{\omega}(a) = \Delta_\omega^{is}\, a\, \Delta_\omega^{-is},$$

which satisfies the KMS condition with respect to $\omega$. The thermal time hypothesis of Connes and Rovelli (Class. Quantum Grav. 11, 2899, 1994) proposes that physical time *is* this modular flow, an internal parameter woven out of correlation and asymmetry. That identification is a hypothesis, and this framework adopts it as one.

**3. Quotient out the observer.**
An observation is a physical coupling between a system $\mathfrak{A}$ and a probe $\mathfrak{B}_\phi$. Treat the available changes of observation method (different sensors, sampling rates, polarizations and bases) as a monoid, or more generally a category, of transformations $\mathcal{M}_{\mathrm{obs}}$. It is a monoid and not a group because decimation, band-limiting and projective measurement lose information and have no inverse. Anything that changes when you twist the probe is an artifact of the apparatus.

The invertible part of $\mathcal{M}_{\mathrm{obs}}$ is a group $G_{\mathrm{obs}}$ acting on readouts $F$. For it, "observer-invariant data" has two precise readings. The first is the fixed points of the action, which is the categorical limit of the diagram $BG_{\mathrm{obs}} \to \mathbf{Set}$:

$$F^{\mathrm{inv}} \;\equiv\; \lim_{BG_{\mathrm{obs}}} F \;=\; \{\, x : g \cdot x = x \ \text{for all } g \in G_{\mathrm{obs}} \,\}.$$

The second, when $G_{\mathrm{obs}}$ is compact with Haar measure $\mu$ (or amenable, with an invariant mean in place of $\mu$), is the Reynolds average $\bar F = \int_{G_{\mathrm{obs}}} (F \circ g)\, d\mu(g)$, which projects onto those fixed points. For the non-invertible part, invariance means agreement along the morphisms of $\mathcal{M}_{\mathrm{obs}}$, again a limit taken over that category.

**4. Unify modalities through gauge geometry and obstruction.**
Vision, sound, pressure, magnetism and heat are separate only to biological organs. Mathematically, they can be modelled as local sections of a single underlying bundle or sheaf. When sensor streams fail to glue across overlapping patches, part of that mismatch is noise, and part can be a cohomological obstruction (Čech classes in $\check{H}^k$) or curvature ($\mathcal{F}_{\mathcal{A}}$). Independent noise alone makes local sections inconsistent even over a cover with $\check{H}^1 = 0$, so a failure to glue is not by itself evidence of an obstruction; the mismatch is not only noise, and not only obstruction, and separating the two is the measurement problem (Robinson, "Sheaves are the canonical data structure for sensor integration", Information Fusion 36, 208–224, 2017, doi:10.1016/j.inffus.2016.12.002). A "pattern" is then a non-trivial topological hole, a holonomy loop, or a persistent homology class that survives when the data is stretched or resampled.

## II. The Generative Grammar of the Continuum

**Working hypothesis.** Once labels, grids and single-sense silos are stripped away, raw telemetry across very different physical domains (spacetime strain, radio bursts, planetary vibrations, neural arrays) is organized by the same four transformations described below. This is a hypothesis to test. No analysis of measured data in this repository supports it yet.

### 1. Subtractive Selection (Interference and Scale Flow)

Human intuition builds structures additively, stacking particles like bricks. The continuum also builds structures **subtractively**. Across all paths and phases, waves interfere destructively and cancel; what persists as "matter" or "signal" is concentrated near stationary phase ($\delta S[\Phi] = 0$).

Across changes of scale, the renormalization group ($\mathcal{R}_{e^\ell}$) performs a similar filtration. As you zoom out, microscopic details decay along irrelevant directions, driving different systems into the same universality classes governed by fixed points ($\beta(g^*) = 0$). At those fixed points the system forgets its details and remembers its symmetries and dimensions.

### 2. Symmetry Fracture and Topological Memory

A perfectly symmetric continuum has no features. Structure enters when a continuous symmetry $G$ breaks to a subgroup $H$, leaving a vacuum manifold $G/H$. When a field settles unevenly across space, it can trap topological defects classified by $\pi_k(G/H)$, up to the action of $\pi_1$: in three spatial dimensions, $\pi_0$ gives walls, $\pi_1$ strings and vortices, $\pi_2$ monopoles (Kibble, J. Phys. A 9, 1387, 1976; Mermin, Rev. Mod. Phys. 51, 591, 1979). Some particle-like objects, such as solitons, are exactly this kind of topological scar, a knot in the continuum that cannot be untied smoothly without tearing the medium. The elementary particles of the Standard Model are not described this way.

### 3. Irreversibility as Geometry

Time's arrow can be read as a geometric asymmetry in path space. For Fokker–Planck and porous-medium type equations, dissipative evolution is a gradient flow on the space of probability distributions with the Wasserstein metric, $\partial_t \rho = -\operatorname{grad}_{W_2}\mathcal{F}$ (Jordan, Kinderlehrer and Otto, SIAM J. Math. Anal. 29, 1998; Otto 2001). Dynamics without detailed balance are not of this form. More generally, with $k_B = 1$, the entropy production along a trajectory $\Gamma$ is the log-likelihood ratio between the forward path measure $P$ and the path measure $\tilde{P}$ of the time-reversed protocol, evaluated on the reversed trajectory $\Theta\Gamma$ (Crooks, Phys. Rev. E 60, 2721, 1999; Seifert, Phys. Rev. Lett. 95, 040602, 2005):

$$\Sigma[\Gamma] = \ln \frac{dP[\Gamma]}{d\tilde{P}[\Theta\Gamma]},$$

assuming the two measures are mutually absolutely continuous. For time-independent driving, $\tilde{P} = P$.

Wherever forward and backward paths fail to mirror one another, directionality (ratchets, memory, aging and causal history) emerges from reversible micro-laws.

### 4. Duality and Emergent Space

Modern theoretical physics and mathematics keep finding that apparently unrelated descriptions are linked by precise correspondences. The strongest forms are equivalences of categories and dualities: $\tau \mapsto -1/\tau$, which at $\theta = 0$ maps coupling $g$ to $4\pi/g$ and so exchanges strong and weak coupling (S-duality, conjectural in general), or the Fourier transform, which exchanges waves and frequencies. Adjunctions ($L \dashv R$) are a weaker and more common link: a natural bijection $\operatorname{Hom}(LA, B) \cong \operatorname{Hom}(A, RB)$ whose unit and counit need not be invertible. Free ⊣ forgetful between $\mathbf{Set}$ and $\mathbf{Grp}$ is an adjunction and not an equivalence. Only an adjoint equivalence is an exact translation (Mac Lane, *Categories for the Working Mathematician*, §IV.1 and §IV.4).

In holographic settings, the Ryu–Takayanagi formula relates entanglement entropy to the area of a minimal surface at leading order, $S_{\mathrm{vN}} = \operatorname{Area}(\gamma)/4G_N$ (Phys. Rev. Lett. 96, 181602, 2006). The conjecture that spatial distance emerges from mutual information and entanglement, so that space is the geometric shape *of* correlation, follows Van Raamsdonk (2010) and remains a conjecture.

## III. The Vertical Axis: Scale, Fractals, and Abstraction

These transformations repeat vertically, across scales of size, self-similar structures and strata of abstraction.

**Discrete scale and complex dimensions.**
When invariance holds only at discrete magnification steps $\lambda^n$, power laws acquire a log-periodic modulation: $\mathcal{O}(x) = x^\beta P(\ln x / \ln \lambda)$ with $P$ 1-periodic. Expanding $P$ in a Fourier series gives complex exponents $s_n = \beta + i\,2\pi n/\ln\lambda$ (Sornette, Phys. Rep. 297, 239, 1998). Attractors of recursive contractions (iterated function systems) are often fractal, though not always: $[0,1]$ is the attractor of $x \mapsto x/2$ and $x \mapsto x/2 + 1/2$ (Hutchinson 1981). Multifractal *measures* are characterized by a continuous spectrum $f(\alpha)$ describing how singularities of different strength nest inside one another; a monofractal has a degenerate spectrum.

**Emergence as commutation.**
Consider a micro-level state space $\mathcal{X}_k$ with dynamics $T_k$, mapped by a coarse-graining projection $\pi_k$ to a macro-level state space $\mathcal{X}_{k+1}$ (a metric space with metric $d$) with dynamics $T_{k+1}$. The failure of the two paths to commute is

$$\delta_{\mathrm{emg}}^{(k)} = \sup_{x \in \mathcal{X}_k} d\big(\pi_k(T_k x),\, T_{k+1}(\pi_k x)\big).$$

Other choices, such as an average of $d$ under an invariant measure on $\mathcal{X}_k$, are possible and should be stated when used. Take a family of coarse-grainings indexed by a resolution parameter, for example the cell size of $\pi_k$. This framework proposes that an abstraction level is real, more than a convenient fiction, when $\delta_{\mathrm{emg}}^{(k)} \to 0$ along that family while the macro-dynamics gain causal closure and predictive compression over the micro-level (an $\epsilon$-machine minimal sufficient partition). On that proposal, a fluid wave, a cell or an economy is an authentic stratum because the dynamics approximately commute at that scale.

**Recursive fixed points and stratification.**
The proposal here is that scale, self-similarity and abstraction share one operation: each level's web of relations (its spectra, symmetries and obstructions) is compressed into a single object that becomes an *atom* at the next level. To state it with consistent types, let $\mathcal{C}_{k+1}$ be a category whose objects are the entities of level $k+1$, and let $\mathfrak{T}_k$ be a compression map, distinct from the dynamics $T_k$, that sends a level-$k$ system to one of those objects:

$$\mathfrak{T}_k(\mathcal{X}_k, T_k) \in \operatorname{Obj}(\mathcal{C}_{k+1}).$$

Self-reference at the top of this tower draws on two different results. Lawvere's fixed-point theorem (Lecture Notes in Mathematics 92, 1969) is a diagonal argument: if a map $A \to Y^A$ is point-surjective, every endomorphism of $Y$ has a fixed point. Solutions of $\mathcal{X} \simeq F(\mathcal{X})$ come from a different source, Lambek's lemma: an initial algebra or final coalgebra of $F$, when one exists, is a fixed point of $F$ up to isomorphism. Such fixed points exist only for suitable $F$; for the powerset functor there is no set $X$ with $X \cong \mathcal{P}(X)$, by the same Cantor argument used at the start of this essay. The claim that reality exhibits recursive closure $\mathcal{X} \simeq F(\mathcal{X})$ for some suitable $F$, so that the rules by which patterns compose are themselves instances of the same rules, is a conjecture.

## IV. The Program Ahead

For the mathematicians, physicists and architects of intelligence who wish to push perception closer to the continuum, this framework proposes four imperatives:

1. **Compute in the wave before digitizing.** Route physical signals through analog, optical or wave-based reservoirs so interference performs the first layer of invariant extraction at the speed of propagation. Delay analog-to-digital conversion until mostly topological and spectral invariants remain.
2. **Replace grid-to-grid learning with operator-to-operator learning.** Train models directly on function spaces and gauge-equivariant bundles, enforcing consistency across resolution changes and across physical modalities without linguistic supervision.
3. **Practice active observer tomography.** Vary coupling strength, basis, bandwidth and geometry, and discard everything that covaries with the probe until the observer-quotiented core is what remains.
4. **Build a periodic table of invariants, not nouns.** Organize knowledge by shared mathematical morphology (dispersion shears, broken-degeneracy multiplets, rank-collapse bifurcations, rational resonance lattices, causal commutation strata) as well as by discipline (astronomy, seismology, neuroscience, fluid dynamics).

A final paradox sits at the center of this endeavor, and it should be held openly. If perception were completely frictionless, pure resonance with no boundary between observer and field, there would be no distortion, but also no distinction, no memory and no knower. The finite cut that distorts the continuum is the same fold that makes awareness possible. We cannot step outside our finite frame to touch the uncountable directly. What we can do is stop mistaking the frame for the world, turn our lenses against one another to cancel their bias, and read the repeating grammar of transformations that shows through the cut.
