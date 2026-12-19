# Arithmetic places and the unit $\pi$

A study note with exact checks. It reads Levent Alpöge's post of 7 December 2026 and its Lean statements archive against the thesis in [`thesis/continuum.md`](../../thesis/continuum.md), and it tests three number systems built on $\pi$: $\pi$ as the unit, base $\pi$, and $\pi$ fixed in the denominator. A later section reads three more sources: OpenAI's manuscripts of 12 December on the same problems, a preprint on quantum gravity, and a Zenodo preprint on electromagnetism.

## Labels

| Label | Meaning |
|---|---|
| `known` | A published theorem, cited. Not proved here. |
| `claimed` | Stated by a source read here. Not reviewed, and not verified here. Where the source ships a Lean proof, the row says so. |
| `checked` | Recomputed by [`verify_places_pi_unit.py`](verify_places_pi_unit.py) in exact integer and fraction arithmetic. |
| `reading` | An interpretation offered here. It could be wrong without any theorem failing. |
| `not supported` | Tested here and found to give nothing new. |

## The archive

| | |
|---|---|
| Source | `https://alpo.ge/statements_only.tar.gz`, fetched 13 December 2026 |
| SHA-256 | `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796` |
| Size | 69,913 bytes compressed, 41 Lean files, 7,424 lines |

Each file imports Mathlib, defines `Statement : Prop`, and has one theorem: `theorem statement : Statement := sorry`. In Lean, `sorry` stands in for a missing proof. The archive therefore fixes what is claimed, with explicit constants, and proves none of it. The definition the post credits for the results is not in the archive, and item 6 of the post (absolute shtukas) has no file. The files were not compiled here, because the archive names no Mathlib version. They are not copied into this repository.

I read the short files in full and the long ones at the level of their final `Statement`. Press coverage says the same: [statements only, no proofs yet](https://xenospectrum.com/en/alpoge-abc-vojta-lean-statements/). The same coverage reports that the author's November proof of the Riemann hypothesis shipped as a full Lean proof and was [certified by the Lean and Mathlib communities](https://thenextweb.com/news/lean-mathlib-certify-riemann-hypothesis-proof-alpoge-claude). I did not check that proof.

| Post item | Files | One statement, in plain terms (`claimed`) |
|---|---|---|
| 1. abc, Szpiro | `AbcInequalityRationals`, `AbcInequalityFields`, `AbcInequalityRelative`, `SzpiroConjecture`, `SzpiroConjectureSharp`, `BogomolovMiyaokaYau` | For coprime $a + b = c$ and $\varepsilon = 1/(n+1)$: $c \le K \cdot \operatorname{rad}(abc)^{1+\varepsilon}$ with $K = 2^{2^{2^{12n+90}}}$. Here $\operatorname{rad}$ is the product of the distinct primes. |
| 2. Roth, subspace | `EffectiveRoth`, `EffectiveRidout`, `EffectiveSubspace` | For an algebraic number $\alpha$ of degree $d \ge 2$ with defining polynomial $f$: $\lvert \alpha - x/y \rvert > y^{-2-1/(n+1)}$ once $\log y \ge 2^{2^{64}(n+1)^6(\log_2(d(n+1))+2)^5}\,(1 + \log \lVert f \rVert_1)$. |
| 3. Mordell, Shafarevich | `EffectiveMordell`, `EffectiveMordellSharp`, `MordellPlaneCurves`, `SharpMordellConjecture`, `EffectiveFaltings`, `EffectiveFaltingsCosets`, `EffectiveShafarevich`, `ShafarevichVarieties`, `UniformMordellCount`, `UniformMordellCountSharp` | On a plane curve of genus at least 2 and degree at most $\delta$ over a number field of degree $d$, every rational point has height at most $(15\delta d)^{2\cdot 10^9 d}(1 + H + \log\lvert\mathrm{disc}\rvert) + (15\delta d)^{4\cdot 10^{16} d}$, where $H$ bounds the heights of the curve's coefficients. The number of points is bounded by a function of the genus plus $d$ alone. |
| 4. Vojta, Bombieri–Lang | `VojtaConjecture`, `BombieriLangConjecture`, `BombieriLangHeights`, `BombieriLangHypersurface`, `UniformBombieriLang`, `HeightConjecture`, `LangSilvermanConjecture` | On a variety of general type the rational points are not dense. |
| 5. Zilber–Pink | `ZilberPinkConjecture`, `ZilberPinkHeights` | Finiteness of optimal subvarieties, with height bounds. |
| 7. ERH, Artin, Dedekind | `ExtendedRiemannHypothesis`, `ArtinHolomorphy`, `DedekindConjecture` | For every number field, each zero of its zeta function with positive real part has real part $1/2$. |
| 8. Corollaries | `SkolemProblem`, `SkolemPositivity`, `ErdosSzemeredi`, `FueterPolyaConjecture`, `FueterPolyaExplicit`, `PolynomialValues`, `FourTermEquation`, `ClassGroupsAndFields`, `TorsionConjecture`, `SerreUniformityQuestion` | A computable bound on the first zero of an integer linear recurrence. |

## Later sources

| Source | What it is | State of verification |
|---|---|---|
| [openai/math](https://github.com/openai/math/blob/main/history.md#december-12-2026), commit `0a7d702b`, entry of 12 December 2026 | Twelve manuscripts by an unnamed internal OpenAI model. They cover abc with an explicit bound, Vojta's inequality, Zilber–Pink, the extended Riemann hypothesis, Schanuel's conjecture, and the independence of $\pi$ and the odd zeta values. | The repository calls its contents "raw research data" at "different stages of verification". Its Lean library has 210,925 files and 37.7 million lines, and its catalogue lists these results as formalized. A text search finds no `sorry` term and no `axiom` declaration in the library. I did not build it. |
| [arXiv:2611.34924v4](https://arxiv.org/abs/2611.34924), V. Chandrasekaran, "An algebraic quantization of gravity from the null cone" | A 115-page proposal to quantize general relativity on intersecting light cones. | A physics preprint, not peer reviewed. Its acknowledgements say several calculations and proofs were developed with GPT-6 Astra. |
| [Zenodo 24616012](https://doi.org/10.5281/zenodo.24616012), anonymous, "The Intrinsic Geometry of Electromagnetism is the Poincaré Homology Sphere" | A Maxwell field on a quotient of the 3-sphere, and a table that matches particle masses. | Not reviewed. The Maxwell field reads as correct. The mass table is `not supported` (check I). |

### Two routes to the same theorems

| | Alpöge archive | OpenAI repository |
|---|---|---|
| abc over the rationals, $\varepsilon = 1/(n+1)$ | $c \le 2^{2^{2^{12n+90}}} \operatorname{rad}(abc)^{1+\varepsilon}$ | $c \le \max\{\mathrm{tow}_6(10^{15}(n+2)),\ \operatorname{rad}(abc)^{1+\varepsilon}\}$, where $\mathrm{tow}_6(t)$ is $t$ with the map $t \mapsto 2^t$ applied six times |
| Proofs | not public | manuscripts public, Lean library in the repository |
| The new object | not public | invariants of tensors, compared across places |
| A bound on the number of rational points of a curve from its genus and field alone | claimed (`UniformMordellCount`) | the Lean notes say this is not obtained |
| Schanuel's conjecture, odd zeta values | not in the archive | claimed |

Both bounds for abc are `claimed`. They do not conflict. Each constant is at least $2^{2^{2^{90}}}$, far above every triple that has been computed, so known triples cannot test either one.

The OpenAI manuscripts make their new object public. A *tensor* is an array of numbers with several indices, and each index sits at a site. A *spectral point* is a number assigned to every tensor that cannot increase when a linear map is applied at one site, that adds under direct sums and that multiplies under tensor products. Strassen (1988) proved that these numbers together decide when many copies of one tensor can be turned into many copies of another (`known`).

- `claimed` (OpenAI, 24 November): the sites can be placed in Euclidean space so that the price of sharing one bit between two sites, the logarithm of a spectral point, equals their distance. For several sites the price is the mean width of their convex hull.
- `claimed` (OpenAI, 12 December, "Adelic comparison for tensors and Hodge filtrations"): over a number field these prices can be measured at every place. Each local value is at most one global value plus $\lambda$ times the logarithm of the local size, and the total slack is at most $\lambda$ times the height. The manuscript presents this as an extension of the product formula, and asks what can play the part of the determinant when a tensor has more than two indices.

`reading`:

- The first version of this note asked two questions of any new definition: does it treat all places alike, and does it give the integers a derivative. For the OpenAI route the first answer is yes. The second is no. The new object generalizes the determinant and the rank, and my guess about a derivative does not describe it. Alpöge's definition is still unpublished.
- Section I.3 of the thesis treats changes of observation as a monoid, because some of them lose information. Spectral points are the invariants of exactly such a monoid: local linear maps, invertible or not. Strassen's theorem is a worked case in which the invariants over every allowed probe determine the object.
- Section II.4 holds as a conjecture that space is the shape of correlation. In the November manuscript distance is defined as the price of a shared bit. That is a claimed theorem of algebra with no physics in it.

### Gravity from the null cone

`claimed` by the preprint: general relativity in four dimensions can be quantized on the boundary of a *causal diamond*, the region between a future light cone and a past light cone. With Newton's constant and Planck's constant both finite, a diamond of bounded size has a finite-dimensional space of states, and the area of the surface where the cones meet takes discrete values. The argument for finiteness uses invariance under changes of coordinates, together with the focusing of light rays by gravity.

`reading`, by thesis section:

- I.1: the theory is built from regions and their overlaps. Amplitudes for a large region come from gluing smaller ones and summing over the states on the shared boundary.
- I.2: the clock is part of the system. The paper defines a "gravitational clock" read where two light cones meet, and says that clocks and reference frames "belong to the same quantum system as spacetime itself".
- I.3: the observer's frame is kept as a degree of freedom, and invariance is required of the system and frame together. The thesis says to discard what covaries with the probe. This is a second option: include the probe and describe the pair. Earlier work in this line showed that adding an observer's clock gives a well-defined entropy (`known`: Witten 2022; Chandrasekaran, Longo, Penington and Witten 2023).
- II.4: a connected slice of space is represented as an entangled state on two disconnected pieces (Section 5.7 of the preprint).
- The discreteness here is an output. The starting point is a continuum theory, and the finite count of states follows from an invariance. That agrees with the second point of evidence against the hypothesis below.

### The Zenodo table

The preprint gives a field on the 3-sphere divided by the binary icosahedral group, a group of 120 unit quaternions, and sets an energy scale $E_* = 120\, m_e c^2/(\alpha\pi^2) \approx 851.405$ MeV. The $\pi^2$ comes from the volume of the 3-sphere, $2\pi^2 R^3$.

- `reading`: the field solves Maxwell's equations. The proof uses only that the frame is invariant under left multiplication, so it works for the quotient by any finite group of unit quaternions, with 120 replaced by the size of that group. Maxwell's equations do not select the icosahedral group or the number 120.
- The table reads $E(x) = E_*(1 + 1/x)$ and lists, for chosen inputs $x$, the nearest measured particle mass. Any energy can be reached by some $x$. The inputs are picked after the fact: $x = -1 - 4/(675\pi^2)$ for the electron, $x = \pi^2$ for the proton.
- `checked` (check I): the electron mass is an input to $E_*$. The electron row returns that input times a fixed factor between 0.99979 and 0.99980.
- `checked` (check I): the electron row misses the measured electron mass by more than 647,000 standard errors and the proton row by more than 2,075,000.
- `checked` (check I): of 190 arbitrary target energies between 0.2 MeV and 171 GeV, 188 are matched at least as well as the electron row by an input of the same form with integers up to 1,000. 178 are matched ten times better. With no free integers, none of the 190 is matched. A second program that tries every pair of integers up to 1,000 gives the same three counts.

`not supported`. A match of this quality carries no information.

The space itself does belong to Section II.2 of the thesis. The 3-sphere divided by this group equals $SO(3)/I$, the space of all orientations of an icosahedron (`known`). In the thesis's notation it is $G/H$ for rotational symmetry broken to icosahedral symmetry, and its fundamental group, with 120 elements, classifies the line defects of such a medium (`known`; Mermin 1979).

## Ties to the thesis

### Section I.1, points replaced by relations

`MordellPlaneCurves.lean` never treats a curve as a set of points. A curve is a field $\Omega$ of functions. `Place Ω` is the set of valuations on that field, where a valuation is a consistent way to measure how strongly a function vanishes. `Genus` is defined by counting the functions with bounded poles. Points are derived from the relations. This description of a curve is `known` (Dedekind and Weber, 1882). The thesis asks for exactly this replacement, and this branch of mathematics has used it for 140 years.

### Section I.3, the observer quotient is the height

A *place* of the rational numbers is a way to measure the size of a number. There is the ordinary absolute value, called the real place. For each prime $p$ there is the $p$-adic absolute value $\lvert x \rvert_p = p^{-v}$, where $p^v$ is the power of $p$ dividing $x$. A number is $p$-adically small when a high power of $p$ divides it. Up to equivalence there are no other places (`known`, Ostrowski 1916).

The *product formula* says that for every nonzero rational $x$ the sizes at all places multiply to 1 (`known`; `checked` on 7,200 rationals, check A).

The *height* of a point with coordinates $(x_0 : \dots : x_n)$ is the product, over all places, of the largest coordinate at that place. Rescaling the coordinates is a change of probe. In 24 trials (`checked`, check A):

| Reading | Trials in which it changed under rescaling |
|---|---|
| Real place alone | 24 of 24 |
| All places except the prime 2 | 16 of 24 |
| All places | 0 of 24 |

`reading`: in the thesis's notation, $G_{\mathrm{obs}}$ is the group of rescalings, each single place is a probe-dependent readout, and the height is $F^{\mathrm{inv}}$. No single place gives an invariant. The thesis ends by asking us to "turn our lenses against one another to cancel their bias". For rational numbers the product formula does that exactly.

Every inequality in the archive is written in invariants of this kind: heights, discriminants, conductors, genus. `SzpiroConjecture.lean` states its bound for a `IsGloballyMinimal` equation of the curve, which removes the choice of equation the same way.

### abc as a bound between two readings

`AbcInequalityFields.lean` bounds the height of $x$ by $(1+\varepsilon)$ times the sum of the *logarithmic radical* of $x$ and a discriminant term, plus a constant. The height counts every place with its full weight. The radical counts each prime once, however high the power dividing $x$ or $x - 1$. `reading`: abc says that the full reading cannot exceed the once-per-prime reading by more than a factor $1+\varepsilon$. It limits how far two nets can disagree about the same object.

### Section III, discrete scale invariance and zeros on a line

The thesis gives complex exponents $s_n = \beta + 2\pi i n / \ln\lambda$ for a system invariant under scaling by $\lambda$. Zeta functions of curves over finite fields are an exact case.

Take an elliptic curve over the field with $p$ elements and let $t = p + 1 - \#\{\text{points}\}$. Its zeta function has numerator $1 - tT + pT^2$ with $T = p^{-s}$. When $t^2 < 4p$ the two roots are complex conjugates with $\lvert T \rvert^2 = 1/p$. In the variable $s$ the zeros then sit on the line $\operatorname{Re} s = 1/2$ and repeat with period $2\pi i/\ln p$. That is the thesis's lattice with $\lambda = p$ and $\beta = 1/2$, shifted along the line.

- `known`: $t^2 < 4p$ always holds (Hasse, 1936). Every integer $t$ with $t^2 < 4p$ occurs (Deuring, 1941).
- `checked` (check D): all 19,968 nonsingular equations $y^2 = x^3 + ax + b$ over the primes from 5 to 61 satisfy $t^2 < 4p$, and every allowed $t$ occurs for each prime.

The scale step exists because the map $x \mapsto x^p$, called Frobenius, acts on the curve. Stepanov (1969) proved bounds of this kind by elementary means for hyperelliptic curves, and Bombieri (1974) extended the method to all curves. The post says its second proof of the Riemann hypothesis is "also via stepanov". The integers have no Frobenius in the classical theory, and the zeros of their zeta function do not repeat. Geometry over a hypothetical "field with one element" is the standing attempt to supply the missing structure. Item 6 of the post, absolute shtukas, belongs to that line of work. What the post's definition is, I do not know.

`claimed` (OpenAI, Lean statement `ComplexLogarithms`): $\pi$ and the logarithms $\ln 2, \ln 3, \ln 5, \dots$ of all primes satisfy no polynomial relation. The zeros at the prime $p$ are spaced $2\pi/\ln p$ apart. That two primes never share a spacing is `known` and elementary. The claim says more: no algebraic identity of any kind links the spacings at different primes.

`reading`: in the thesis's terms, the search is for the scale symmetry of the integers.

### Section II.4, duality

The integers and the circle are dual to each other: the characters of the circle $\mathbb{R}/\mathbb{Z}$ are $x \mapsto e^{2\pi i n x}$, one for each integer $n$ (`known`, Pontryagin duality). Poisson summation states that $\sum_n f(n) = \sum_n \hat f(n)$. Applied to the Gaussian $e^{-\pi x^2}$, which is its own Fourier transform, it gives Riemann's symmetry $\xi(s) = \xi(1-s)$ for $\xi(s) = \pi^{-s/2}\,\Gamma(s/2)\,\zeta(s)$ (`known`, Riemann 1859; Tate 1950 for the reading by places). The line $\operatorname{Re} s = 1/2$ in `ExtendedRiemannHypothesis.lean` is the fixed line of $s \mapsto 1-s$.

The discrete and the continuous are dual here, and neither one is the artifact of the other. $\pi$ enters as the constant that makes the Gaussian self-dual, which makes it the normalizing constant of the real place.

### Section I.2, modular flow

Bost and Connes (1995) built a quantum statistical system whose partition function is the Riemann zeta function $\zeta(\beta)$. Its equilibrium states, in the KMS sense the thesis already uses, are permuted at low temperature by the symmetry group of the roots of unity (`known`). This is a published bridge from the thesis's Tomita–Takesaki section to zeta functions.

### Existing packages

- [`packages/pi-packing-covering-dichotomy`](../../packages/pi-packing-covering-dichotomy/README.md) asks when an angle $\theta$ has $\theta/\pi$ rational. A nonzero algebraic number has height zero exactly when it is a root of unity, that is $e^{i\theta}$ with $\theta/\pi$ rational (`known`, Kronecker 1857). So the package's rational-angle class is the height-zero set. `LangSilvermanConjecture.lean` (`HeightGap`) claims the quantitative version on abelian varieties: every point of infinite order has canonical height at least $1/B$.
- [`packages/schur-steklov-galois`](../../packages/schur-steklov-galois/README.md) has the odd-Basel value $\pi^2/8$. That number is $\zeta(2) = \pi^2/6$ with the factor belonging to the prime 2 removed: $(1 - 2^{-2}) \cdot \tfrac{1}{6} = \tfrac{1}{8}$ (`checked`, check E).

## Three number systems on $\pi$

### 1. $\pi$ as the unit

The numbers $n\pi$ add exactly as the integers do. The map $n \mapsto n\pi$ is a relabelling, and addition alone cannot tell the two systems apart (`known`).

Multiplication leaves the system: $\pi \cdot \pi = \pi^2$. Closing it under multiplication gives every polynomial in $\pi$ with integer coefficients. Since $\pi$ is transcendental (`known`, Lindemann 1882), two different polynomials never give the same number. The closed system is therefore a copy of $\mathbb{Z}[x]$, the polynomials in a free variable. Any transcendental number would give the same result.

In $\mathbb{Z}[x]$ the abc statement is a theorem with a short proof. For coprime polynomials with $a + b = c$, not all constant, the largest degree is at most the number of distinct roots of $abc$, minus 1 (`known`, Stothers 1981, Mason 1984). The proof differentiates.

| | Result (`checked`, check B) |
|---|---|
| Polynomial triples, degree at most 3, coefficients in $[-2, 2]$ | 178,872 checked, 0 violations, 274 with equality |
| Coprime integer triples with $\operatorname{rad}(abc) < c$ | 6 below $10^2$, 31 below $10^3$, 120 below $10^4$ |
| Best integer triple below $10^4$ | $1 + 4374 = 4375$, radical 210 |
| Reyssat's triple $2 + 3^{10}\cdot 109 = 23^5$ | radical 15,042; $\log c/\log\operatorname{rad}$ between 1.62 and 1.63 |

The identity $x + 1 = (x+1)$ meets the polynomial bound with equality. At $x = 8$ it reads $1 + 8 = 9$, with radical 6, below 9. The polynomial $x$ has one simple root. The integer $8 = 2^3$ is a cube. Substituting a number for $x$ destroys the derivative, and with it the proof.

`claimed` (OpenAI, Lean statements `AlgebraicIndependenceEPi` and `PiPolynomialApproximation`): $e$ and $\pi$ satisfy no polynomial relation together, so the system generated by both is a copy of the polynomials in two free variables. For integer polynomials $P$ of degree at most $d$ with coefficients up to $H$, the smallest nonzero $\lvert P(\pi)\rvert$ is $H^{-d+o(1)}$. In words, the copy of $\mathbb{Z}[x]$ made from $\pi$ is spread through the real line as evenly as a generic number would spread it.

`reading`: making $\pi$ the unit turns integers into polynomials, and polynomials are the easy case. The hard direction is the reverse one: an operation on the integers themselves that does the work of $d/dx$. A definition that unlocks abc has to supply something of that kind.

The unit $\pi$ also has a physical meaning (`known`). The numbers $n\pi$ are the zeros of the sine function and the vibration frequencies of a string of length 1. In that unit the integers are the spectrum of the simplest vibrating continuum.

### 2. Base $\pi$

Writing numbers in a non-integer base is `known` (Rényi 1957, Parry 1960). In base $\pi$ the digits are 0 to 3 and $\pi$ itself is written `10`. The first 30 digits after the point, each certified by interval arithmetic (`checked`, check C):

| Number | Base $\pi$ |
|---|---|
| 1, 2, 3 | `1`, `2`, `3` |
| 4 | `10.220122021121110301000010110010…` |
| 7 | `20.202112002100000030020121222100…` |
| 10 | `100.010221222211211220011112102012…` |
| 1, a second name | `0.301102111002022113000102000210…` |

- No integer from 4 upward has a finite or repeating expansion, because that would make $\pi$ algebraic (`known`). So `2 + 2` has no finite answer.
- Names are not unique. The number 1 is `1`, and it is also the infinite string in the last row (`checked` to within $\pi^{-30}$).
- The valid digit strings cannot be recognised by a finite automaton, because the expansion of 1 does not repeat (`known`, Parry 1960; Bertrand-Mathis 1986).

`not supported` as a better number system. Base $\pi$ names the same real numbers as base 10. It makes circles short and counting infinite, and it reaches no number that base 10 misses.

It does work as an instrument for Section I.3. Digit strings are artifacts of the probe. Even whether a number's digits look random depends on the base (`known`, Schmidt 1960). The expansion that needs no base is the continued fraction: $\pi = [3; 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, \dots]$, and the error of $355/113$ lies between $1/(294\cdot 113^2)$ and $1/(292\cdot 113^2)$ (`checked`, check F). `EffectiveRoth.lean` is a statement about this base-free kind of approximation. It applies to algebraic numbers, and $\pi$ is not one.

`claimed` (OpenAI, family 017 of September 2026, Lean statement `PiExponent`): $\pi$ obeys the same bound. For every $\nu > 2$, $\lvert \pi - p/q \rvert \ge q^{-\nu}$ for all large $q$. The best published result before this was an exponent of about 7.1 (Zeilberger and Zudilin, 2020). `checked` (check H): 150 terms of the continued fraction of $\pi$ give 148 rational approximations with denominator above 1. The worst is $22/7$, with exponent below 3.46. For the 114 convergents with denominator above $10^{20}$ the exponent stays below 2.06. The data agree with the claim and cannot prove it.

### 3. $\pi$ fixed in the denominator

As a bare system, the numbers $a/\pi$ are again a relabelled copy of the integers under addition. Closing under multiplication gives polynomials in $1/\pi$. Allowing both $\pi$ and $1/\pi$ gives a system graded by the power of $\pi$.

The idea has content when the power of $\pi$ is matched to the object (`known` unless marked):

- $\zeta(2k)/\pi^{2k}$ is rational (Euler): $\tfrac16, \tfrac1{90}, \tfrac1{945}, \tfrac1{9450}, \tfrac1{93555}, \tfrac{691}{638512875}$ for $2k = 2, \dots, 12$. `checked` (check E) from Bernoulli numbers, with a certified enclosure of the series for $2k = 2, 4, 6$.
- Riemann's $\xi(s)$ divides $\zeta(s)$ by $\pi^{s/2}$, with a gamma factor. Only then is the symmetry $s \mapsto 1-s$ visible.
- The number of zeta zeros up to height $T$ is about $\frac{T}{2\pi}\log\frac{T}{2\pi e}$. The natural unit of height is $2\pi$.
- A string of length 1 has about $\omega/\pi$ modes below frequency $\omega$ (Weyl's law in one dimension).
- Deligne's conjecture (1979) says that special values of L-functions, divided by the right period, are rational. The power of $\pi$ in the period is the weight.

The odd values $\zeta(3), \zeta(5), \dots$ are the test of the idea. `claimed` (OpenAI, Lean statements `HoffmanBasis` and `ZagierMZV`): $\pi, \zeta(3), \zeta(5), \dots$ satisfy no polynomial relation at all. No power of $\pi$ in the denominator makes an odd zeta value rational, and each odd value is a new independent unit. The same manuscript claims Zagier's formula for the *multiple zeta values*, the numbers obtained from nested sums of the same kind. Graded by weight, where $\pi^2$ has weight 2, the space of weight $w$ has dimension equal to the coefficient of $t^w$ in $1/(1 - t^2 - t^3)$. That the dimension is at most this is `known` (Terasoma 2002; Brown 2012). `checked` (check G): the series gives $1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12$ for weights 0 to 12 and matches the count of words in the letters 2 and 3 up to weight 30. In weight 12 there are 1,024 nested sums and the dimension is 12.

`reading`: dividing by the right power of $\pi$ puts the real place on the same footing as the primes. Of the three systems this is the one mathematics already uses, and the one worth building on.

## The hypothesis about senses and discreteness

The hypothesis is that our numbers are limited by sensory intake and by a compulsion to make quantities discrete.

Evidence for:

1. Size by magnitude is one place among infinitely many. Magnitude has been in use since Greek geometry. The $p$-adic places were found in 1897 (Hensel). If the senses biased mathematics, the bias was toward the real continuum, since magnitude is what the senses report.
2. Base 10, coordinates, and points as primitives are human choices. The mathematics in the archive is written in quantities that do not depend on them.
3. The post credits a definition for its results (`claimed`). That matches the thesis's claim that the net limits what is seen.

Evidence against:

1. The integers are forced. Any system with addition, multiplication, 0 and 1 receives exactly one structure-preserving map from $\mathbb{Z}$ (`known`). No sense organ is involved in that.
2. Invariants of continuous things are integers: the genus, the winding numbers $\pi_k$ of Section II.2, the Betti numbers behind Section I.4. A quantity that cannot change under continuous deformation can only jump. In the thesis's own terms the integers are the invariant, and the net is something else. Faltings's theorem (1983) is the sharpest case: an integer read off the continuous shape of a curve, its genus, decides whether the rational points are finite. The archive claims effective bounds for that theorem.
3. The $p$-adic integers are uncountable and complete, like the real line, and totally disconnected, like a set of digits (`known`). The count of names against the count of points, used in the thesis's second paragraph, does not separate the discrete from the continuous.
4. If the post's claims hold, the limit that moved was the search for a definition and the length of the proofs. That limit is human bandwidth. The work was done in finite strings checked by a kernel, about the integers. The later sources point the same way. The OpenAI repository holds 37.7 million lines of Lean, and the gravity preprint reports about 400 million tokens of model use.
5. In the gravity preprint the finite number of states is derived from a continuum theory by an invariance (`claimed`). Discreteness appears there as a result.

`reading`: "discrete" covers three different things. Notation (digits, base, grids) is a human choice, and the thesis is right to quotient it out. Integer invariants of continuous objects are forced. The ring $\mathbb{Z}$ is forced, and the post's line about "finally being able to meet the integers" treats it as the deep object. The hypothesis holds for the first and fails for the other two.

## Proposed changes to the thesis (not applied)

1. Second paragraph: say that the rational numbers have one continuum per place, and that the real one is the continuum the senses favour.
2. Section I.3: add the height as a worked example of $F^{\mathrm{inv}}$.
3. Section III: add zeta functions of curves over finite fields as an exact case of $s_n$, with the integers as the open case.
4. Section I.4 or III: state that integer invariants are what invariance under deformation produces.
5. Section I.3: name the second way to handle the probe, which is to keep it as part of the system. Cite the observer's clock (Witten 2022) as `known` and the null cone preprint as `claimed`.
6. Section II.4: add Strassen's spectrum as a `known` case in which invariants under lossy local maps determine the object, and the Euclidean pricing of shared bits as a `claimed` case of distance defined from correlation.

## What would change this note

The proofs and the definition behind the Alpöge archive, once public. Two questions to ask of the definition: does it treat all places alike, and does it give the integers an operation that plays the part of a derivative or a Frobenius map. The OpenAI route answers yes to the first and no to the second (see "Two routes to the same theorems").

A build of the OpenAI Lean library for families 382 to 384 and 017, and review by number theorists of both sets of statements. The `claimed` rows should then be regraded.

## Reproduce

```bash
cd studies/arithmetic-places-and-pi-unit
python3 -I -B verify_places_pi_unit.py          # 10 PASS lines, exit code 0, about 5 seconds
python3 -I -B verify_places_pi_unit.py --json   # the computed figures
python3 -I -B oracle_independent.py            # 3 PASS lines: checks A, D and I by a second route
python3 -I -B test_places_pi_unit.py            # prints nothing on success, exit code 0
```

[`oracle_independent.py`](oracle_independent.py) imports nothing from the verifier. It recomputes checks A, D and I by other methods and compares the results with `figures.json`: heights by clearing denominators, point counts by a sweep that solves for the constant term, and $\pi$ from the Bailey–Borwein–Plouffe series. Its own figures are in [`oracle_figures.json`](oracle_figures.json).

[`figures.json`](figures.json) is the output of the `--json` run. The workflow [`verify-arithmetic-places-and-pi-unit.yml`](../../.github/workflows/verify-arithmetic-places-and-pi-unit.yml) runs all of this on Python 3.11, 3.12 and 3.13 and fails if a figure changes.

[`NOTES.md`](NOTES.md) records how the sources were fetched and read, the methods, the mistakes, and the open tasks.

## Scope

- Standard library only. Integers and `fractions.Fraction` throughout, no floats. $\pi$ is enclosed to within $10^{-80}$ by Machin's formula, and the test suite repeats the digit checks with Størmer's formula.
- The checks cover finite boxes. They illustrate the cited theorems and do not prove them.
- The CI workflow scans the three Python files for floats and bare asserts and compares the computed figures with `figures.json` and `oracle_figures.json`. Checks A, D and I have a second route in separate code, and the tests compare check D between the two routes one curve at a time. Checks C and F have a second formula for $\pi$ only. Checks B, E, G and H have controls and no second route. The study has no tamper-refusal suite, unlike some other studies here.
- The post is quoted as it was given to this session. I did not read it on X.
- The OpenAI manuscripts were read at the level of abstracts, introductions and Lean statements. The gravity preprint was read in its abstract, introduction, Sections 2, 5.4 and 7, and acknowledgements. Their arguments were not checked.
- Check I uses the electron and proton masses and the fine-structure constant from CODATA 2022.

## References

- Bertrand-Mathis, A. (1986). Développement en base $\theta$. Bull. Soc. Math. France 114, 271–323.
- Brown, F. (2012). Mixed Tate motives over $\mathbb{Z}$. Ann. of Math. 175, 949–976.
- Bombieri, E. (1974). Counting points on curves over finite fields (d'après S. A. Stepanov). Séminaire Bourbaki 430.
- Bost, J.-B., Connes, A. (1995). Hecke algebras, type III factors and phase transitions with spontaneous symmetry breaking in number theory. Selecta Math. 1, 411–457.
- Chandrasekaran, V., Longo, R., Penington, G., Witten, E. (2023). An algebra of observables for de Sitter space. JHEP 02, 082.
- Dedekind, R., Weber, H. (1882). Theorie der algebraischen Functionen einer Veränderlichen. J. reine angew. Math. 92, 181–290.
- Deligne, P. (1979). Valeurs de fonctions L et périodes d'intégrales. Proc. Symp. Pure Math. 33, part 2, 313–346.
- Deuring, M. (1941). Die Typen der Multiplikatorenringe elliptischer Funktionenkörper. Abh. Math. Sem. Hamburg 14, 197–272.
- Faltings, G. (1983). Endlichkeitssätze für abelsche Varietäten über Zahlkörpern. Invent. Math. 73, 349–366.
- Hasse, H. (1936). Zur Theorie der abstrakten elliptischen Funktionenkörper I–III. J. reine angew. Math. 175.
- Kronecker, L. (1857). Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten. J. reine angew. Math. 53, 173–175.
- Lindemann, F. (1882). Über die Zahl $\pi$. Math. Ann. 20, 213–225.
- Mason, R. C. (1984). Diophantine Equations over Function Fields. LMS Lecture Note Series 96.
- Mermin, N. D. (1979). The topological theory of defects in ordered media. Rev. Mod. Phys. 51, 591–648.
- Ostrowski, A. (1916). Über einige Lösungen der Funktionalgleichung $\varphi(x)\varphi(y) = \varphi(xy)$. Acta Math. 41, 271–284.
- Parry, W. (1960). On the $\beta$-expansions of real numbers. Acta Math. Acad. Sci. Hungar. 11, 401–416.
- Rényi, A. (1957). Representations for real numbers and their ergodic properties. Acta Math. Acad. Sci. Hungar. 8, 477–493.
- Schmidt, W. M. (1960). On normal numbers. Pacific J. Math. 10, 661–672.
- Stepanov, S. A. (1969). On the number of points of a hyperelliptic curve over a finite prime field. Izv. Akad. Nauk SSSR Ser. Mat. 33, 1171–1181.
- Stothers, W. W. (1981). Polynomial identities and Hauptmoduln. Quart. J. Math. Oxford 32, 349–370.
- Strassen, V. (1988). The asymptotic spectrum of tensors. J. reine angew. Math. 384, 102–152.
- Tate, J. (1950). Fourier analysis in number fields and Hecke's zeta-functions. Thesis, Princeton.
- Terasoma, T. (2002). Mixed Tate motives and multiple zeta values. Invent. Math. 149, 339–369.
- Witten, E. (2022). Gravity and the crossed product. JHEP 10, 008.
- Zeilberger, D., Zudilin, W. (2020). The irrationality measure of $\pi$ is at most 7.103205334137…. Moscow J. Comb. Number Theory 9, 407–419.
