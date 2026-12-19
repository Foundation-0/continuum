# After the proofs: a derivative for the integers, and a distance that is not a tree

A reading note, 19 December 2026. AI-assisted. One review, on the pull request
that added it, found seven errors in the first version; they are corrected in
place and each correction says what stood there before. Nothing beyond that
review has checked it. It follows [Arithmetic places and the unit π](../arithmetic-places-and-pi-unit/README.md)
and uses its labels.

That study ended with two questions to ask of the definition behind the
December proofs, "once public": does it treat all places alike, and does it
give the integers an operation that plays the part of a derivative or a
Frobenius map. A readable rewrite of the proofs is now public. This note reads
its outline and the heads of its main files against the thesis, regrades the
rows that have changed, and lists what the thesis can now be tested on.

The mathematics that follows from the proofs (targets, strategies, worked
corollaries) is in the math0 study `post-abc-frontier-atlas`. This note is only
about the thesis.

## Labels

`known`, `claimed`, `checked`, `reading` and `not supported` as in the earlier
study. One addition: `proved upstream` marks a statement that the readable
rewrite proves in Lean from the three standard axioms. I did not build it. Its
authors state that no person has read the proof in full and that its
hand-written definitions are not proved to agree with the textbook ones.

## Source

| | |
|---|---|
| Rewrite | `github.com/lsernau/abc-lean`, commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, Lean 4.36.0, Apache-2.0 |
| Read here | the README's overview and the opening comments of `Seed/Main`, `Model/Geodesic/Main`, `Model/Adelic/Main`, `ModP/SpectralMeasure/Main`, `Zeta/CastelnuovoSeveri`, `WittVanishing/Main`, `Vojta/Derivations/Main`, `Vojta/ShortBasis/Main`; the docstring of `HasNonTreeFunctional` and the statement of `apply_sum_le` in `Seed/Tensor/Functional.lean`; the statements in `Theorems/Abc.lean` |
| Not read | the proofs themselves |

Opening comments are not checked by Lean. Every sentence below that describes
the proof is a report of what those comments say.

## The two questions, answered

The rewrite's own summary, in full: "Over function fields, abc, Roth and, for
curves, Vojta start from derivatives and the product formula. Here Witt
coordinates at one large prime act as derivatives, and a height like Arakelov's
on a space of filtrations that read p-adic digits supplies the product formula.
For Riemann the same height bounds sums over primes, by an inequality like
Castelnuovo–Severi's in Weil's proof for curves. The space is not constructed
explicitly: it exists by a diagonal argument on planar tensor networks, duality
and ultralimits."

| Question | Earlier grade | Now |
|---|---|---|
| Are all places treated alike? | OpenAI route: yes. Alpöge route: unpublished. | Yes, with one asymmetry. The adelic model has lattices at every prime and a height on subspaces. It is given no archimedean norm; Hadamard's inequality for integer matrices stands in for one (`Model/Adelic/Main`). |
| Do the integers get a derivative? | OpenAI route: no. Alpöge route: unpublished. | Yes. A number field has no nonzero derivation, and the proof builds substitutes: vectors whose entries imitate the derivatives of the coordinates of a point and obey the sum and product rules only on relations of bounded size (`Vojta/Derivations/Main`). For `x = (t, 1 − t)` this is "a substitute for the `t′` of Mason's proof". They come from Witt coordinates modulo one large prime. The file says they are not the p-derivations of Buium. |
| A Frobenius for the integers? | Missing in the classical theory. | Not supplied as a map. What is supplied is the inequality that Frobenius gives over a finite field: a Castelnuovo–Severi inequality for sums over primes with a given Frobenius element in a Galois group (`Zeta/CastelnuovoSeveri`), set against `D·D ≤ 2 d₁ d₂` in Weil's proof. |

The earlier study wrote: "Substituting a number for `x` destroys the
derivative, and with it the proof" and "A definition that unlocks abc has to
supply something of that kind." `reading`: that guess was right about the
function and wrong about the form. The derivative that came back is not an
operation on the ring. It is attached to one point at a time, exists only up to
a size bound, and is found by a counting argument, not written down.

## Three things the proof does that the thesis talks about

### 1. Distance is the price of a wire, and the first theorem is that the price is not a tree

`proved upstream` (`Seed/Main`, as its comment states it). A tensor has its
index positions at points. A *functional* assigns a nonnegative number to each
tensor, is multiplicative under Kronecker products, and cannot increase under
asymptotic restriction. On the `m × m` identity matrix with one index at `p`
and one at `q` (a *wire*) it takes the value `m^d(p,q)`, and `d` is a
pseudometric. The theorem: for some functional on four points,

    d(0,2) + d(1,3) > max( d(0,1) + d(2,3), d(0,3) + d(1,2) ).

In a tree the two largest of these three sums are equal, so no tree has this
metric. The rank of a matrix across a cut of the points gives a tree with one
edge. The next step magnifies the non-tree metric to a norm on the plane with
`ν(t, 1) = 1 + t² + o(t²)`, and the `t²` becomes the exponent of the Gaussians
used in the rest of the proof.

`reading`, against Section II.4 (space as the shape of correlation):

- Here distance is defined as the exchange rate of shared rank between two
  sites. That is the II.4 conjecture, as a definition inside a proof.
- The seed of the whole argument is that this distance is not hierarchical. A
  tree metric is what a pure hierarchy of cuts produces. Everything that
  follows (a plane, a quadratic form, Gaussians, a height, a product formula)
  is grown from the failure of the four-point condition. In the thesis's
  vocabulary: the continuum enters the proof at the point where nested
  coarse-graining stops being enough.
- The quadratic term is not assumed. It is the second-order shape of the norm
  near a direction, and it is where the Gaussian comes from. Section II.1
  describes scale flow driving systems to a common fixed point; here the
  Gaussian is the local shape of a price.

`checked` by hand, as a picture and not as an instance of the theorem: four
unit resistors in a square. Effective resistance between neighbours is
`1·3/(1+3) = 3/4`, between opposite corners `2·2/(2+2) = 1`. The diagonal sum is
`2`; both side sums are `3/2`. Resistance distance on a cycle breaks the
four-point condition in the same direction, and on a tree it never does
(`known`: on a tree it is the path metric). In this repository the tree side
is [Brownian taps](../brownian-tap-schur-tripod/README.md), whose networks are
a grounded chain and a tripod. The
[Thomson study](../thomson-schur-resistance-gram/README.md) is on the other
side: its five verified networks (Wheatstone bridge, `K₄`, 5-vertex wheel,
triangular prism, two-shell ladder) all contain cycles, and only its weighted
star is a tree. Resistance is not a functional in the proof's sense, so this
is an analogy to test, not a case.

Why a simpler example does not do (`proved upstream`; the argument is in the
docstring of `HasNonTreeFunctional` in `Seed/Tensor/Functional.lean`). The
rank across one cut gives distance `1` across the cut and `0` otherwise, a
tree with one edge. The product of the ranks across the two crossing cuts
`{0,1}|{2,3}` and `{0,3}|{1,2}` of a square would give sides `1` and diagonals
`2`, which breaks the four-point condition. It is not a functional. Put
`m × m` identity matrices on the sides `01` and `12`. Their ranks across the
two cuts are `1, m` and `m, 1`, so each has product `m`. Their entrywise sum
has both ranks at least `m − 1`, so its product is at least `(m − 1)²`. A
functional's value on a sum of two tensors, each of value at most `b`, is at
most `b` times its value on the unit tensor with two indices (`apply_sum_le`),
here `4m`, and `(m − 1)² > 4m` once `m ≥ 6`. So the content of the theorem is
in what a functional must respect: any single cut is a tree, the obvious way
to combine two cuts fails the bound on sums, and something that passes every
bound and is still not a tree has to be found another way. An earlier version
of this note said this point could not be settled from the comment. It is
settled in the source, a few lines from the statement.

### 2. The object is known only through every admissible probe

`proved upstream` (`Seed/Main`, duality): if a set of bounds implies some bound
for each tensor, then it implies every strict bound that holds for all
functionals obeying them. The space of filtrations that carries the height "is
not constructed explicitly"; it exists by a diagonal argument, duality and
ultralimits.

`reading`, against Section I.3 (keep what is invariant under changes of
observation): the proof never has the object, only the set of all numbers that
survive the allowed lossy maps, and a theorem that this set is enough. This is
Strassen's 1988 duality (`known`) doing structural work in number theory. The
earlier study proposed adding Strassen's spectrum to II.4 as a `known` case.
It can now also be cited for I.3, as the mechanism of a proof.

A caution that the thesis should take on board, corrected after review. The
diagonal argument is the kind used in the hierarchy theorems of complexity
theory, and it is qualitative: it shows that a non-tree functional exists and
gives no constant. The magnification to a normed plane, the Gaussians and the
height then pass through compactness and ultralimits, which also carry no
constants. The explicit bounds are produced later and elsewhere: in the range
conditions of the vanishing step (`WittVanishing/Main`, `InVanishingRange`)
and in the short-basis and derivation steps of the Vojta part
(`Vojta/ShortBasis/Main`, `Vojta/Derivations/Main`), which ask for parameters
at least three exponentials above a growing scale (`tower 3`). The constant
that comes out for abc with `ε = 1/(n+1)` is `K = exp(2^(2^(12n+89)))`
(`Theorems.abc_explicit`): three nested exponentials in `n`, so `log K` is a
double exponential. An earlier version of this note said that the diagonal
argument yields double exponentials. Both halves of that were wrong. What can
be said is narrower: an object known only through its invariants was shown to
exist with no bound at all, and the bounds that the theorems do carry were
paid for separately, at tower height.

### 3. Digits carry a spectral measure

`proved upstream` (`ModP/SpectralMeasure/Main`, as its comment states it): the
information in a random residue modulo `pⁿ` has a spectral decomposition, so
each digit can be weighted by a function of a real variable `μ`; the picture
offered is a white noise of intensity `dμ/μ` on each digit.

`reading`, against Section III (discrete scale and complex dimensions): `dμ/μ`
is the scale-invariant measure. The digits of a p-adic number are the levels of
a discrete scale tower with step `p`, and the proof spreads each level over a
continuous scale variable with exactly the measure that the thesis's
log-periodic law is written in. The earlier study said "the search is for the
scale symmetry of the integers". `reading`, corrected after review: this part
of the proof does find a single scale step, and the step is `p`. Frobenius
multiplies degrees by `p`, so rounding a weight up commutes with multiplying
it by `p` (`⌈p f⌉ = p ⌈f⌉`), and the weights live on the circle `ℝ₊ / p^ℤ`.
The file unrolls that circle by `μ = p^u / 𝔥`: the measure `dμ/μ` sits on one
period `(1/𝔥, p/𝔥]`, and dimension is `n dμ/μ` over it. That is exactly the
thesis's discrete scale invariance with `λ = p`, with the continuous variable
`μ` as the phase within one period. The other steps come in later and from
outside this file: in the Castelnuovo–Severi inequality for primes
(`Zeta/CastelnuovoSeveri`) the test functions are compared at `μ` and at
`m μ` for prime powers `m`, weighted by von Mangoldt's function. So the
picture is one exact step `p` at the working prime, and the set of all
prime-power scalings as the thing the inequality sums over. An earlier
version of this note said the proof "works with all scales at once" in this
file. It does not.

## Section III after the Riemann hypothesis

The earlier study proposed adding zeta functions of curves over finite fields
as an exact case of `s_n = β + 2πi n / ln λ`, "with the integers as the open
case". That case is no longer open in the same way.

- `proved upstream`: every zero of the Riemann zeta function in the critical
  strip has real part `1/2`; likewise for Dirichlet L-functions, Dedekind zeta
  functions and Artin L-functions.
- `reading`: `β = 1/2` now holds for the integers. The lattice does not: the
  zeros of ζ do not repeat with any period. For a curve over `F_p` there is one
  scale step `λ = p` and the zeros form a lattice on the line. For the integers
  every prime contributes its own step `ln p`, and the explicit formula
  (`known`: Riemann, von Mangoldt, Guinand, Weil) says that the zeros and the
  logarithms of prime powers are Fourier-dual sets. So the integers are the
  case of Section III with one exponent `β` and infinitely many incommensurable
  steps. The thesis's formula should be stated for a set of steps, with the
  single-step lattice as the special case.
- `claimed` (OpenAI, as in the earlier study): `π` and the logarithms of the
  primes satisfy no polynomial relation. If so, the steps are as independent as
  they can be.
- `known`, as a remark and not a theorem: Dyson (2009) observed that if the
  Riemann hypothesis holds, the zeros form a one-dimensional quasicrystal in
  the sense that the Fourier transform of their counting measure is supported
  on a discrete set. Dyson's premise is now met. Whether the zeros are a
  quasicrystal in a strict sense is a matter of definition, because the
  explicit formula has a smooth archimedean term beside the discrete one. See
  [Quasicrystal scale invariants](../quasicrystal-scale-invariants/README.md)
  for this repository's exact work on quasicrystal invariants; nothing there
  has been connected to the zeros.
- `known` plus `proved upstream`: the de Bruijn–Newman constant `Λ` satisfies
  `Λ ≥ 0` (Rodgers and Tao, 2018), and the Riemann hypothesis is equivalent to
  `Λ ≤ 0`. So `Λ = 0`. The direction matters and an earlier version of this
  note had it reversed. With `H_t(z) = ∫ e^{tu²} Φ(u) cos(zu) du`, the family
  satisfies `∂_t H = −∂_z² H`, and the zeros of `H_t` are all real exactly
  when `t ≥ Λ`. Negative `t` is the forward heat equation, that is, Gaussian
  smoothing of `H_0` in `z`; positive `t` is the backward direction, which
  sharpens. So `Λ = 0` says: smoothing the function by any positive amount,
  however small, moves some zeros off the line, and sharpening it by any
  amount keeps them all on it. `reading`: under a one-parameter smoothing of
  the kind Section II.1 calls scale flow, the integers sit exactly on the
  boundary, and it is the smoothing direction, the one coarse-graining
  resembles, that destroys the property. The hypothesis is true with no
  margin. I did not find `Λ = 0` stated in the rewrite or in the verification
  notes; it is a two-line consequence and should be recorded.

What the Riemann hypothesis does not give: the statistics of the gaps between
zeros (Montgomery's pair correlation and the random-matrix laws) remain
conjectures. The thesis should not cite them as settled.

## Regrading the six proposed thesis changes

The earlier study listed six changes, none applied. Their state now:

| # | Proposed change | State |
|---|---|---|
| 1 | One continuum per place | Stands. Add the asymmetry: the proof uses lattices at every prime and replaces the archimedean norm by Hadamard's inequality. |
| 2 | The height as an example of `F^inv` | Strengthen. The new height is defined on filtrations and obtained by a Hahn–Banach argument and averaging over a symmetry (`Model/Adelic/Main`): it is constructed as an invariant. |
| 3 | Curves over finite fields as an exact case of `s_n`, integers open | Replace "open" by: `β = 1/2` is `proved upstream`; the lattice is replaced by a set of incommensurable steps. |
| 4 | Integer invariants are what invariance under deformation produces | Stands. |
| 5 | Keep the probe as part of the system | Stands. No new evidence here. |
| 6 | Strassen's spectrum in II.4 | Strengthen, and cite in I.3 as well. The non-tree theorem is the sharper statement for II.4. |

A seventh, new: Section II.4 should distinguish tree distance from non-tree
distance, and say that the second is where a norm and a quadratic form first
appear.

None of these is applied by this note. The thesis is graded "Proposed" and
changes to it are for its maintainers.

## What would change this note

- A reading of the proof of `hasNonTreeFunctional` (the folders under
  `Seed`, not only the statement and its docstring) that shows the non-tree
  theorem is about something other than what Section 1 above takes it to be.
  The statement, the bound on sums and the cut-rank counterexample have been
  read; the proof has not.
- A finding that the textbook definitions and the hand-written ones disagree.
- Any retraction upstream.

Next steps with tests are in [FUTURE_BACK_UNLOCKS.md](FUTURE_BACK_UNLOCKS.md).

## Credits

Proofs: L. Alpöge, an anonymous co-author and Claude; readable rewrite by
L. Sernau and Claude; verification by A. Sutherland. Strassen (1988) for the
asymptotic spectrum. Rodgers and Tao (2018) for `Λ ≥ 0`. Dyson (2009) for the
quasicrystal remark. No claim of priority is made for any reading here.
