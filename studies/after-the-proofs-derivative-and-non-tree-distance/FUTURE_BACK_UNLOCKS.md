# What can the thesis now be tested on?

Each item starts from something the December proofs state and ends in a test
that could fail. No program has been run. Two of the tests were settled by
hand during review, both against the first version of this file, and are
recorded as settled below.

## Measure the four-point defect wherever the thesis claims a hierarchy

The proofs begin from a distance that breaks the four-point condition of
trees. For four points with pair sums `S₁ ≥ S₂ ≥ S₃`, the defect `S₁ − S₂` is
zero exactly on tree metrics. It is an exact rational quantity whenever the
distances are.

Three regimes, all `checked` by hand from `known` formulas:

| Distance | Defect of a square of side `a` | Defect of a rectangle `a × ta`, `t` small |
|---|---|---|
| Tree metric | `0` | `0` |
| A norm on the plane (Euclidean here) | `(2√2 − 2) a`: linear in `a`, because a norm is homogeneous | `(2√(1+t²) − 2) a = (t² + O(t⁴)) a` |
| Resistance on the infinite square grid | bounded: `4/π − 1 ≈ 0.273` for the unit square (`R(1,0) = 1/2`, `R(1,1) = 2/π`), tending to `ln 2 / π ≈ 0.221` for large squares, because `R(r) = (1/π) ln r + c + o(1)` | tends to `(1/π) ln(1+t²) = t²/π + O(t⁴)` for large `a`, independent of `a` |

The last entry of the third row uses only the leading, isotropic term of the
asymptotic and has not been checked against exact lattice values.

The first version of this section said that Kron reduction of a planar grid
"should converge to a Euclidean norm, where the defect of a small square is
of second order in its size", and set as its kill that the defect of a
coarsened grid scale quadratically with the size of the square. Both
statements were wrong, and the review that caught them is right:

- A norm is homogeneous, so the defect of a square is linear in its side. The
  `t²` in the proof's `ν(t, 1) = 1 + t² + o(t²)` is not in the size of
  anything. It is in the aspect ratio of a thin rectangle: the second-order
  shape of the unit ball near a direction.
- Resistance on a two-dimensional grid grows like a logarithm. It is not
  asymptotically a norm, and eliminating interior nodes does not change the
  resistances between the nodes that remain, so no amount of Kron reduction
  makes it one.

So the kill as written fires from homogeneity alone, before any grid is
built, and it fires for the wrong reason. **Settled, against the note:**
resistance distance is not a model of the proof's magnification step. The
proof magnifies a non-tree metric to a normed plane; grid resistance
magnifies to a logarithm.

What survives, restated:

1. Tree side and cycle side. Compute the defect for the distances this
   repository already has in exact form. Expected `0` for the grounded chain
   and the tripod of the Brownian-tap study, and positive for the five cyclic
   networks of the Thomson study (it is `1/2` for four unit resistors in a
   square). This only confirms `known` facts and is a check of the tooling.
2. The thin-rectangle test, which is the real analogue of the `t²`. On any
   candidate distance that the thesis proposes as emergent space, take
   rectangles `a × ta` and ask two things: is the defect proportional to `a`
   at fixed `t` (homogeneity, the mark of a norm), and is it of order `t²` at
   fixed `a` (a quadratic form behind the norm, rather than a norm with
   corners, where it would be of order `t`)?
3. The `ln 2 / π` check is worth doing as a calibration of the second kind of
   answer: grid resistance passes the `t²` half and fails the homogeneity
   half. A distance can have a Gaussian shape in aspect ratio without being a
   norm. That is a third regime the thesis's Section II.4 does not name.

*Kill:* if a distance the thesis proposes as emergent space has a square
defect that does not grow linearly with the side, it is not a norm at large
scale, and the reading in Section 1 of the note (non-tree distance is where
a norm and a quadratic form first appear) does not apply to it. If the
rectangle defect is of order `t` and not `t²`, the norm has corners and no
Gaussian follows.

## State Section III for a set of scale steps

Write the log-periodic law for a system invariant under several
incommensurable steps `λ₁, λ₂, …` with one exponent `β`. The exponents are then
`β + iγ` with the `γ` Fourier-dual to the set of `ln λ_j` and their multiples.
Two exact cases exist: one step (a curve over a finite field; a lattice of
zeros) and all primes (the integers; the zeros of ζ). The intermediate case is
a finite set of primes: the zeros of a finite Euler product
`∏_{p ∈ S} (1 − p^{-s})^{-1}` are not on a line at all (it has poles, not
zeros, at `s = 2πi n / ln p`), so the intermediate objects to study are instead
the truncated explicit formulas. Find the right finite family before writing
the general law.

*Kill:* if no finite family interpolates between one step and all steps with
`β` fixed, the "set of steps" formulation is a restatement of the explicit
formula and adds nothing to the thesis.

## Record Λ = 0 and look for the same boundary elsewhere

`Λ ≥ 0` is a theorem of 2018 and `Λ ≤ 0` is the Riemann hypothesis, so
`Λ = 0`. In the convention of the note: the zeros of the deformed function
are all real exactly when `t ≥ Λ`, and negative `t` is the smoothing
direction.

The first version of this section proposed a test and it has been done by
hand. **Settled: the kill fired.**

The test was whether "exactly on the boundary of a scale flow" belongs to
arithmetic objects in particular or to exact scale covariance in general,
using the finite-field case with numerator `1 − tT + pT²`. With `T = p^{-s}`
and `s = 1/2 + iz`, the numerator times `p^{iz}` is

    H_0(z) = 2 cos(z ln p) − t/√p,

a single frequency `ln p` plus a constant. The deformation multiplies the
frequency `u` by `e^{τu²}`:

    H_τ(z) = 2 e^{τ (ln p)²} cos(z ln p) − t/√p.

Its zeros are all real exactly when `|t|/√p ≤ 2 e^{τ (ln p)²}`, so

    Λ(t, p) = ln( |t| / (2√p) ) / (ln p)²        (−∞ when t = 0).

`checked` by hand. By Hasse's bound `|t| ≤ 2√p`, and equality would need
`4p` to be a square, so for every elliptic curve over a prime field
`Λ(t, p) < 0`. It is zero only in the excluded case `t² = 4p`. The published
normalisations may scale `Λ` by a constant; the sign does not depend on that.

So a system with one exact scale step sits strictly inside the region, with
margin, and the integers sit on the boundary. Sitting on the boundary is not
a consequence of scale covariance. This is the outcome the first version
named as its kill, and the sentence in the note that reads `Λ = 0` as "true
with no margin" stands only as a statement about the integers.

What is left to test is the family version. For a fixed curve the margin is
positive, but `Λ(t, p) → 0` from below along any sequence of primes on which
`|t|/(2√p)` stays away from `0`, because of the `(ln p)²` in the denominator.
So the supremum over a family can be `0` without being attained.

- `known`, not re-read here: Andrade, Chang and Miller, "Newman's conjecture
  in various settings", Journal of Number Theory 144 (2014), 70–91
  (arXiv:1310.3477), define and compute these constants for function fields
  and conjecture that the supremum over suitable families is `0`; Chang,
  Mehrle, Miller, Reiter, Stahl and Yott, "Newman's conjecture in function
  fields" (arXiv:1411.2071), prove this for certain families. I have the
  titles and abstracts from a search and have not read either paper; the
  closed form above is mine and should be compared with theirs.
- `known`, not re-read here: Dobner, "A proof of Newman's conjecture for the
  extended Selberg class" (arXiv:2005.05142), proves `Λ ≥ 0` for a wide class
  of L-functions. With the extended hypotheses now `proved upstream`, each
  Dirichlet L-function and Dedekind zeta function that falls under that
  theorem would have `Λ = 0` as well. Nobody has checked that the two
  statements fit together (the class, the normalisation, the completed
  function used); that check is short and is the first thing to do here.

*Kill:* if the supremum of `Λ(t, p)` over a natural family with one scale
step each (all elliptic curves over `F_p` as `p` grows, or one curve over the
rationals reduced at each prime) is `0` for the reason given above, namely
only because `(ln p)² → ∞`, then the family boundary is a normalisation
effect and carries no information about scale covariance either. A version
of the constant normalised by `(ln p)²` would then be the quantity to
study: it is `ln(|t|/(2√p))`, whose supremum over a family is `0` exactly
when the Sato–Tate angles come arbitrarily close to `0` or `π`.

## Ask what the determinant is for three indices

The earlier study recorded OpenAI's question: what plays the part of the
determinant when a tensor has more than two indices. The rewrite's proof of
Vojta's inequality applies the product formula to determinants of the
derivative substitutes, and its positivity for primes is a two-factor
inequality (`D·D ≤ 2 d₁ d₂`). A three-factor positivity would bear on
correlations of three primes; the math0 atlas lists that as a programme. For
this repository the matching question is physical: Section II.4 treats
two-point correlation as distance. Is there a three-point quantity that is
multiplicative, monotone under local lossy maps, and not a function of the
three pairwise distances? Strassen's support functionals are candidates
(`known`).

*Kill:* if every monotone multiplicative functional on three sites is a
function of the pairwise wire prices on the examples tried (GHZ and W tensors
are the first two), then pairwise distance is the whole story at this level
and II.4 needs no third-order term.

## Cite the bounds with the theorems, and say where they come from

The first version of this section was headed "Do not import the double
exponential" and said that the proofs obtain their object by a diagonal
argument "and the constants show it". That is wrong on two counts, as the
review pointed out.

- The diagonal argument (`Seed/Main`) is qualitative. It shows that some
  functional on four points is not a tree metric and gives no constant. The
  steps that build the normed plane, the Gaussians and the height use
  compactness and ultralimits, which give none either.
- The explicit constants enter later, in the vanishing and Vojta parts
  (`WittVanishing/Main`: `InVanishingRange`; `Vojta/ShortBasis/Main` and
  `Vojta/Derivations/Main`: parameters at least `tower 3` of a growing
  scale). The stated abc constant for `ε = 1/(n+1)` is
  `K = exp(2^(2^(12n+89)))`, three nested exponentials in `n`. Its logarithm
  is the double exponential.

The rule for citing, restated. A sentence of the form "the invariants
determine the object" is, in these proofs, an existence statement with no
bound. A sentence of the form "so the quantity is at most `K`" has a tower
in it, and the tower comes from the effective parts, not from the duality.
Any use of these theorems as a model for physical inference should say which
of the two it is leaning on.

*Kill:* not a test. A rule for citing.
