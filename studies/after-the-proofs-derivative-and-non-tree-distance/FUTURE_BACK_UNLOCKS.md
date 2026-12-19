# What can the thesis now be tested on?

Each item starts from something the December proofs state and ends in a test
that could fail. Nothing here has been run.

## Measure the four-point defect wherever the thesis claims a hierarchy

The proofs begin from a distance that breaks the four-point condition of
trees. For four points with pair sums `S₁ ≥ S₂ ≥ S₃`, the defect `S₁ − S₂` is
zero exactly on tree metrics. It is an exact rational quantity whenever the
distances are.

Compute it for the distances this repository already has in exact form: the
resistance distances of the chain, tripod and Thomson studies (expected zero on
trees, positive once a cycle is added: `1/2` for the unit square), and the
correlation distances in the Schur-complement studies. Then ask the thesis's
question: when a system is coarse-grained by eliminating interior nodes, does
the defect of the surviving distances go to zero, stay, or grow? Kron reduction
of a tree keeps a tree metric. Reduction of a planar grid should converge to a
Euclidean norm, where the defect of a small square is of second order in its
size. That second-order term is the analogue of the `t²` in the proof.

*Kill:* if the defect of a coarsened grid does not scale quadratically with the
size of the square, the analogy between Kron reduction and the proof's
magnification step is wrong and Section 1 of the note should say so.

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

`Λ ≥ 0` is a theorem of 2018 and `Λ ≤ 0` is the Riemann hypothesis. The
analogous constant has been studied for function fields and for families of
L-functions (from memory: Andrade, Chang and Miller, 2014; check before
citing). With the extended hypotheses now proved for Dirichlet, Dedekind and
Artin L-functions, each has `Λ ≤ 0`, and the question whether `Λ = 0` in each
family is the analogue of Newman's conjecture.

For the thesis the test is whether "exactly on the boundary of a scale flow" is
a property of arithmetic objects in particular or of exact scale covariance in
general. Take the finite-field case, where everything is a polynomial: for the
numerator `1 − tT + pT²`, define the heat-flow deformation of the corresponding
real entire function and compute the threshold exactly as a function of `t` and
`p`.

*Kill:* if the finite-field threshold is strictly negative for generic `t` and
zero only when `t² = 4p`, then sitting on the boundary is special to the
integers and not a consequence of scale covariance.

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

## Do not import the double exponential

The proofs obtain their object by a diagonal argument, and the constants show
it. Any use of these theorems as a model for physical inference should carry
the bound along. A statement of the form "the invariants determine the object"
is, in the proofs, a statement with a tower in it.

*Kill:* not a test. A rule for citing.
