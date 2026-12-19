# Thomson energy, Schur reduction, and resistance Gram matrices

Author: Ahraz Arifuddin

Let $B$ be an incidence matrix, $r_e>0$ the edge resistances, and
$E(i)=\sum_e r_e i_e^2$. If $r_e i_e=(B^T v)_e$ and $Bd=0$, then

$$E(i+d)=E(i)+E(d).$$

The cross term vanishes because $v^T Bd=0$. Thus $i$ uniquely minimizes
energy among currents with its divergence. For unit current from $s$ to $t$,
the minimum equals $v_s-v_t$. Taking differences of currents to a common
ground expresses effective resistance as a squared distance in the weighted
current space.

## Formal results

The 191 Lean theorems use only Init in Lean 4.36.0. They cover integer
energy identities, Dirichlet variations, Schur elimination, conductance
updates, and Gram inequalities. Polynomial identities give the symmetric
resolvent formulas in dimensions three and four. The benchmark proofs use
$H=6L$ to clear denominators in the graph Laplacian $L$. They check terminal
potentials, Foster sums, coefficient recurrences, and matrix identities at
$\lambda\in\{1/7,1/2,2,5/3\}$.

## Exact rational checks

The five networks are a Wheatstone bridge, a complete graph on four vertices,
a five-vertex wheel, a triangular prism, and a two-shell ladder.
For all 52 unordered terminal pairs, the verifier compares the grounded
solution with the two-terminal Schur complement and the Laplacian
pseudoinverse. It also tests a three-terminal boundary potential, increases
each edge conductance in turn, and checks Gram minors on every triple.

On a weighted star, the Cayley–Menger determinant is $4/3$ for effective
resistances used as squared distances. Squaring the unweighted shortest-path
distances gives $-32$, ruling out a Euclidean realization of that metric.

Both calculations check $K_d=d^d/(4(d-1)^{d-1})$ for $2\le d\le12$.
The values increase strictly over this range, with $d/2<K_d<3d/4$ for
$3\le d\le12$.

The default build prints the axiom dependencies of every theorem through
`VerifyAxioms.lean`. Running `verify.py` regenerates
`THOMSON_SCHUR_GRAM_CERT.json` from 639 checks using exact rational arithmetic.
`SHA256SUMS` records the source and certificate digests.
