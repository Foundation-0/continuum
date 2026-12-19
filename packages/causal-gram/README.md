# Recovering causal order from signed intervals

Suppose a table gives the squared Minkowski interval between every pair of
events. You also know that **a precedes b** along a nonzero causal displacement.
Can you orient every other causal pair?

**Compare rows a and b.** If one entry differs, three columns of the table
suffice to construct a future timelike reference. The resulting decoder
recovers the entire strict causal order, even if no two events are timelike
separated. If the rows coincide, every nonspacelike query between distinct
labels with at least one endpoint outside the anchor admits **both orders**
in realizations of the same table and the same anchor, in the same dimension.

This is an exact result for realizable data in flat spacetime. Coincident
labels are permitted. In particular, the input is not assumed to be an
injective embedding.

## The operator

Use dimensionless coordinates in a common unit, with time measured as
$ct$ in that unit. Fix the time-positive convention

$$
\eta((t,x),(s,y))=ts-x\cdot y,\quad Q(v)=\eta(v,v),\quad D_{ij}=Q(X_j-X_i).
$$

Write $i\prec j$ when $D_{ij}\ge0$ and $t_j-t_i>0$. This includes nonzero
lightlike displacement and excludes coincidence. Time reflection preserves
the full Gram matrix and flips strict causal arrows, so an orientation
input is essential in general.

For any finitely supported signed weights with $\sum_i w_i=0$, form

$$
P=\sum_i w_i X_i,\qquad \tau=-w^\top D w=2 Q(P),\qquad
\Delta_{ij}=(Dw)_i-(Dw)_j=2\eta(P,X_j-X_i).
$$

[Moments.lean](CausalGram/Moments.lean) proves both contractions and the
offset for unbalanced weights. Given coordinates, evaluating the first
moment and all pair potentials takes $O((N+|w|)d)$ arithmetic operations
for $d\ge1$, where $|w|$ counts the listed terms. No dense table is needed
for those potentials. Explicitly reporting every arrow still costs quadratic
output in the worst case.

For $\tau>0$, take $\sigma=\operatorname{sign}(P^0)$. Then

$$
i\prec j\quad\Longleftrightarrow\quad D_{ij}\ge0\ \land\ \sigma\Delta_{ij}>0.
$$

The proof in [Cone.lean](CausalGram/Cone.lean) uses the identity

$$
2ts\,\eta(u,v)=\|t y-s x\|^2+t^2Q(v)+s^2Q(u),\quad u=(t,x),\ v=(s,y).
$$

For a future timelike $u$ and a nonzero future causal $v$, the last term
is strictly positive. Reversing $v$ handles the past. A causal vector with
zero time has every spatial coordinate zero. This proves the sign rule
without square roots or a chosen rest frame.

## Construct the reference from the table

Given $a\prec b$, pick any $k$ with $D_{ak}\ne D_{bk}$. Write
$r=X_b-X_a$ and $s=X_k-X_a$.

* If $D_{ab}>0$, use $P=r$.
* Otherwise $Q(r)=0$. Put $c=D_{ak}-D_{bk}=2\eta(r,s)$ and use

$$
P=(1-D_{ak})r+c s,\qquad Q(P)=\Delta_{ab}=c^2>0.
$$

In the second case the weights on $(a,b,k)$ are $(-l-c,l,c)$ with
$l=1-D_{ak}$. In both cases $\Delta_{ab}>0$, so use $\sigma=+1$.
For an arbitrary timelike probe the sign of $\Delta_{ab}$ supplies the bit.

[Probe.lean](CausalGram/Probe.lean) proves the construction.
[Inversion.lean](CausalGram/Inversion.lean) proves that a distinguishing
column exists **iff** some balanced timelike probe exists. Its executable
`decode D a b k i j` reads only the table. The caller supplies a valid
anchor and distinguishing column, as specified by `decode_correct`.
A linear scan finds $k$. With $k$ in hand each query uses a constant
number of table lookups. The proof applies even if the table admits
realizations in different dimensions.

For example, take $X_a=(0,0,0)$, $X_b=(1,1,0)$ and $X_k=(0,1,2)$.
The three intervals are $0,-5,-3$. Despite the absence of a timelike
chord, $w=(-4,6,-2)$ gives $P=(6,4,-4)$, $\tau=8$ and $\Delta_{ab}=4$.

## The obstruction is sharp

With equal anchor rows, $r$ is null and orthogonal to every affine
difference. For $i\notin\{a,b\}$ and $i\ne j$,
[Ambiguity.lean](CausalGram/Ambiguity.lean) proves `reversible_iff`

$$
\begin{aligned}
&\text{realizations of }(D,a\prec b)\text{ exist with }j\prec i
\text{ and with }i\prec j\\
&\qquad\Longleftrightarrow\quad
D_{ji}\ge0\ \land\ (\forall k,\ D_{ak}=D_{bk}).
\end{aligned}
$$

In this case rows $i,j$ agree. Moving only $X_i$ to $X_j+r$ or $X_j-r$
preserves every interval and the anchor, with opposite strict directions.
This excludes the supplied arrow itself, its reverse and diagonal queries.
[Obstructions.lean](CausalGram/Obstructions.lean) also gives a three-label
example on the ray $(t,t)$ with fixed times $0,2$ and third time $1$ or $3$.

[Frames.lean](CausalGram/Frames.lean) proves invariance under translations
and preservation of strict causal order by maps multiplying the Minkowski
pairing by a positive constant and sending one future timelike vector to
the future. It includes the explicit $1+1$ family
$(t,x)\mapsto(At+Bx,Bt+Ax)$ for $A>0$ and $A^2-B^2>0$.
The scale permits denominator-cleared rational boosts.

## Scope and prior work

**Law 4, N1.** This package contributes a local constructive formalization
and tests. It makes no priority claim for the mathematics. Lean works over
integers in arbitrary finite spatial dimension, reading exactly the first
$d$ entries of each spatial vector. The separate rational checks are finite
tests. Neither a continuum limit, a curved metric, a table realizability
test nor robustness to measurement noise is claimed.

* [Minguzzi, Theorem 1.2](https://link.springer.com/article/10.1007/s41114-019-0019-x)
  treats the causal pairing inequality with the opposite metric sign.
* [Villar et al., Proposition 8 and Appendix D](https://arxiv.org/pdf/2106.06610)
  discuss Lorentz-equivariant sums and the failure of Gram data to distinguish
  null configurations. Here the target is the strict order with one arrow fixed.
* [Clough and Evans](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0187301)
  use Lorentzian multidimensional scaling for graph embeddings. Here the exact
  signed intervals are input and the output is a decision on each pair.
* [Caelis](https://github.com/Foundation-0/continuum/pull/42) and
  [continuum inversion](https://github.com/Foundation-0/continuum/pull/43)
  study Euclidean Gram features, moments and chirality. The signed first
  moment here handles the time orientation ambiguity of an indefinite form.

[Arithmetic.lean](CausalGram/Arithmetic.lean) is a selected and namespaced
subset of the [ground0 Caelis integer and vector proofs](https://github.com/Foundation-0/ground0/blob/fe1284d81a2f5334886acc2bec7a90ee9e97b3fb/packages/caelis-continuum-inversion-v1-lean/CaelisContinuumInversion.lean).
See [LICENSE](LICENSE) for Apache 2.0. There are no external Lake packages.

## Verification

Run from this directory with Lean 4.36.0 and Python 3.11+. The external
meta-audit imports Lean, while the library itself imports only Init and
local modules. No lock or shared state is needed:

```sh
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=2
lake build
lake env lean -j2 -DwarningAsError=true VerifyAxioms.lean
lake env lean -j2 -DwarningAsError=true Audit.lean
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh CausalGram
python3 -I -B verify_causal_gram.py
python3 -I -O -B verify_causal_gram.py
python3 -I -B -W error verify_causal_gram.py
```

On a machine that shares a Lean worker pool, prefix each Lean command with
`flock -w 900 "$LOCK"`, where `LOCK` names the pool's lock file. The lock
only limits how many builds run at once; it does not change any result.

[verify-causal-gram.yml](../../.github/workflows/verify-causal-gram.yml) runs
these same steps on every pull request and push to `main` that touches this
package. It installs the SHA-256-pinned Lean 4.36.0 release, fails if
`VerifyAxioms.lean` reports any axiom, and checks that the three Python
modes print byte-identical output on Python 3.11, 3.12 and 3.13.

[VerifyAxioms.lean](VerifyAxioms.lean) lists each theorem explicitly.
[Audit.lean](Audit.lean) independently visits the imported declarations,
checks the axiom sets and checks proof terms for unused proposition
arguments. This last check is syntactic. The [oracle](verify_causal_gram.py)
uses only Python's standard library and compares interval predictions
against direct coordinate tests. Each mutant must fail at its specified
check. No Lean output or fixture is read.
