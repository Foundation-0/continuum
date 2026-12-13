# Exact ultrametric quantisation and regret

Two subtree masses can differ by $2^{-54}$ and both round to $1/2$.
In the game below that difference is the gain from switching actions.
Rounding hides the deviation and moves the measured distance from $1$ to $1/16$.

The construction follows Alexander V. Osipov,
[Affine rigidity and finite-resolution equilibria on ultrametric probability spaces](https://arxiv.org/abs/2612.00614),
particularly Proposition 2.4 and Theorems 3.2, 4.3 and 6.1. The computations use
finite trees and rational measures.

## Reproduce

On Linux with Python 3.11+, a C11 compiler with ASan and UBSan, and Lean 4.36.0
with `leanchecker`, run

```sh
cd ultrametric_qr_certs
python3 -I -B check.py
```

[check.py](check.py) builds in a temporary directory and compares the complete
JSON from `-I -B`, `-I -O -B` and `-I -B -W error` byte for byte with
[certificate.json](certificate.json). The certificate goes to stdout.
The digest, per-process peak RSS in KiB and local timings go to stderr.
The runner checks the axiom report for each theorem and runs
`leanchecker --fresh Quantisation`. It requires each Lean process to stay
below 250 MiB and each other measured process below 350 MiB.

## Which ball?

[Tree](quantisation.py) reads the digits of a leaf in prefix order. For
$p\in\{2,3,5\}$ and depth $D$, distinct leaves sharing exactly $k$ leading
digits have distance $p^{-k}$. Reading those digits as successive low-order
$p$-adic digits gives the residue-class interpretation.

Use **open** balls $d(x,y)<r$. Equality splits a cell. Two paths that each
agree for $k$ digits with a third agree with each other for at least $k$.
This gives the strong triangle inequality. Each ball and its complement are
unions of whole balls at that radius.

Choose the least leaf $q_r(x)$ of each cell. The pushforward $Q_r$ sums the
masses there and leaves zero elsewhere. This embeds measures on the
representatives $F_r$ back into the original simplex. For $s\ge r$,
$q_s(q_r(x))=q_s(x)$, hence $Q_sQ_r=Q_s$, including idempotence.
All masses at the cut are preserved, so $\hat d(\mu,Q_r\mu)<r$ here.

The den Hartog–de Vink distance is the infimum of radii with agreement on
every open ball. On a finite tree it is the **largest level with disagreement**,
or zero if the measures agree. Equivalently it is the smallest closed cut
with agreement. The open infimum need not be attained. Agreement at a cut
passes to coarser cuts and through an intermediate measure, giving the strong
triangle inequality for $\hat d$.

On two points a unit apart, take $\mu_m=(2^{-m},1-2^{-m})$. The Wasserstein
distance to the second Dirac mass is $2^{-m}$, yet each distinct pair is a
unit apart in $\hat d$. This infinite family has no convergent subsequence
in that metric. [witnesses.py](witnesses.py) checks all pairs through $m=64$.

## What can a deviation earn?

For an expected-payoff game write $u_i(x,t)$ for the payoff at own action
$x$ and pure opponent tuple $t$. With the opponents fixed, the response gap
at a mixed profile is an average of pure gaps. Dirac opponents attain the
extrema, so the exact oscillation is

$$
\gamma_i(r)=\max_{C,t}\big(\max_{x\in C}u_i(x,t)-\min_{x\in C}u_i(x,t)\big).
$$

Here $C$ runs over open balls. The joint modulus $\omega_i(r)$ uses **closed**
product balls in the maximum metric. At a restricted equilibrium of value
$v$, a deviation to $x$ earns at most the response at $q_r(x)$ plus
$\gamma_i(r)$, hence at most $v+\gamma_i(r)$. Averaging proves the same for
every mixed deviation. Only the deviator moves. In the four-leaf matching
pennies example both players attain their $\gamma_i$ bounds, $1/3$ and $1/5$,
while the joint moduli at $r=1$ are $17/6$ and $49/20$.

Separate affinity determines the finite extension from its Dirac tuples by
splitting off one atom at a time. The three-player check reconstructs a payoff
with an interaction term from 27 Dirac values. The following two-point game
has only own-strategy affinity. Write $p,q$ for the probabilities of action one.

| Player | Payoff below the opponent's half threshold | Payoff at or above it |
|---|---:|---:|
| 1 | $p$ | $-p$ |
| 2 | $-q$ | $q$ |

The product of the two measure spaces is discrete in $\hat d$. Both payoffs
are therefore continuous in that metric. At positive own mass they jump
when the opponent reaches $1/2$ in the ordinary simplex topology.
For $(p,q)$ below/below, below/above, above/below and above/above respectively
(count equality as above), one available gain is $1-p,q,1-q,p$.
Each is at least $1/2$ in its region. Both gains equal $1/2$ at the centre.
Thus the minimum over the entire square of the larger gain is exactly $1/2$.
The grid in the verifier is a regression test. The four cases prove the bound.

## Two binary64 failures

Put $e=2^{-55}$. On binary leaves $0,1,16,17$ of depth five put masses
$(1/2-2e,e,1/2,e)$ and swap the two pairs for the second measure.
All four inputs are exactly representable. The sums $1/2-e$ and $1/2+e$
both round to $1/2$ under round-to-nearest, ties-to-even. The first visible
difference moves down four levels. A player guessing the opponent's subtree
can earn $2e$ more by switching to the second. With an indifferent opponent,
the rounded tie falsely certifies equilibrium.

At depth two, $d(0,1)=1/2<r=1/2+e$. Rounding $r$ gives four singleton
cells in place of two pairs. Reward a leaf other than zero in the open ball
of zero. Rounding hides a unit gain at zero and makes the measured oscillation
zero. The Lean proof uses the exact binary64 spacings around half.

## When the tree loses

[study.py](study.py) chooses 256 distinct rational points from 2,916 on a
circle by hash rank in each of 16 trials. Angular order gives the leaf
addresses. All three codes get 16 occupied cells, four bits per assignment.
This matches assignment capacity only. Centroid storage and fitting cost vary.
The prefix cut uses $r=1/8$. Spherical routing maximises cosine against 16
fixed rational directions. Euclidean Lloyd iterations start from those cells
and stop when the assignments stabilise. Both use circular coordinates even
when the payoff depends on the tree. All comparisons use integer products.

Fit once per trial and change the payoff. Column $b$ of the tree table pays
$\pm 2^b/256$ according to bit $b$, for $b=0,\ldots,7$. Its row distance in
the maximum norm is exactly the tree distance. Any 16-cell partition must
merge two of the 32 depth-five prefixes somewhere, so $1/16$ is optimal.
To allow the tree to lose, the mixed table averages these payoffs with half
the circular projections onto eight directions. The circle table uses those
scaled projections alone. Distortion is mean squared response error about
each cell mean, averaged over leaves and columns.

| Mean over trials | Prefix | Euclidean Lloyd | Spherical |
|---|---:|---:|---:|
| Tree $\gamma$ | 0.062500 | 1.000000 | 1.000000 |
| Mixed $\gamma$ | 0.149351 | 0.499293 | 0.499293 |
| Circle $\gamma$ | 0.281635 | 0.196186 | 0.190664 |
| Tree distortion | 0.000162 | 0.005996 | 0.005841 |
| Mixed distortion | 0.000488 | 0.001811 | 0.001799 |
| Circle distortion | 0.001788 | 0.001454 | 0.001535 |

For each competitor and row, enumerate all $2^{16}$ signs of the paired
differences in trial scores. The two-sided tail includes ties. Each raw
$p=1/32768$ becomes $3/8192$ after Holm correction across 12 tests.
These exploratory tests assume exchangeability within pairs and independent
signs across trials. Four extra code rotations preserve the direction of the
comparison. A uniform rank grid, a nested 2-adic disc traversal and Lloyd
on the tree features themselves recover the prefix partition exactly.

**Reject the tree advantage** if either competitor has strictly smaller mean
$\gamma$ on both mixed and circle tables, irrespective of significance.
The prefix cut wins on the mixture and loses on the circle in the panel.
A separate constructed control **rejects the advantage**.
Take the nearest 17 and 15 points alternately around the 16 spherical rays.
Each prefix has 16 leaves, so some cross the gaps. Both competitors reduce
mixed $\gamma$ from 0.126096 to 0.070717 and circle $\gamma$ from 0.194465
to 0.017027. This control has no permutation claim.

The nested discs are a finite analogue of hierarchical Berkovich routing.
A second check routes 10,240 active addresses into 80 occupied cells on a
padded depth-14 tree, with $\gamma=1/128$. These are synthetic routing
payoffs. They say nothing about trained expert quality or inference speed.

## What the verifiers cover

* [Quantisation.lean](Quantisation.lean) proves 29 theorems from `Init`
  with empty axiom sets. Common positive denominators turn the rational
  inequalities into natural-number inequalities. A shared payoff translation
  cancels in differences. Weighted lists implement the pushforward by
  integration. The proofs include the rooted triangle, clopen partition,
  mass, nesting, contraction, mixed lifting, two-variable Dirac expansion,
  unit separation, rounding witnesses and the obstruction.
* [engine.py](engine.py) compares 212 complete outputs from [verify.c](verify.c)
  at `-O3` and `-O1 -fsanitize=address,undefined` with the rational reference.
  Each build rejects 13 malformed streams. The Python verifier accepts 32
  reordered valid cuts and rejects 96 corruptions, split equally among
  overlap, wrong cell membership and strong triangle violations.
* The C stream starts with a query count. Each query has unsigned decimal
  fields `p n r_num r_den x y z`, then $n$ rows of `mu nu payoff0 payoff1`.
  The leaf count is a positive power of $p$ up to 16,384. The weights share
  a positive total at most `INT64_MAX`. The two columns use unsigned 32-bit
  payoff units. Output gives `dxy dyz dxz d_hat` scaled by $n$, then $\gamma$,
  the largest loss of the best response over those two pure columns, and
  the cell counts for the first measure.
* The speed check requires 30 million complete four-leaf queries per second
  on the optimised in-memory kernel. Each checks a triangle, two cell masses,
  the measure distance, both payoff ranges and the best-response loss.
  The 256-leaf run reports complete queries and leaves separately, with a
  floor of 30 million leaves per second. Parsing and output are untimed.
