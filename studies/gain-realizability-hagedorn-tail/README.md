# Gain realizability, the Hagedorn tail, and enclosure decisions

Author: Ahraz Arifuddin

This study settles three questions that other studies here leave open, each in
exact arithmetic, each ending in a certificate or a stated hypothesis.

**Rank-one gain on resistor networks.** Raising one edge conductance changes
the $s$–$t$ resistance by the Sherman–Morrison envelope
$g=G\tau/(1+\tau)$ with $G=d^2/(R_0R_{uw})$. Every passive network satisfies
$G\le\min(\rho,1/\rho)$ with $\rho=R_{uw}/R_0$, has $G=1$ only on the terminal
edge, and with rational conductances makes $G\rho$ a rational square. Every
pair allowed by these conditions is already produced by a triangle with
explicit rational conductances; the Wheatstone witness $G=27889/38773$ becomes
the triangle $(24,36,167)$. Four vertices are needed only to place the probed
edge away from both terminals, and an explicit four-cycle does that. Two gain
observations at known contrasts recover $(G,R_{uw})$, and a third is
consistent exactly when a $3\times3$ determinant vanishes, a cross-ratio
condition. For bundles of added edges, one free vertex forces $FY=U$ in the
graph-rayleigh interval of math0, so three vertices miss the whole interior:
at $(A,B,D)=(5,2,1)$, $t=2$, the four-vertex value $F=62/23$ is out of their
reach.

**The Hagedorn tail.** The reflection $z(y)+z(1/y)=2$ of the single-letter
function makes the Hagedorn polynomial palindromic,
$(y+1)^4(y^2-4y+1)$, which is why $y_H=2-\sqrt3=\tan(\pi/12)$ is a unit. The
degree-12 prefix of $q_{4a}(y_H)$ is
$-2479248084397/8+(1610318867525/9)\sqrt3\approx-0.727646$. The coefficients
alone do not bound the tail. If all later coefficients are nonpositive the
value is below $-0.72$. If the coefficient ratios keep decreasing it lies in
$[-0.734947,-0.727646]$, inside $(-0.74,-0.72)$, and the conclusion survives
any ratio bound up to $2.0896$ and any $n^5$ growth constant up to $0.5596$.
This answers item 3 of issue #25.

**Deciding a sign inside an enclosure.** From a stored matrix $B$ and a
Frobenius radius $\rho$, $H\succ0$ is decided exactly when $B-\rho I\succ0$,
$H\not\succ0$ exactly when $\sum_{\lambda<0}\lambda^2\ge\rho^2$, and in between
no procedure can decide. The shifted test $B+\rho I$ used in PR #67 is sharp
when $B$ has at most one negative eigenvalue and abstains otherwise on
decidable cases, for example the spectrum $(-4/5,-3/5)$ at $\rho=1$.

The theorems, proofs, prior art and novelty tags are in
[ANALYSIS.md](ANALYSIS.md). Next problems with kill conditions are in
[FUTURE_BACK_UNLOCKS.md](FUTURE_BACK_UNLOCKS.md).

## Verification

`verify.py` uses only the standard library, with integers, fractions and an
explicit $\mathbb Q(\sqrt3)$ class. It has no floating point values and no
`assert` statements, which it checks by reading its own syntax tree. It runs
26,361 exact checks in about a second and prints the certificate, which must
be byte-identical across interpreter modes and equal to `CERT.json`.

```bash
cd studies/gain-realizability-hagedorn-tail
export PYTHONDONTWRITEBYTECODE=1
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py --check
done
python3 -I -B verify.py | cmp - CERT.json
sha256sum -c SHA256SUMS
```

| Key in `CERT.json` | Checks | Content |
|---|---:|---|
| `rank_one_envelope` | 12,488 | Sherman–Morrison, gain envelope, passive region on 401 instances |
| `three_observation_identifiability` | 2,406 | recovery from two gains, determinant and cross-ratio tests, perturbed nulls |
| `single_edge_bundle_link` | 216 | $AD=B^2$, $FX=L$, and agreement with Sherman–Morrison |
| `rank_one_realizability` | 8,130 | triangle and four-cycle constructions, rational grid, refusals |
| `bundle_three_vs_four` | 2,390 | defect identity, $FY=U$ on 2,304 three-vertex bundles, separation |
| `signed_conductance_null` | 2 | $\min R=-60/413$ and exits from the passive region |
| `hagedorn_unit`, `pell_brackets`, `hagedorn_tail` | 152 | reflection, factorization, Pell brackets, prefix and tail hypotheses |
| `inertia_enclosure` | 574 | three regions, guard sharpness, witnesses of both signs |
| `source_hygiene` | 3 | no floats, no `assert`, no `float()` |
