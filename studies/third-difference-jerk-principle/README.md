# The third-difference jerk principle

Ahraz Arifuddin

A quadratic can have arbitrarily large curvature and zero jerk. With
$\Delta x(t)=x(t+1)-x(t)$, the identities
$\Delta^2 t^2=2$, $\Delta^3(at^2+bt+c)=0$ and $\Delta^3 t^3=6$
explain which part of a signal a jerk penalty leaves alone.

## Curvature bias

Let $D_k$ contain all complete order-$k$ difference rows on a finite grid.
For $D_3q=0$, the normal operator fixes $q$ for every weight.
More directly, translating the data and candidate by $q$ gives

$$
\|(q+x)-(q+p)\|^2+\lambda\|D_3(q+x)\|^2
=\|x-p\|^2+\lambda\|D_3x\|^2.
$$

[Proximal.lean](Jerk/Proximal.lean) proves both directions of the resulting
minimizer correspondence over integers, including ties. For the unique
real minimizer at $\lambda\ge 0$ this gives
$\hat x(q+p)=q+\hat x(p)$. The fidelity term makes the objective strictly convex.

On four samples of $t^2$, changing the last value from 9 to 8 lowers both
first- and second-order objectives at unit weight. For the rational example
$q(t)=t^2+t/2+3$ on $0\ldots10$, the squared bias
$B_k=\|\hat x_k(q)-q\|^2$ satisfies $B_1>280B_2>0$ and $B_3=0$.
The verifier also solves for $q(t)+2(-1)^t$ and for the noise alone.

## Frequency selectivity

For $c=\cos\omega$, start with lags $R_j=T_j(c)$ from the Chebyshev
recurrence $T_{j+1}=2cT_j-T_{j-1}$. Differencing both arguments of the
correlation sends $R_j$ to $2R_j-R_{j-1}-R_{j+1}$, with $R_{-1}=R_1$.
The new zero lag measures the squared gain.
[Spectrum.lean](Jerk/Spectrum.lean) proves the cleared identity
$r^k|H_k(p/r)|^2=(2r-2p)^k$ for orders one through three.

| Order | Nyquist, $c=-1$ | $c=15/16$ | Power ratio |
|---|---:|---:|---:|
| 1 | 4 | 1/8 | 32 |
| 2 | 16 | 1/64 | 1,024 |
| 3 | 64 | 1/512 | 32,768 |

Weights 16, 4 and 1 match the Nyquist response of the smoothing symbol
at $1/65$. Endpoints can change the response of a finite grid.

## Minimum jerk

Fix the first and last three samples of a grid with $n+6$ nodes.
For every perturbation $h$ vanishing there, three applications of
[finite summation by parts](Jerk/Variation.lean) give

$$
\langle D_3x,D_3h\rangle=-\sum_{i=0}^{n-1}\Delta^6 x(i)h(i+3).
$$

Thus the interior normal equation is $\Delta^6 x(i)=0$.
Writing $J_3(x)=\|D_3x\|^2$, every such solution satisfies
$J_3(x+h)=J_3(x)+J_3(h)\ge J_3(x)$.

For $T=10$ the fixed triples are $(1,2,4)$ and $(10,14,19)$.
[Witnesses.lean](Jerk/Witnesses.lean) clears the quintic by 5040 and
checks all five equations and $J_3=169/42$. The rational verifier
independently solves the normal equations and interpolates the six samples.

## Jury boundary

Additive jerk damping does not enlarge the stable step size on a quadratic
bowl in the zero-momentum recurrence studied here. For curvature $L>0$,
step $\eta$ and backward jerk coefficient $\gamma\ge0$, the update
$x_{t+1}=(1-\eta L)x_t-\gamma(x_t-3x_{t-1}+3x_{t-2}-x_{t-3})$
has characteristic polynomial

$$
P(z)=z^4+(\eta L-1)z^3+\gamma(z-1)^3.
$$

Strict stability requires $P(-1)=2-\eta L-8\gamma>0$, so the upper
bound on $\eta$ can only decrease from $2/L$. At $\eta L=39/20$ and
$\gamma=3$, the ascending coefficients of $20P$ are
$(-60,180,-180,79,20)$. Lean proves the endpoint identity and the
failure of $|a_0|<a_4$. The product of root moduli is 3, so at least
one root lies outside the unit circle.

The rational Schur test scans $\eta=j/400$ for $1\le j\le800$ with
$2^k\gamma_k=1$. All three orders have the same last stable grid point
for each tested curvature. These grid maxima approximate the boundary.
The 32,768-fold selectivity and exact quadratic preservation concern denoising.

## Reproduction

Lean 4.36.0 uses only Init. The arithmetic proofs transfer identities
from natural-number pairs to Int. VerifyAxioms.lean covers all 88 theorems,
each with an empty dependency set. The 90 rational checks regenerate
D3_JERK_PRINCIPLE_CERT.json deterministically.

```sh
flock /tmp/lean_build.lock lake build
flock /tmp/lean_build.lock lake env lean VerifyAxioms.lean
flock /tmp/lean_build.lock lake env leanchecker --fresh Jerk
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
sha256sum -c SHA256SUMS
```
