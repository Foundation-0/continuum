# Latent codec duality

Ahraz Arifuddin

A boundary codec preserves a trajectory when the encoder $E$ and decoder $D$
satisfy $DE=I$ and the encoded step $B$ satisfies $BE=EM$. Induction gives
$DB^tE=M^t$ for every horizon $t$. The encoder may add redundant coordinates.
The certificate appends a fifth coordinate equal to the sum of the first four
and uses $B=EQD$.

Inserting a projection $P$ after every step gives $(PM)^t$. On initial
states in the image of $P$, agreement with $M^t$ at every horizon is
equivalent to $PMP=MP$. Commutation with an idempotent $P$ suffices.
If two distinct inputs have the same projected first step, every subsequent
deterministic readout assigns them the same value. No such readout can
recover an injective $M^t$ on both inputs.

## Rotation and rank

Take $Q=\operatorname{diag}(R,R)$ with
$R=\frac15\left(\begin{smallmatrix}3&-4\\4&3\end{smallmatrix}\right)$,
$P=\operatorname{diag}(1,0,1,0)$ and $z=(1,0,1,0)^\top$.
Then $Q^\top Q=I$ and

$$
\|Q^t z\|^2=2,\qquad \|(PQ)^t z\|^2=2(9/25)^t.
$$

At step 12 the energy ratio is $59604644775390625/282429536481>200000$.
The vector $(4,3,0,0)^\top$ maps to $(0,5,0,0)^\top$ under $Q$ and to
zero under $PQ$. The image of $PQ$ is exactly the visible plane. Each
visible pair has an explicit preimage, and subsequent steps multiply the
pair by $3/5$. Thus the projected rank is two at every positive horizon.
A deficient input or output codec can also destroy information at a boundary.

Two controls isolate the role of the dynamics. Rotating only the hidden
coordinates fixes the visible plane pointwise. Taking $M=P$ gives identical
trajectories even though the core itself loses two coordinates.

## Other exact witnesses

| Experiment | Result |
| --- | --- |
| Grid spacing $1/16$, initial value 1, drive $1/32$ | Ties round upwards. Repeated rounding adds error $t/32$. A single final rounding has error at most $1/32$ and is exact at step 16. A drive of $1/16$ gives zero error throughout. |
| Gain $3/2$, initial value $1/16$ | The first rounding residual is $1/32$. Later residuals are nonnegative, giving error at least $(3/2)^{t-1}/32$ for $t\ge1$. |
| Core cost $d^2$, codec pair cost $2dV$ | With $d=64$ and $V=32768$, the per-step to boundary cost ratio is $1025t/(t+1024)$. It equals 1 at step 1 and $1025/2$ at step 1024. These are operation counts. |
| Prior $(4,3,2,1)/10$, diagonal gains $(1/2,1,2,5)$ | Two steps give $(4,12,32,100)/40$. Channel four beats the prior winner by a factor of 25. Selecting channel one initially leaves channel four at zero forever. Recovery percentages refer to this single witness. |
| Unit grid, initial value 1, twenty disturbances of $1/8$ | Continuous accumulation ends at $7/2$. A digital repeater stays at 1. At the tie $4/8$ and above it at $5/8$, the repeater ends at 21. |

## Proofs and reproduction

The package uses Lean 4.36.0 and only Init. Rational identities use cleared
denominators. In `Rotation.lean`, `Q` and `QT` store the integer numerators
of the rotation and its transpose. State and squared energy denominators
after $t$ steps are $5^t$ and $25^t$. `Rounding.lean` uses half-grid units
for neutral drift and grid indices for expansion. `Costs.lean` compares
ratios by cross multiplication and stores twice the score operator.

The 158 audited theorems comprise 113 study results and 45 arithmetic
lemmas adapted from [CaelisCayleyTriangle](../caelis-v1/lean/CaelisCayleyTriangle.lean).
`Core.lean` treats operator equality pointwise. `Audit.lean` prints every
theorem's dependencies. The audit script compares all empty reports with
the source declarations and fails on missing entries or nonempty reports.

Run from this directory with the pinned toolchain, leanchecker and Python
3.10 or later.

```sh
(cd lean && lake build && lake env leanchecker --fresh LatentCodecDuality &&
  lake env leanchecker --fresh LatentCodecDuality.Audit)
./check_audit.sh
python3 -I -B verify_latent_codec_duality.py
python3 -I -O -B verify_latent_codec_duality.py
python3 -I -B -W error verify_latent_codec_duality.py
sha256sum -c SHA256SUMS
```

The standard-library verifier performs 263 checks with integers and exact
fractions. It computes ranks by elimination and compares binary matrix
powers with direct iteration. Each successful run rewrites
`LATENT_CODEC_DUALITY_CERT.json` deterministically.
