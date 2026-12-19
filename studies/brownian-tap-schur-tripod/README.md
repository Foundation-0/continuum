# What survives when we forget the interior of a chain?

Ground one end of a resistor chain and use cumulative resistance as a clock.
If we keep only a few voltages, we can eliminate every other node from the
conductance matrix, or sample Brownian motion at precisely those times and
invert its covariance. We get the same matrix.

For any ordered taps with times $0=u_0<u_1<\cdots<u_m$, write
$D=\operatorname{diag}(u_a-u_{a-1})$, $(\Delta x)_a=x_a-x_{a-1}$ with
$x_0=0$, and $G_{ab}=\min(u_a,u_b)$. For the grounded chain $K$ and the
complement $I$ of the taps $T$,

$$
K_{TT}-K_{TI}K_{II}^{-1}K_{IT}=G^{-1}=\Delta^\top D^{-1}\Delta.
$$

[Clock.tap](TapTripod.lean) eliminates the hidden rows of the full inverse
identity. The same elimination minimises the energy over all hidden voltages,
so even if the chain continues beyond the last tap, that tail contributes
nothing. With one tap at time $u$ the grounded response is the scalar $1/u$.
This extends the [Thomson study](../thomson-schur-resistance-gram/) to
arbitrary ordered taps and positive real resistances.

## Where the entropy bound enters

For a Gaussian shift $v$, the energy $E=v^\top G^{-1}v$ is the squared
Cameron–Martin norm. The finite Gaussian Onsager–Machlup action relative
to zero is $E/2$. What gives us a budget $H$?

$$
H-E\ge 0 \iff
\begin{pmatrix}G&v\\v^\top&H\end{pmatrix}\succeq0.
$$

This is the real scalar case of the Schur argument in
[KahlerSchur.lean](../../packages/kahler-schur-ptkrein/KahlerSchurPTKrein/KahlerSchur.lean),
which clears denominators over Gaussian integers. Already at one unit step
$v=2$ exceeds a budget of $1$. A steady-state thermodynamic uncertainty
relation for non-Gaussian currents needs additional dynamical assumptions.

Nor does positivity fix a metric. For the Bures distance take
$P=\mathrm{diag}(4,1)$, $Q=\mathrm{diag}(1,4)$, their midpoint $M=9I/4$
and $Z=\begin{pmatrix}5&3\\3&5\end{pmatrix}/2$.
The CAT(0) midpoint inequality would give
$1/2=d_B^2(M,Z)\le 10-\sqrt{82}-1/2$, yet $\sqrt{82}>9$.
These physical and geometric interpretations are outside the Lean proofs.
The rational verifier checks the Bures example exactly: the midpoint
formula, the eigenvalues $4$ and $1$ of $Z$, and the trace and determinant
of $\sqrt{P}Z\sqrt{P}$ reduce the failure of the midpoint inequality to
$82>81$.

## Four points suffice

A centre and three unit arms give leaf distances two. Polarising the squared
path distances at the centre forces $G=2I-\mathbf1\mathbf1^\top$.
The squared norm of the sum of the three leaf vectors would be $-3$.
So even these four points in a metric tree cannot embed isometrically in
Hilbert space. The determinant is $-4$.

Which quantity goes into the squared-distance slots of Cayley–Menger matters.
Squaring those unit-arm path distances gives determinant $-32$.
Putting effective resistance itself in those slots for arms of resistance
$1,1/2,1/3$ gives $4/3$. Here the leaves can lie on orthogonal axes with
radii equal to the square roots of their arm resistances. This
Cayley-Menger contrast repeats the result already proved in pure Init in
the [Thomson study](../thomson-schur-resistance-gram/). The tripod
obstruction and the bordered Gram test also appear in the
[Schur-Green study](../schur-green-information-bessel/); the two studies
cross-reference each other and neither imports the other.

## Reproduce

This study uses Mathlib, not pure Init. The 22 Lean theorems are expected
to depend only on `[propext, Classical.choice, Quot.sound]`, and CI fails
if any theorem reports an axiom outside that set. Run in this directory
with Lean and Mathlib 4.36.0.

```sh
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
python3 -I -B verify_tap_tripod.py
python3 -I -O -B verify_tap_tripod.py
python3 -I -B -W error verify_tap_tripod.py
```

The independent rational check solves the hidden voltage equations on all
120 chains of one to four steps over $\{1/2,2/3,3/2\}$. It checks every
nonempty tap set (1,434 in total), testing the augmented determinant below,
at and above the energy in each case.
