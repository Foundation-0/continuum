# Schur traces, marked Gram matrices, and grounded network controls

Author: Ahraz Arifuddin

Let $K$ be a positive-definite block matrix with blocks $A$, $C$, $D$.
The Schur complement $S=A-CD^{-1}C^{T}$ is the upper block of $K^{-1}$
taken after inversion, and the extension $E$ with $K E=J S$ reproduces
the minimum-energy split: the total energy of $(v,y)$ equals the energy
of $S$ at $v$ plus the energy of $D$ at the displaced hidden coordinate.
Strictness of the hidden pivot identifies the unique minimiser.

Bordering a Gram matrix $G$ with a marked vector $v$ and a scalar $H$
produces a second pivot. The same slack $s=H-v^{T}G^{-1}v$ controls both
the bordered matrix and the residual $G-H^{-1}vv^{T}$: each is positive
semidefinite exactly when $s\ge0$, and their determinants are
$\det G\cdot s$ and $\det G\cdot s/H$. At saturation $s=0$ the bordered
matrix has an explicit kernel vector.

## Formal results

The 30 Lean theorems in `SchurGreenMaster.lean` use only
`[propext, Classical.choice, Quot.sound]` in Lean 4.36.0 with Mathlib.
They cover the Schur trace identity, the energy split and its unique
minimiser, the two pivots of a marked Gram matrix, height rigidity under
translation, restriction to subsets, nested loss across embeddings,
Thomson's square completion for shortest-path flows, and a cycle
decomposition separating the alternate-route correction from the change
of units incurred by squaring. Concrete finite examples verify the
tripod, triangle, and square networks, recover path metrics from
grounded Laplacians, and compare two indicator presentations of the
complete graph $K_4$ whose slacks are $3/16$ and $0$.

## Exact rational checks

`verify_schur_green_master.py` recomputes every identity in exact
rational arithmetic. It runs 15 named networks plus 43 labelled
connected graphs on up to four vertices, over all 558 nonempty tap sets,
checking the Schur trace against the grounded Laplacian, the extension
isometry, the minimum-energy property, both bordered pivots, the
translation minimum, forest expansions of the Green matrix, and the
nested Gram loss across restrictions. Separate controls confirm that the
$K_4$ budget depends on the presentation, that a Gram matrix of
nonnegative features can violate the conductance signs, and that squared
shortest-path distances can fail negative type.

The tripod obstruction and the bordered Gram test also appear in the
[brownian tap study](../brownian-tap-schur-tripod/), where the bordered
test is `Clock.bordered_psd_iff`. The two studies cross-reference each
other and neither imports the other.

The default build prints the axiom dependencies of every theorem through
`VerifyAxioms.lean`. Running the verifier under `python3 -I -B`,
`python3 -I -O -B`, and `python3 -I -B -W error` all exit 0 and print
`PASS`; the script uses no bare `assert` statements.
