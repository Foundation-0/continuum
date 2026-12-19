# When should a sign test abstain?

At 45°, the orbital matrix has a block with diagonal entries $1+2^{-54}$ and off-diagonal entries $1-2^{-54}$. Both round to 1 in binary64. The stored matrix is singular, yet the exact determinant is $1/450359962737049600$. The distinction matters because an exact calculation on the rounded entries can only certify the rounded problem.

For the grounded Kuramoto four-cycle, the determinant at $+2^{-51}$ is $-9/56294995342131200$. Dividing by the leading minor $39/25$ gives the Schur margin $-3/29273397577908224$. Reversing the perturbation makes the matrix positive definite.

## What the certificate uses

Clear a common positive denominator $D$. The elementary symmetric coefficient of order $k$ scales by $D^k$, preserving its sign. Starting with $B_0=I$, compute

$$
T_k=A B_{k-1},\qquad e_k=\operatorname{tr}(T_k)/k,\qquad B_k=e_k I-T_k.
$$

The characteristic coefficients alternate in sign relative to $(1,e_1,\ldots,e_n)$. Count changes in the latter sequence, skipping zeros, to bound the number of negative roots. The characteristic coefficients bound the positive roots. In degrees two and three the two bounds sum to at most the degree, so both are exact when the real nonzero roots exhaust it.

The Lean proof takes the Descartes bounds and root count as hypotheses. It proves tightness, sign stability in degree three and the concrete identities by reduction. The spectral theorem and the general derivation of the recurrence are outside its scope. The matrix routines expect real characteristic coefficients. Use the Hermitian constructors for inertia. Zero negative roots gives PD, all negative gives ND, and a mixture gives indefinite. A zero determinant or negative discriminant gives ABSTAIN.

## What the signs lose

* The equilateral charge Hessian has a repeated positive root. At the exceptional point the nonzero Jordan block squares to zero and every eigenvector lies on one line.
* The broken PT example gives $t^2-2t+4$. Both invariants are positive, yet the discriminant is $-12$ and the roots are $1\pm i\sqrt{3}$.
* Reflect the last column of the frame. The determinant changes from 6 to −6 while $XX^T$ stays fixed. Any function of this Gram matrix therefore loses handedness.

## Reproduce

Run from this directory with Lean 4.36.0 and Python 3. The Lean module imports only Init. The independent rational calculation checks the final recurrence residual and recomputes each determinant by permutations.

```sh
flock /tmp/lean_build.lock lake build
flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh HermitianDescartesAbstain
python3 -I -B verify_abstain.py
python3 -I -O -B verify_abstain.py
python3 -I -B -W error verify_abstain.py
```
