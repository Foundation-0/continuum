# Next problems

Author: Ahraz Arifuddin

Each item below starts from an exact statement proved in this study and ends in
a test that could kill it. They are written backwards from the form we expect
these results to take once they are routine: a certificate over a number field
or a cone that a short program rechecks, rather than a floating-point estimate
with an error bar.

1. **Coefficients of $q_{4a}$ from $y^{13}$ on.** The tail theorems need either
   nonpositive coefficients, decreasing ratios, or $|a_n|\le Cn^5$. The source
   reports floating values through $y^{16}$. Converting those four to exact
   rationals, or proving a pole-order bound at $y=1$ from the structure of the
   fourth-order kernel, would turn the conditional interval into an
   unconditional one. *Kill:* any $a_n>0$, any ratio $a_{n+1}/a_n>2.0896$, or
   $|a_n|/n^5>0.5596$ for some $n\ge13$.

2. **The same tail question for piece (b).** The loop-kernel piece has exact
   coefficients through $y^{10}$ and a reported value $-1.500(3)$. The verifier
   here applies unchanged. *Kill:* the prefix through $y^{10}$ plus the ratio
   bound fails to contain $-1.500(3)$.

3. **Reflection identities beyond $\mathcal N=4$.** The unit property followed
   from $z(y)+z(1/y)=2$. Other free-field contents give $z(y)+z(1/y)=c$ with
   $c$ set by the vector letters. Whenever the Hagedorn level equals $c/2$ the
   polynomial is palindromic and the roots are reciprocal pairs. *Kill:* a
   field content with $z(y_H)=c/2$ whose Hagedorn root is not an algebraic
   unit.

4. **Rank-$k$ realizability.** For one edge three vertices suffice; for a
   bundle at one contrast four suffice and three can fail. Asking the same
   question for the full response at several contrasts, or for the bundle's
   whole $k\times k$ Schur response rather than four scalars, should raise the
   vertex count with $k$. A first guess is $k+2$. *Kill:* a rank-2 response
   that is realizable at all but not on four vertices, or a family whose
   minimum vertex count does not grow with $k$.

5. **Joint contrasts.** The bundle interval holds at one contrast. Two
   contrasts measured on the same network constrain each other through the
   Möbius structure of each rank-one piece. *Kill:* a pair of gains, each
   inside its own interval, that no single network produces jointly.

6. **Sharp tests for the 175 unresolved matrices of PR #67.** Theorem 4 of the
   analysis says which of them the stored data can decide: exactly those whose
   stored spectrum has $\sum_{\lambda<0}\lambda^2\ge\rho^2$ while
   $\lambda_{\min}>-\rho$, which needs two or more negative eigenvalues. Running
   the criterion on the stored matrices gives the exact split between
   recoverable abstentions and forced ones. *Kill:* none of the 175 has two
   negative stored eigenvalues, in which case the existing guard pair already
   decides everything the enclosure allows and the gain here is nil for that
   family.

7. **A rational guard for mode orientation.** For a symmetric $2\times2$ matrix
   the traceless part is a plane vector of Frobenius length $\sqrt{\Delta/2}$,
   $\Delta=(B_{11}-B_{22})^2+4B_{12}^2$, and the lower eigenvector sits at half its
   angle. A perturbation of Frobenius norm at most $\rho$ turns that vector by
   $90^\circ$ or more, which is what a mode swap needs, only if
   $\Delta\le2\rho^2$. So $\Delta>2\rho^2$ is a rational certificate that every
   $H$ in the enclosure selects the same mode as $B$. Applying it to the 48
   orientation probes of PR #67 separates ties forced by the data from ties
   made by the solver. *Kill:* one of the nine reported ties has
   $\Delta>2\rho^2$, in which case that tie was produced by the solver rather
   than allowed by the data.
