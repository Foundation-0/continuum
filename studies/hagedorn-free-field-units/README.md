# Which free-field Hagedorn polynomials are reciprocal?

For a nonempty free-field content on the unit three-sphere, the thermal Hagedorn polynomial in $y=\sqrt{x}$ is palindromic exactly when there is one vector letter. The same equivalence holds after cancelling denominator factors. Every critical root in this one-vector family is an algebraic unit. The reflection of the $\mathcal N=4$ content fixes the letter convention. [Thermal reflection and the Hagedorn tail](https://github.com/Foundation-0/continuum/pull/83)

Take $D=(1-y^2)^3$ and the scalar, vector and Weyl-fermion numerators $y^2+y^4$, $6y^4-2y^6$ and $4y^3$. If $N$ is their sum weighted by the multiplicities $(n_s,n_v,n_f)$, the thermal condition is $P=D-N=0$. Write $z=N/D$ for the summed single-letter partition function, so the thermal condition is $z=1$. Each letter is positive and strictly increasing on $0<y<1$, vanishes at zero and diverges towards one, so a nonempty sum has a unique critical root in that interval.

Write $P^*(y)=y^6P(1/y)$. The denominator changes sign under this reversal, while the scalar and fermion numerators are fixed and the vector numerator differs from its reversal by $2D$. Thus

$$
z(y)+z(1/y)=2n_v,\qquad P^*-P=(2n_v-2)D.
$$

The leading coefficient of $P$ is $2n_v-1$, so the reversal always uses its true degree. Since $P(1)<0$, the only possible common factors of $P$ and $D$ are powers of $1+y$. These factors are themselves palindromic, so cancellation preserves the equivalence.

For one vector, $P$ is monic with constant coefficient $1$. Each monic irreducible factor over $\mathbb Z$ consequently has constant coefficient $1$ or $-1$. A second reduction comes from dividing by $y^3$ and setting $u=y+y^{-1}$. The critical value of $u$ is the unique root above $2$ of

$$
u^3-(n_s+6)u-4n_f=0.
$$

Over $u>2$, the smaller root of $y^2-uy+1=0$ selects the thermal branch. The verifier checks this reduction by a resultant.

The palindromicity equivalence and the unit statement above hold for all contents. The bounded census and CERT.json cover multiplicities from 0 to 6: the census factors all 342 nonempty contents with $0\le n_s,n_v,n_f\le6$ over $\mathbb Z$ and counts roots on the thermal interval exactly. The 49 one-vector cases have critical degrees $2,3,4,6$ with multiplicities $5,1,9,34$. For example, $(2,1,0)$ gives $\sqrt{2}-1$, $(3,1,0)$ gives $(3-\sqrt{5})/2$, and $(6,1,4)$ gives $2-\sqrt{3}$. The unit property can also occur at other reflection constants. The critical factor for $(2,3,3)$ is $y^3-y^2-3y+1$.

Install SymPy 1.14.0 and run `python3 -I -B verify.py | cmp - CERT.json` from this directory, then `sha256sum -c SHA256SUMS`. [CERT.json](CERT.json) records the irreducible factors, critical factor and field norm for every content. The 2,499 checks produce identical bytes under `-I -B`, `-I -O -B` and `-I -B -W error`, and the run exits nonzero if a palindromicity or unit gate fails.
