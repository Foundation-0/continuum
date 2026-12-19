# The Leech covering angle from 552 contacts

A Euclidean deep hole gives an angle of $\pi/4$ with the nearest direction in the Leech minimal shell. Can one move further away from every shell direction? Yes. The greatest such angle satisfies

$$
4\cos^2\theta_{\rm cov}=\frac32,\qquad
\theta_{\rm cov}/\pi\notin\mathbb Q.
$$

The [existing study](../leech-unconditional-pi-defect) already proves irrationality. Its polar argument puts a **rational** number in $(1,3/2]$. The interval alone would admit the angle $3\pi/10$.

What interested me was whether the upper endpoint could be forced using the same shell moments. Scale a candidate direction to squared length $8/3$ and take a nearest lattice point. The Euclidean covering theorem leaves only three possible nonzero squared lengths. At six, the 552 minimal vectors making the largest projection on that lattice point have transverse second and fourth moments 60 and 18. Their ratio forces the endpoint. Equality identifies all the extremal directions with the directions of the squared-length-six vectors.

[The proof](ANALYSIS.md) uses the classical Euclidean covering theorem as an input for the sharp value. It also gives the separate interval proof without that input, classifies the cyclotomic obstruction for all denominators, and isolates exactly what fails in a signed version of Foster's identity. [Further tests](FUTURE_BACK_UNLOCKS.md) concern stability and the strength of the moment bound.

## Replay

From this directory with Python 3.11 or later, using only the standard library,

```sh
python3 -I -B verify.py | cmp - CERT.json
python3 -I -O -B verify.py | cmp - CERT.json
python3 -I -B -W error verify.py | cmp - CERT.json
sha256sum -c SHA256SUMS
```

The [574 checks](CERT.json) include a monomial proof by symmetry classes, two projections of all 196,560 shell vectors, the exact moment inequalities, cyclotomic orders 1 through 48 and a signed triangle. The verifier checks the arithmetic of the argument. It takes the lattice model and the Euclidean covering theorem from the literature.

## Prior work

N1 for the local certificate. The endpoint and extremal orbit are known from Dutour Sikirić, Schürmann and Vallentin, [The Contact Polytope of the Leech Lattice](https://arxiv.org/pdf/0906.1427#page=4), §3.1. The proof here uses no enumeration of facets. N0 for priority of this particular moment argument.

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., chapters 11 and 23. The latter revises J. H. Conway, R. A. Parker and N. J. A. Sloane, *The Covering Radius of the Leech Lattice* (1982), 261–290.
* D. H. Lehmer, *A Note on Trigonometric Algebraic Numbers* (1933), 165–166. I. Niven, *Irrational Numbers* (1956), Corollary 3.12.
* R. M. Foster, *The Average Impedance of an Electrical Network* (1948), 333–340.
