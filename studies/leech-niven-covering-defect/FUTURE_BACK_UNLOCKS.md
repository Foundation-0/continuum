# How close to a norm-six direction?

The exact argument identifies the extremisers. A stability estimate would tell us what an almost extremal direction determines.

## Keep the slack in the contact inequality

Suppose the largest projection at squared radius $8/3$ is at most $2+\varepsilon$. For $0\le\varepsilon<1/6$, squared lengths four and eight are still excluded by $7/3>2+\varepsilon$ and $13/3>4+2\varepsilon$. For the surviving $v$, $a=\langle y,v\rangle\in[10/3,4]$. The same fourth moment now gives

$$
\frac{(4-a)(3a-8)}{10}\le(4-a)\varepsilon+\varepsilon^2.
$$

Since $3a-8\ge2$, this already yields

$$
\|y-2v/3\|^2=\frac43(4-a)
\le\frac{4\varepsilon^2}{3(1/5-\varepsilon)}.
$$

The coefficient deteriorates towards the cutoff. To improve it, minimise the largest absolute transverse projection among the 552 contacts. The ratio of moments bounds its square below by $3/10$. Equality would force each squared projection to be zero or $3/10$, with exactly 200 nonzero projections. Construct such a direction or rule it out by the contact Gram matrix. A count alone cannot establish realisability.

## Which lattice inputs are indispensable?

To remove the Euclidean covering theorem from the sharp proof one needs a replacement for the nearest-point step. It suffices to certify a lattice point within squared distance two on the sphere of squared radius $8/3$. An exact partition into regions, each assigned one point with a verified distance bound, would do this. A sample of directions cannot rule out a missed region. The interval proof already works without any such partition.

## Where a rational-angle test can stop

For a different shell with only an interval enclosure, first seek a rational Gram description of an active facet. An irrational coordinate in one representation need not prevent rational squared support. If the extremum instead has degree $d>1$, compare its minimal polynomial with the real cyclotomic traces of degree $d$ and isolate the correct root. The order-ten example in the analysis rules out any test based solely on this interval.
