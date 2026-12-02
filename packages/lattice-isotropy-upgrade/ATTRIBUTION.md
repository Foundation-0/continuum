# Attribution and Classical Prior-Art Record

All Lean 4.36.0 proofs and exact-arithmetic Python verifiers in this package are clean-room pure-`Init` implementations with zero Mathlib and zero external Lake package dependencies (`"packages": []`). They formalize and verify the following classical mathematical results:

## Classical Prior Art

- **4D Polytopes and $H_4$ Reflection Geometry:**
  - H. S. M. Coxeter, *Regular Polytopes*, 3rd ed., Dover, 1973 (orig. 1948) (geometry of the $600$-cell $V_{120}$, $120$-cell $V_{600}$, and the $H_4$ Coxeter group).
- **Chebyshev Polynomials, Gauss's Lemma, and Cyclotomic / Niven Rationality Criteria:**
  - C. F. Gauss, *Disquisitiones Arithmeticae*, Leipzig, 1801 (Section II, Art. 42: primitive polynomial content and Gauss's Lemma).
  - P. L. Chebyshev, "Théorie des mécanismes connus sous le nom de parallélogrammes," *Mémoires des Savants étrangers présentés à l'Académie de Saint-Pétersbourg* 7 (1854), 539–568; "Sur les questions de minima qui se rattachent à la représentation approximative des fonctions," *Mém. Acad. Imp. Sci. St.-Pétersbourg* 7 (1859), 199–291.
  - D. H. Lehmer, "A note on trigonometric algebraic numbers," *American Mathematical Monthly* 40 (1933), 165–166.
  - I. Niven, *Irrational Numbers*, Carus Mathematical Monographs No. 11, Mathematical Association of America, 1956.
  - J. H. Conway and A. J. Jones, "Trigonometric Diophantine equations (On vanishing sums of roots of unity)," *Acta Arithmetica* 30 (1976), 229–240.
- **Taylor Series, Machin's Formula, and Constructive Real Analysis:**
  - B. Taylor, *Methodus Incrementorum Directa & Inversa*, London, 1715 (Taylor series expansions for $\cos$, $\sin$, and $\arctan$).
  - J. Machin (1706), published in W. Jones, *Synopsis Palmariorum Matheseos*, London, 1706 ($\pi / 4 = 4 \arctan(1/5) - \arctan(1/239)$).
  - Archimedes of Syracuse, *Measurement of a Circle* (*Kyklou Metresis*, c. 250 BCE) ($223/71 < \pi < 22/7$).
  - E. Bishop, *Foundations of Constructive Analysis*, McGraw-Hill, 1967; E. Bishop and D. Bridges, *Constructive Analysis*, Springer, 1985 (regular Cauchy sequences for constructive reals).
- **Spherical 4-Designs, Elastic Isotropy, Golay Code $G_{24}$, and Leech Lattice $\Lambda_{24}$:**
  - C. Zener, *Elasticity and Anelasticity of Metals*, University of Chicago Press, 1948 (cubic elastic Zener anisotropy ratio $A = 2 C_{44} / (C_{11} - C_{12})$).
  - M. J. E. Golay, "Notes on digital coding," *Proceedings of the IRE* 37 (1949), 657 (binary Golay code $G_{23}/G_{24}$).
  - J. Leech, "Notes on sphere packings," *Canadian Journal of Mathematics* 19 (1967), 251–267 (24-dimensional Leech lattice $\Lambda_{24}$).
  - P. Delsarte, J. M. Goethals, and J. J. Seidel, "Spherical codes and designs," *Geometriae Dedicata* 6 (1977), 363–388.
  - B. B. Venkov, "On even unimodular extremal lattices," *Proceedings of the Steklov Institute of Mathematics* 165 (1984), 47–52; "Réseau et designs sphériques," in *Réseaux euclidiens, designs sphériques et formes modulaires*, Monogr. Enseign. Math. 37 (2001), 10–86.
  - E. Bannai and E. Bannai, "A survey on spherical designs and algebraic combinatorics on spheres," *European Journal of Combinatorics* 30 (2009), 1392–1425.
  - J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer, 1999 (Ch. 4, 10: root lattices $D_n, E_8$, extended binary Golay code $G_{24}$, and minimal shell $\Lambda_{24}(4)$).
- **Schur Complements, Discrete Dirichlet-to-Neumann (Steklov) Operators, and Cyclotomic Rings:**
  - I. Schur, "Über Potenzreihen, die im Innern des Einheitskreises beschränkt sind," *Journal für die reine und angewandte Mathematik* 147 (1917), 205–232.
  - W. Steklov, "Sur les problèmes fondamentaux de la physique mathématique," *Annales scientifiques de l'É.N.S.* 19 (1902), 455–490.
