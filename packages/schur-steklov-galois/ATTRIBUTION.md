# Attribution and Clean-Room Prior-Art Record

## 1. Classical Mathematical Prior Art

The formalization in this bundle builds on the following classical theorems:

- **Trigonometric $\csc^2$ sum rules and triangle-wave discrete Fourier transforms:** The identity $\sum_{d \in \{1, 3, \dots, N-1\}} \csc^2(\pi d / N) = N^2 / 4$ and the discrete Fourier series of the piecewise-linear triangle wave are classical.
- **Niven's Theorem (1956):** [I. Niven, *Irrational Numbers*, Carus Math. Monographs 11, MAA, 1956, Cor. 3.12.] The classification of rational values of $2\cos(2\pi / M) \in \mathbb{Q} \iff M \in \{1, 2, 3, 4, 6\}$ is classical (proved here constructively via monic homogeneous Chebyshev polynomials $C_n^{\mathrm{hom}}(p, q)$ over $\mathbb{Z}$).
- **Archimedes' Rational $\pi$ Bounds (c. 250 BCE):** [Archimedes, *Measurement of a Circle*, Prop. 3; T. L. Heath (ed.), *The Works of Archimedes*, Cambridge Univ. Press, 1897.] The rational bracket $223/71 < \pi < 22/7$ is classical.
- **Euler's Odd-Basel Sum (1735) and Cauchy's Proof Method (1821):** [L. Euler, *De summis serierum reciprocarum*, Comment. Acad. Sci. Petropol. 7 (1740), 123–134 (E41); A.-L. Cauchy, *Cours d'analyse*, Note VIII, 1821.] The series $\sum_{j=0}^{\infty} (2j+1)^{-2} = \pi^2 / 8$ and the elementary finite-sum squeeze $\cot^2 \theta < \theta^{-2} < \csc^2 \theta$ are classical.

---

## 2. Prior-Art Attribution: `aquariuslab/aquarius`

Parts of this formalization generalize or independently audit and formalize mathematical statements from the Aquarius project:

- **Project / Repository:** `https://github.com/aquariuslab/aquarius`
- **Website:** `https://aquariuslab.org/`
- **Inspected Snapshot:** branch `main`, commit `689d62f`, Paper Version `1.7.0` (29 November 2026)
- **Zenodo Record:** DOI `10.5281/zenodo.24660792` (concept DOI `10.5281/zenodo.24620018`)
- **Upstream Licensing (from `LICENSE.md` in `aquariuslab/aquarius`):**
  - Paper, figures, scenes, and mathematical data: **CC BY 4.0** (license text: `https://creativecommons.org/licenses/by/4.0/`)
  - TypeScript and Python source files: **MIT**
  - `.lean`, `.cu`, and `.scad` files: **no license grant (`NOASSERTION`)**

### Clean-Room Policy

Because upstream `.lean`, `.cu`, and `.scad` files carry no open-source license grant, **zero** upstream source code (`.lean`, `.py`, `.ts`, `.cu`, or `.scad`) is copied, adapted, or vendored in this repository. Only the mathematical theorem statements from the CC BY 4.0 paper are cited below, and every Lean 4.36.0 pure-`Init` proof and exact-$\mathbb{Q}$ Python verification script in this bundle was written independently from scratch.

### Summary of Audited Upstream Mathematical Statements (CC BY 4.0)

1. **Theorem A2 (`paper.tex:183`):**
   - *Upstream statement:* For a profile $f : [0, 1] \to \mathbb{R}$, vanishing of the boundary flux $\nabla B \cdot \tilde{\mathbf{J}} = \frac{2 J_0}{H} w (u + f(u) - w^2) = 0$ on $\partial\Omega = \{u + w^2 = 1\}$ was claimed to force $f(u) = 1 - 2u$ for all $u \in [0, 1]$.
   - *Independent audit result (`SchurSteklov/AquariusA2.lean`):* At the apex $(u, w) = (1, 0) \in \partial\Omega$, the factor $w = 0$ kills the tangency condition identically, so for every $C \neq -1$ the function $f_C(u) = (\text{if } u = 1 \text{ then } C \text{ else } 1 - 2u)$ satisfies boundary tangency everywhere on $\partial\Omega$ while violating $f_C(1) = -1$. Restricting to interior boundary points ($w \neq 0$) yields an exact equivalence $f(u) = 1 - 2u$, and adding rational sequential continuity along $((n^2-1)/n^2, 1/n) \to (1, 0)$ constructs the repaired conclusion $f(1) = -1$.

2. **Theorem A12(a) (`paper.tex:565-570`, asymptotic verification seam noted at `paper.tex:758`):**
   - *Upstream statement:* For a particle in an even potential $V(q)$ ($V'(q) = k_2 q + k_4 q^3 + \dots$) coupled to linear harmonic bath modes $(X_r, Y_r)$ via $X_r' = \omega_r Y_r v^{-1} - b_r q'$, $Y_r' = -\omega_r X_r v^{-1}$, $q' = j p v^{-1}$, $p' = (\sum_r b_r X_r - V'(q)) v^{-1}$ with $v^{-1} = \alpha (1 - 2\alpha^2 \Delta E_{\mathrm{int}})^{-1/2}$, the departure from the affine ($v^{-1} = \alpha$, $V' = k_2 q$) flow vanishes through $O(\alpha^4)$, yields $\Delta p^{(5)} = F \int_0^s P_\mu$ and $(\Delta q^{(6)})' = j((\mu + F s) P_\mu + F \int_0^s P_\mu)$ where $P_\mu = \frac{1}{2} j(\mu + F s)^2 - F \int_0^s j(\mu + F \tau)\,d\tau$, isolates quartic anharmonicity $k_4$ to $O(\alpha^7)$ in momentum, eliminates the radiation term $-b_r q'$ in the unshifted coordinate $U_r = X_r + b_r q$, and satisfies the variational identities $\chi = 2\int s j - s^2 j = -2 P_0$ and $L_g' = s (j g)'$.
   - *Independent audit result (`SchurSteklov/TaylorJet7A12.lean`):* Derived from first principles in pure-`Init` Lean 4.36.0 via an abstract differential-integral ring (`DiffIntRing R`), coupled order-7 Picard iteration (`solveA12Ode7`), contractivity fixed-point theorem, and concrete instantiation on formal rational power series (`QSeries`), with independent exact-$\mathbb{Q}$ Python verification.

3. **Theorem A17 (`paper.tex:690`, Fixed $N = 12$ Odd-Harmonic Ring):**
   - *Upstream statement:* Explicit $N = 12$ odd-harmonic circulant operator $A_{12}$ with integer eigenvalues $2\min(m, 12-m) + 1$ and exact rational even-block Schur complement $S_{12}$ with first row $[109/21, -8/7, -8/21, -2/7, -8/21, -8/7]$.
   - *Independent generalization (`SchurSteklov/PolyIdentity.lean`, `ConcreteRings.lean`, `GaloisDescent.lean`):* Generalized to all even $N = 2M$ ($M \ge 1$) over arbitrary commutative rings, proving the exact algebraic Schur-matrix rationality classification $S_{2M} \text{ rational} \iff M \in \{1, 2, 3, 4, 6\}$ and isolating $N \in \{8, 12\}$ as the exact strict Galois-descent cases ($A_N$ irrational, $S_N$ rational).
