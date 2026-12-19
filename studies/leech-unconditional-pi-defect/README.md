# Unconditional Leech Minimal-Shell Spherical Covering pi-Defect

On the unit sphere $S^{23}$, the $196{,}560$ minimal vectors of the Leech lattice $\Lambda_{24}$ pack at the rational multiple $\pi / 3$ of $\pi$, yet their global spherical covering radius $\theta_{\mathrm{cov}}$ cannot be a rational multiple of $\pi$. Earlier packages in this repository (`packages/pi-packing-covering-dichotomy` and `packages/coxeter-pi-dichotomy-nonade`) proved this separation conditional on an unproved spherical design identity and an assumed rational covering extremum (`PiDichotomy.Leech.leech_conditional_spherical_pi_defect` and `CoxeterPiDichotomy.PiDichotomyUpgrade.leech_conditional_spherical_creal_pi_defect`). This study discharges those hypotheses constructively in pure-`Init` Lean `4.36.0` (459 theorems, 382 public, axioms strictly within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`, verified by `leanchecker --fresh`), paired with clean-room integer/rational Python and C11 verifiers that match byte-for-byte.

## Mathematical Argument

In the standard integer scaling where minimal Leech vectors have squared norm $32$, the minimal shell $\Lambda_{24}(4)$ is the disjoint union of $1{,}104$ coordinate pairs $(\pm 4^2, 0^{22})$, $97{,}152$ octad sign vectors $(\pm 2^8, 0^{16})$ supported on the $759$ weight-8 codewords of the extended binary Golay code $G_{24}$, and $98{,}304$ parity-shifted odd vectors $(\pm 3, \pm 1^{23})$ with $\sum v_i \equiv 4 \pmod{8}$.

The proof proceeds through a direct chain:

1. **Exact minimal-shell construction and $Co_0$ transitivity.** The study builds $G_{24}$ from its $12 \times 24$ generator matrix, proves that all $196{,}560$ enumerated vectors are pairwise distinct, antipodal, lie in $\Lambda_{24}$ with squared norm $32$, and span $\mathbb{Q}^{24}$. Explicit lattice automorphisms (cyclic shift and involution generating $M_{24}$, Golay-codeword sign flips, and Conway's sextet involution $\zeta$) act transitively on $\Lambda_{24}(4)$, collapsing every pairwise inner-product sum to the single base vector $u_0 = (4, 4, 0^{22})$.
2. **Spherical 11-design identity and degree-12 sharpness.** Because $\Lambda_{24}(4)$ is antipodal, all odd moments vanish; because $Co_0$ acts transitively, the Sidelnikov even moment sums of degrees $2, 4, 6, 8, 10$ match the exact $S^{23}$ sphere averages over any commutative ring (`Int`, `RatQ`, `CReal`), while degree $12$ strictly separates from the sphere average (`leechShell_pair6_ne`). Evaluating the degree-10 certificate polynomial directly discharges the upstream `hdesign` hypothesis in both `PiDichotomy` and `CoxeterPiDichotomy`.
3. **Constructive polar-polytope rationality and strict covering bounds.** The polar polytope $P^{\circ}(\Lambda_{24}(4)) = \{ w \in \mathbb{R}^{24} : |\langle w, v \rangle| \le 1 \text{ for all } v \in \Lambda_{24}(4) \}$ is bounded and convex, so the squared norm $\|w\|^2$ attains its maximum at an extreme vertex where $24$ linearly independent shell inequalities are tight; Cramer's rule places that maximiser $w^*$ in $\mathbb{Q}^{24}$, and the study proves that every constructive real point $p \in P^{\circ}(\Lambda_{24}(4))$ satisfies $\|p\|^2 \le \|w^*\|^2$. Combining the explicit Type-3 witness $q_{\mathrm{T3}} = (5/24, (1/24)^{23})$ with $\|q_{\mathrm{T3}}\|^2 = 1/12$ and the spherical 8-design polynomial bound $\|w\|^2 < 1/8$ gives
   $$
   \frac{1}{12} \le \|w^*\|^2 < \frac{1}{8}, \qquad 1 < 4 \cos^2 \theta_{\mathrm{cov}} = \frac{1}{8 \|w^*\|^2} = \frac{p_{\mathrm{cov}}}{q_{\mathrm{cov}}} \le \frac{3}{2} < 2.
   $$
   By Niven's theorem (already formalised constructively on `CReal` in `CoxeterPiDichotomy`), a rational value of $4\cos^2\theta$ strictly inside $(1, 2)$ excludes every rational multiple of $\pi$, placing $(\pi/3, \theta_{\mathrm{cov}})$ unconditionally in `.classII_packRational_covDefect`.
4. **Decoupling from the Euclidean deep-hole witness via $24 \times 24$ Cramer certificates.** Two explicit $24 \times 24$ integer simplex matrices certify unique rational polar centres over `CReal` via exact scaled inverses $B A = d I$: the Euclidean deep-hole witness $q_{\mathrm{deep}} = (1/4, 0^{23})$ ($d = 8$, $\|q_{\mathrm{deep}}\|^2 = 1/16$, $4\cos^2 \theta_{\mathrm{deep}} = 2$, $\theta_{\mathrm{deep}} = \pi / 4$) and the Type-3 witness $q_{\mathrm{T3}}$ ($d = 24$, $\|q_{\mathrm{T3}}\|^2 = 1/12$, $4\cos^2 \theta_{\mathrm{T3}} = 3/2$). Because $1/16 < 1/12 \le \|w^*\|^2 < 1/8$, the spherical minimal-shell covering radius strictly separates from the Euclidean deep-hole angle $\pi / 4$.

## Scope Boundary

What is proved unconditionally in this study is the spherical 11-design identity on the $196{,}560$-vector minimal shell $\Lambda_{24}(4)$, the discharge of `hdesign` in both upstream packages, the existence of a rational polar maximiser $w^* \in P^{\circ}(\Lambda_{24}(4)) \cap \mathbb{Q}^{24}$ dominating all $p \in \mathbb{R}^{24}$ (`CReal`), the strict interval $1 < 4 \cos^2 \theta_{\mathrm{cov}} = p_{\mathrm{cov}} / q_{\mathrm{cov}} \le 3/2 < 2$, the Class II $\pi$-defect $\theta_{\mathrm{cov}} \notin \pi \mathbb{Q}$, and exact $24 \times 24$ Cramer uniqueness certificates for both $q_{\mathrm{deep}}$ and $q_{\mathrm{T3}}$.

Questions outside this formalisation are not required for the minimal-shell theorem:

- Pinning down the exact rational value of $4 \cos^2 \theta_{\mathrm{cov}}$ inside $(1, 3/2]$ by enumerating all $\approx 1.197 \times 10^{21}$ facets of $\operatorname{conv}(\Lambda_{24}(4))$. Every rational number in $(1, 3/2]$ yields the same irrational-angle verdict by Niven's theorem.
- Formalising the Conway-Parker-Sloane classification of the 23 orbits of Euclidean deep holes of the infinite lattice $\Lambda_{24}$ in $\mathbb{R}^{24}$, which governs the infinite-lattice Voronoi cell rather than the finite minimal-shell covering on $S^{23}$.

## Lean 4.36.0 Architecture

All modules compile under Lean `4.36.0` with pure `Init` only (no Mathlib, no `Classical.choice`, no `sorry`, no `ofReduceBool`/`ofReduceNat`/`native_decide`/`trustCompiler`). Every one of the `1,990` constants declared across the study modules depends solely on subsets of `[propext, Quot.sound]`, and `leanchecker --fresh LeechUnconditionalPiDefect` exits `0`.

| File | Theorems (public / total) | Role |
|---|---:|---|
| [`LeechUnconditionalPiDefect/SidelnikovTensor.lean`](LeechUnconditionalPiDefect/SidelnikovTensor.lean) | 111 / 111 | Sidelnikov moment tensors over arbitrary `RingView α`, spherical $t$-design identities, and the degree-10 polar norm bound $\|w\|^2 < 1/8$. |
| [`LeechUnconditionalPiDefect/PolarRationality.lean`](LeechUnconditionalPiDefect/PolarRationality.lean) | 64 / 67 | Constructive finite-dimensional polar-polytope vertex rationality over `RatQ`, extension to all `Fin n → CReal`, and exact scaled-inverse Cramer uniqueness (`scaled_inv_cramer_cert`). |
| [`LeechUnconditionalPiDefect/GolayLeechShell.lean`](LeechUnconditionalPiDefect/GolayLeechShell.lean) | 147 / 153 | Binary Golay code $G_{24}$ (`4,096` codewords, `759` octads), all `196,560` shell vectors (`Nodup`, membership, span), and $24 \times 24$ integral Cramer certificates for `qDeepHole` and `qType3`. |
| [`LeechUnconditionalPiDefect/Co0Transitivity.lean`](LeechUnconditionalPiDefect/Co0Transitivity.lean) | 45 / 96 | Explicit $M_{24}$, sign-flip, and Conway sextet automorphisms proving `co0_transitive_on_leechShell`, exact moments `k = 1..5`, and degree-12 sharpness `leechShell_pair6_ne`. |
| [`LeechUnconditionalPiDefect/MainTheorem.lean`](LeechUnconditionalPiDefect/MainTheorem.lean) | 15 / 32 | Ring-polymorphic 11-design theorem, upstream `hdesign` discharge, `leech_unconditional_spherical_creal_pi_defect`, `leech_euclidean_vs_spherical_unconditional_split`, and `nonvacuity_leech_unconditional`. |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | 29 audited targets | Prints `#print axioms` for all 29 headline theorems (`[propext, Quot.sound]` only). |

## Independent Integer/Rational Python & C11 Oracles

Two zero-dependency, zero-float verifiers recompute the entire pipeline from the $12 \times 24$ Golay generator matrix through the $196{,}560$-vector shell, full-shell $Co_0$ preservation, Sidelnikov moments `k = 1..6`, both certificate polynomial identities, and both $24 \times 24$ Cramer certificates:

- [`verify_leech_unconditional.py`](verify_leech_unconditional.py): exact Python integer and `fractions.Fraction` verifier with zero bare `assert` statements.
- [`verify_leech_unconditional.c`](verify_leech_unconditional.c): clean-room C11 verifier (`int64_t` and `__int128`, self-contained SHA-256), compiled cleanly under both `-O3 -Wall -Wextra -Werror` and `-O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined`.
- [`test_leech_unconditional.py`](test_leech_unconditional.py): assertion-free baseline parity check plus 27 non-tautological mathematical mutations (`M01` through `M27`, covering Golay parity corruption, duplicate/invalid shell vectors, false degree-12 design match, broken $M_{24}$/sextet automorphisms, perturbed certificate polynomials, perturbed polar witnesses, and corrupted Cramer matrices), all 27 killed (`100%`) with `0` bytes on stdout and stderr.

Python (`-I -B`, `-I -O -B`, `-I -B -W error`) and C11 (`-O3`, ASan/UBSan) emit byte-identical JSON with `0` bytes on stderr and canonical payload SHA-256 `43f0760a8d2420df6566bfc299679408bacce55088b73d8a01123d9d4029c26b`. Full provenance metadata is recorded in [`verification_receipt.json`](verification_receipt.json) and file checksums in [`SHA256SUMS`](SHA256SUMS).

## Reproduction

```bash
cd studies/leech-unconditional-pi-defect

# 1. File integrity
sha256sum -c SHA256SUMS

# 2. Five-way byte-identical Python (3x -I) & C11 (-O3, ASan/UBSan) parity
cc -std=c11 -O3 -Wall -Wextra -Werror -o /tmp/verify_leech_o3 verify_leech_unconditional.c
cc -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -o /tmp/verify_leech_san verify_leech_unconditional.c
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_leech_unconditional.py > /tmp/py1.json
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_leech_unconditional.py > /tmp/py2.json
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_leech_unconditional.py > /tmp/py3.json
/tmp/verify_leech_o3 > /tmp/c_o3.json
/tmp/verify_leech_san > /tmp/c_san.json
for f in /tmp/py2.json /tmp/py3.json /tmp/c_o3.json /tmp/c_san.json; do cmp -s /tmp/py1.json "$f"; done
rm -f /tmp/verify_leech_o3 /tmp/verify_leech_san /tmp/py1.json /tmp/py2.json /tmp/py3.json /tmp/c_o3.json /tmp/c_san.json

# 3. 27-mutant test suite across all three isolated Python modes (0 bytes stdout/stderr)
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} test_leech_unconditional.py
done

# 4. Lean 4.36.0 build, axiom audit, and kernel replay (requires Lean 4.36.0 on PATH)
lake build
lake env lean VerifyAxioms.lean
# Optional if leanchecker is installed:
# lake env leanchecker --fresh LeechUnconditionalPiDefect
```
