<!-- SPDX-License-Identifier: MIT -->
# Attribution

Copyright (c) 2026 The KahlerSchurPTKrein authors. Released under the MIT License (see `LICENSE`).

SPDX coverage: every Lean (`.lean`), Python (`.py`), TOML (`lakefile.toml`) and Markdown (`.md`) file carries an `SPDX-License-Identifier: MIT` header in its first lines. `lake-manifest.json` (JSON has no comment syntax) and `lean-toolchain` (a single toolchain identifier read verbatim by `elan`) cannot carry a header and are covered by `LICENSE`. `LICENSE` is the MIT license text itself.

## Prior art (mathematics, not code)

No third-party code is included. The formalized results build on, and in several cases restate, classical work:

- A. Albert, *Conditions for positive and nonnegative definiteness in terms of pseudoinverses*, SIAM J. Appl. Math. 17 (1969).
- Ostrowski's quotient formula for Schur complements (A. M. Ostrowski, early 1970s); D. E. Crabtree and E. V. Haynsworth, *An identity for the Schur complement of a matrix*, Proc. AMS 22 (1969).
- D. Carlson, E. Haynsworth and T. Markham, *A generalization of the Schur complement by means of the Moore-Penrose inverse*, SIAM J. Appl. Math. 26 (1974).
- W. N. Anderson Jr. and G. E. Trapp, *Shorted operators II*, SIAM J. Appl. Math. 28 (1975).
- Yongge Tian, papers on rank/inertia and quotient formulas for generalized Schur complements (2004-2010).
- J. P. Provost and G. Vallee, *Riemannian structure on manifolds of quantum states*, Comm. Math. Phys. 76 (1980).
- V. Bargmann, *Note on Wigner's theorem on symmetry operations*, J. Math. Phys. 5 (1964) 862-868 (the three-point Bargmann invariant <u|v><v|w><w|u> used for the octahedron product).
- A. Mostafazadeh, *Pseudo-Hermiticity versus PT symmetry*, J. Math. Phys. 43 (2002); J. Bognar, *Indefinite Inner Product Spaces* (1974).
- E. H. Bareiss, *Sylvester's identity and multistep integer-preserving Gaussian elimination*, Math. Comp. 22 (1968) (background only: no Bareiss elimination is formalized or implemented here; the bundle checks supplied scaled LDLᵀ certificates).
