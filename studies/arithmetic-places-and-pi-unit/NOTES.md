# Working notes

These notes record how the study was done: where each source is, how it was read, which methods worked, which mistakes were made, and what is left. They exist so that the work can be continued without repeating it. The findings are in [`README.md`](README.md). Every computed number is in [`figures.json`](figures.json).

The study was written by an AI agent in one cloud session on 13 December 2026. The session's working files are not kept. Everything worth keeping is in this directory.

## Sources

| Source | How to fetch it | Pinned as | Size |
|---|---|---|---|
| Alpöge statements | `curl -L https://alpo.ge/statements_only.tar.gz` | SHA-256 `8320c39d…8636796` (full value in the README) | 69,913 bytes, 41 Lean files, 7,424 lines |
| OpenAI results | `git clone --depth 1 https://github.com/openai/math` | commit `0a7d702ba75db81ba09de7600adeefcd637588c1` | about 4.3 GB on disk |
| Gravity preprint | `https://arxiv.org/pdf/2611.34924` | version 4, 9 December 2026 | 115 pages |
| Zenodo preprint | `https://zenodo.org/api/records/24616012` returns JSON with the file link | DOI `10.5281/zenodo.24616012` | 29 pages |

None of these files is copied into this repository. The licences of the two archives were not checked.

Fetching, in practice:

- A GitHub page fetched as HTML does not return the file text reliably. `https://raw.githubusercontent.com/openai/math/main/history.md` does.
- The Zenodo record page is HTML. The API address above returns the metadata and a direct link to the PDF.
- `pdftotext -layout paper.pdf paper.txt` gives text that `grep` can search. Formulas come out broken, so read those in the PDF.
- Each download went into its own empty directory. Python that reads a download ran with `-I`, so that a file planted in the download cannot be imported.

## Reading maps

### Alpöge archive

Every file has the same layout: imports, a namespace, the definitions the statement needs, `def Statement : Prop`, and `theorem statement : Statement := sorry`. To read a file, go to `Statement` and work backwards through the definitions it names.

- 40 files start with `import Mathlib`. `ArtinHolomorphy.lean` starts with `module` and `public import Mathlib.…` lines. That is the Lean module system, so the archive needs a recent Lean.
- The shortest files show the style fastest: `ExtendedRiemannHypothesis` (16 lines), `FueterPolyaExplicit` (21), `DedekindConjecture` (26), `EffectiveRoth` (29), `AbcInequalityRationals` (51).
- The longest are `SharpMordellConjecture` (787), `EffectiveFaltingsCosets` (433), `BombieriLangHeights` (428), `ZilberPinkHeights` (397), `VojtaConjecture` (390).
- Explicit constants are defined with `tower h x`, which applies $x \mapsto 2^x$ to $x$, $h$ times. The abc constant is `tower 3 (12 * n + 90)`.
- The README table maps each item of the post to its files.

### OpenAI repository

| Path | What is there |
|---|---|
| `history.md` | Dated announcements. The entry of 12 December 2026 lists the twelve manuscripts. |
| `CONTENTS.md` | All results, grouped into numbered families. |
| `preprints/<title>-<date>/paper.pdf` | The manuscripts. |
| `lean/docs/<family>.md` | For each family, a plain summary and a table from result to Lean statement. |
| `lean/ComparatorChallenges/<Name>.lean` | The statements, each ending in `sorry` by design, with a `.json` beside each. This is the same convention as the Alpöge archive. |
| `lean/OAI/` | The proofs: 210,925 Lean files, 37,706,779 lines. |
| `lean/lean-toolchain`, `lean/lake-manifest.json` | Lean `v4.34.1`, Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. |

Families used in this study, with the statement files to open first:

| Family | Subject | Statement files |
|---|---|---|
| 017 | Irrationality exponent of $\pi$ is 2 | `PiExponent` |
| 382 | Transcendence | `Schanuel`, `PadicSchanuel`, `AlgebraicIndependenceEPi`, `ComplexLogarithms`, `HoffmanBasis`, `ZagierMZV`, `RiemannZetaValues`, `PiPolynomialApproximation` |
| 383 | abc, Vojta, Zilber–Pink | `ClassicalABC`, `EffectiveABC`, `TruncatedVojta`, `EffectiveVojta`, `EffectiveZilberPink` |
| 384 | Riemann hypotheses | `ExtendedRiemannHypothesis`, `HeckeArtin` |

The definitions behind the method are in three manuscripts: "Euclidean geometry in the asymptotic spectrum of tensors" (24 November), "Arithmetic tensor geometry" and "Adelic comparison for tensors and Hodge filtrations" (12 December). Read the introductions of those three before any proof.

Searching the library for unfinished proofs took 15 seconds in total:

```bash
grep -rlw  --include='*.lean' "sorry" lean/OAI | wc -l            # 5 files
grep -rlE  --include='*.lean' "^\s*(private |protected |noncomputable )*axiom\s" lean/OAI | wc -l   # 7 files
grep -rlw  --include='*.lean' "native_decide" lean/OAI | wc -l    # 0 files
```

I read all 14 matching lines. Every one is prose inside a comment. A text search is weaker than a build: it cannot see a `sorry` produced by a macro, and it says nothing about whether the files compile. The library was not built.

### Gravity preprint

| Section | Subject |
|---|---|
| 1 | Introduction and summary of claims |
| 2 | A two-dimensional warm-up (JT gravity) |
| 3 | Phase space of two intersecting light cones, edge modes, matching across regions |
| 4 | Quantization, the algebra of observables |
| 5 | States of a causal diamond. 5.1 the clock, 5.4 discrete area, 5.5 and 5.6 entropy, 5.7 topology and entanglement |
| 6 | The limit of small Planck constant |
| 7 | Open questions, listed by the author |

Read: the abstract, Sections 1, 2, 5.4 and 7, and the acknowledgements. Not read in full: Sections 3, 4 and 6, the rest of Section 5, and the appendix.

### Zenodo preprint

The mass table has 60 rows. Each row gives an input $x$, the energy $E_*(1 + 1/x)$, the nearest measured mass, and the miss in percent. 59 rows parsed from the PDF text. Their stated misses have median 0.0157% and maximum 9.67%. The table also prints, for each particle, the $x$ that would reproduce its mass exactly. The inputs it uses are simple expressions close to those values.

## Methods that worked

These are reusable in other exact studies.

1. **Enclose, then refuse.** $\pi$ is never a number in the code. It is a pair of fractions `(lo, hi)` from an alternating series, where consecutive partial sums bracket the limit. A digit, a floor or a partial quotient is computed at both ends. If the two ends disagree the function raises an error and gives no answer. A two-decimal enclosure is refused in the tests, which shows the refusal works.
2. **Round outward.** `round_out` replaces the bounds by decimal fractions with a fixed number of digits, moving `lo` down and `hi` up. This keeps numerators and denominators short in everything computed afterwards. The whole verifier runs in about 5 seconds.
3. **Two formulas for one constant.** Machin's formula produces the pinned digits. Størmer's formula, which shares no code path beyond the arctangent series, reproduces them in the tests.
4. **Compare logarithms with integers.** To decide whether $\log c_1/\log r_1 > \log c_2/\log r_2$, `log_ratio_greater` brackets each ratio between fractions $p/q$ by comparing $c^q$ with $r^p$. To bound an exponent, check H finds the least $m$ with $(a+2)^{100} < q^m$. No logarithm is ever computed.
5. **Sieve the radical.** `radical_sieve` multiplies each prime into its multiples once. Counting abc triples below $10^4$ then needs no factoring.
6. **Polynomial gcd over the integers.** `pseudo_rem` and `primitive` keep coefficients in $\mathbb{Z}$, so the search over 178,872 polynomial triples uses no fractions.
7. **A null test for a fitted formula.** To test a table that matches data to formula inputs, give the same formula arbitrary targets and the same freedom in its inputs, and count the matches. Then remove the freedom and count again. For the Zenodo table the counts were 188 of 190 and 0 of 190.
8. **Count the same thing two ways.** An early version of check G compared a series with a word count that used the same recurrence, so it could not fail. The count is now a sum of binomial coefficients in the verifier and a direct enumeration in the tests.
9. **A second route in separate code.** `oracle_independent.py` imports nothing from the verifier and reaches the same figures by other methods. For point counts it sweeps $(x, y, a)$ and solves $y^2 = x^3 + ax + b$ for $b$, which fills the counts for all curves over one prime in $p^3$ steps. For heights it clears denominators. For the mass table it uses a third formula for $\pi$ and tries every denominator. It runs in under one second.
10. **Compare item by item.** Totals can hide a mislabelled table. The tests compare the point count of each of the 19,968 curves between the two routes, and a table with the sign of $a$ flipped must fail that comparison.
11. **Test the checker with mutants.** Change one sign or one constant in a copy of the checker and run it. If it still passes, the check has a blind spot. Both blind spots below were found this way by a reviewer.
12. **Grade every claim.** The labels `known`, `claimed`, `checked`, `reading` and `not supported` kept announcements, theorems, computations and interpretation apart.

## Mistakes, kept as warnings

- I pinned base-$\pi$ digit strings from memory before computing them. The strings for 7 and 10 were wrong. Compute first, cross-check by a second method, then pin.
- I pinned $355/113$ as the convergent of $\pi$ with the worst approximation exponent. The computation gave $22/7$.
- A negative control for Mason–Stothers summed the radical degrees of three factors that were not coprime. The sum is only valid for coprime factors. Compute the radical of the product.
- The first version of the note guessed that a new definition would give the integers a derivative. The OpenAI route generalizes the determinant. The guess is still recorded in the README, marked as wrong for that route.
- The first version said the $p$-adic numbers came "two thousand years after the real line". The real line as a number system dates from the 19th century. The text now says magnitude has been in use since Greek geometry.

- The first second route for check D compared only totals: the curve count and the set of traces. A copy that counted $y^2 = x^3 - ax + b$ under the label $(a, b)$ still passed. Six pinned point counts and the curve-by-curve comparison now refuse it.
- The second route accepted any verifier null count at or below its own. It now requires equality, so a change in either direction fails.
- A comment beside the six pinned point counts said each one changes if $a$ or $b$ is negated or the two are swapped. That was false. Negating $a$ moves five of the six, swapping moves four, and negating $b$ moves two. The comment now says what holds, and a test counts the moves. The same false sentence is in the description of pull request 66 and in its commit message.

## Negative results

- Base $\pi$ gives no new number system. It names the same real numbers, makes $2 + 2$ an infinite string, and gives 1 a second expansion.
- The Zenodo mass table carries no information (check I).
- Check H cannot support or weaken the claim that the irrationality exponent of $\pi$ is 2. Any finite list of convergents is consistent with every exponent.

## Review

Pull request 53 was approved and merged on 13 December 2026. The reviewer asked, as a follow-up, for a second route in separate code for checks A, D and I. `oracle_independent.py` is that follow-up.

Pull request 58, which added it, was approved and merged on 15 December 2026. Its reviewer found the two blind spots listed under "Mistakes" by running mutants. Both are closed.

Pull request 66, which closed them, was approved and merged on 16 December 2026. Its reviewer found the false comment listed last under "Mistakes".

## Open tasks

1. **Build the OpenAI proofs for the statements this study cites.** Use the toolchain and Mathlib revision above. Start from one small target, such as the file behind `PiExponent`, to learn the build time. Until this is done every OpenAI row stays `claimed`.
2. **Find a Mathlib revision under which the Alpöge statements compile.** The module syntax in `ArtinHolomorphy.lean` narrows the range.
3. **Compare the two sets of statements.** Both sources state abc, the extended Riemann hypothesis, Vojta's inequality and Zilber–Pink in Lean. Check whether each pair is the same proposition. If a pair matches, a proof from one source settles the other's statement. `AbcInequalityRationals` against `EffectiveABC` is the shortest pair.
4. **Decide the six proposed thesis changes** listed in the README. None is applied.
5. **Reread when the Alpöge definition is published.** Ask the two questions in "What would change this note".
6. **Second routes for the remaining checks.** B, E, G and H have controls and no second route in separate code.
7. **Optional Lean package.** Checks A, E and G are finite identities and could be proved in Lean with no dependencies, in the style of the other packages here. Mason–Stothers is already in Mathlib.
