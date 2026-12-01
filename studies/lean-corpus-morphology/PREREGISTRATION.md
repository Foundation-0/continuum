# Pre-registration: name-free morphology of the Lean theorem corpus

**Status when written:** committed before any Foundation-0 theorem statement was exported, parsed or read.
The commit that adds this file is the hash of record (Aletheia Gate 8).

## 1. Question

The continuum essay (`thesis/continuum.md`) proposes that knowledge should be organised "by shared
mathematical morphology … as well as by discipline", and that "what is real is the invariant that
survives every change of net". If that has merit *for our own formal output*, then theorems that
were proved in separately named projects, about separately named subjects, should share structure
that survives when every author-chosen name is removed.

This study asks one narrow, measurable version of that:

> After every non-logical name is stripped, do statements recur across independently named units
> of the pure-`Init` Lean corpus more than scrambled surrogates do, and in forms that Lean's own
> core library does not already contain?

It follows Aletheia's Own-Terms-First rule (`aletheia/spec/LAWS_AND_GATES.md` §1.1): Phase 1 below
tests the pattern on the raw corpus with pinned nets, nulls, a held-out set and a second
instrument. Comparison with existing mathematics is Phase 2 and is kept separate.

## 2. Corpus (pinned by rule, `units.json`)

- **Unit.** A directory that holds a `lakefile.toml` with no `[[require]]`, or a directory of `.lean`
  files outside any lake root. Directories named `tests`, and `notes/pinned-sources`, are excluded,
  as is any file that imports `Mathlib`, `FormalConjectures`, `Lean`, `Std`, `Batteries` or `Aesop`.
  The rule reads paths, lakefiles and `import` lines only.
- **Sources and commits.** `Foundation-0/aletheia`, `cave-expedition`, `continuum` at the heads of
  this session's checkouts; `Foundation-0/math0@df559baf` and
  `Foundation-0/formal-claims-audit@6b1347dd`, which are the commits the `ground0` ledger anchors.
- **Discovery set D (5 units):** the five packages the `ground0` ledger indexes
  (`kahler-schur-ptkrein`, `pi-packing-covering-dichotomy`, `schur-steklov-galois`,
  `strassen-spectrum-dsi`, `boltzmann-lumpability-metashield`).
- **Held-out set H (57 units):** every other unit the rule yields (evidence tracks and studies).
- **Control corpus C:** all theorems of Lean 4.36.0's own `Init` library, which every pure-`Init`
  file sees and which this project did not write. Its units are the root namespaces.
- **Excluded by the rule:** `math0/lean` (266 files, depends on Mathlib, Lean 4.33.1).
- **Build gate.** Each unit is copied to a scratch directory and compiled from scratch with Lean
  4.36.0. A unit that does not compile cannot be read by instrument K and is reported, not repaired.
  Known at registration time: 60 of 62 units compile; the two `math0/studies/integer-mult/…/formal`
  units do not.

## 3. Instruments

- **K (kernel).** `instrument/KernelDump.lean` exports the kernel term of every declaration from the
  compiled `.olean` files; `instrument/morphology.py` analyses it. Binder names never leave the
  exporter.
- **S (surface).** `instrument/surface.py` reads `.lean` source as text. It shares no code with K and
  never runs Lean.
- **Theorem population.** Kernel constants of kind `theorem` declared in the unit's own modules,
  excluding any name with a component that starts with `_` or is one of the recursor/auxiliary
  components, and any name ending in an auto-generated suffix (`morphology.in_population`). For S:
  every `theorem` / `lemma` whose statement ends at a top-level `:=`.
- **Quantified statements.** K: the explicit view of the statement contains at least one bound
  variable. S: the statement binds at least one name. Closed computations such as `f 3 = 7` are
  outside the confirmatory population, because after name-stripping they all look alike.

## 4. Canonical forms (the nets)

Explicit view: implicit and instance arguments of constant-headed applications are erased and
`OfNat` numerals become literals.

- **N2 "schema"** — every constant outside the pinned logical core
  (`morphology.LOGICAL_CORE`: `Eq Ne HEq And Or Not Iff True False Exists`, the `Bool` connectives,
  `decide`, `ite`/`dite`/`cond`, `BEq.beq`, `bne`) becomes a positional placeholder; every literal
  becomes `#`. Two statements share an N2 form exactly when one is the other with its non-logical
  symbols renamed.
- **N1 "typed shape"** — as N2, but `Init` constants keep their names and literals keep their
  values; only constants the unit itself declares are abstracted.
- **Motif** — the N2 form of any non-leaf subterm of a statement with 12 to 60 nodes, taken as an
  open term (variables bound outside it are renumbered by first occurrence). Statements of more
  than 4000 nodes are left out of the motif statistic and counted. The floor of 12 was set on the
  control corpus before registration: on two pseudo-sets of `Init` namespaces it holds the
  scrambled-surrogate sharing rate at or below 3% (floors of 7 and 10 gave 6% to 12%) while the
  observed rate stays at 15% and 42%.
- **Surface schema (S)** — the token sequence of the statement with numerals as `#` and every token
  outside `surface.KEEP` as a positional placeholder.

Axes covered: `instrument` (K, S), `quantization` (N2, N1), `scale` (statement, motif).

## 5. Statistics

For a set X (D or H), over its quantified theorems:

- **H1 — statement scale.** `R_spec(X)` = the fraction whose N2 form also occurs in a *different
  unit of X* and does **not** occur among the N2 forms of `Init` theorems.
  Companions: `R_spec^N1(X)` (same, but the cross-unit match must hold in the finer N1 form) and
  `R_spec^S(X)` (instrument S, excluding surface schemas found in the `Init` sources).
- **H2 — motif scale.** `M_spec(X)` = the mean, over units of X with at least 20 motifs, of the
  fraction of the unit's distinct motifs that occur in another unit of X and not among the motifs of
  `Init` theorem statements.

Excluding every form `Init` already states is the signal-over-control rule: a shape Lean's core
library has (commutativity, associativity, monotonicity, …) is generic and earns nothing.

## 6. Nulls and controls

- **Tier-4A (IID).** Non-core application heads are permuted among head positions, and all other
  non-core leaves among leaf positions, across the whole set. Skeletons and pooled label
  frequencies survive; nothing else does.
- **Tier-4B (spectrum-preserving).** The same permutation, but inside each statement, so each
  statement keeps its skeleton and its own label multiset.
- 99 surrogates per null, per statistic, per set. Seeds are
  `sha256("lean-corpus-morphology/v1/<statistic>/<set>/<null>/<k>")`. One-sided exact p-value
  `(1 + #{null >= observed}) / 100`.
- **Positive control (instrument sensitivity), measured on the control corpus before
  registration:** plain cross-namespace recurrence of quantified `Init` theorems is `9704/25113`
  (38.6%) under K/N2 and `5660/23079` (24.5%) under S. Both exceed the pinned floor of `1/10`, so
  the instruments can see shared structure where it is known to exist.

## 7. Decision rule

Per-test alpha `1/40`; eight p-values (2 statistics × 2 sets × 2 nulls), so the family-wise bound is
`1/5 <= 1/4`.

**H1 passes** iff, in D **and** in H:
`R_spec >= 1/10`; `R_spec^N1 >= 1/20`; `R_spec^S >= 1/10`; both p-values `<= 1/40`; both null means
`<= 1/20`; and `R_spec - null mean >= 1/20` for both nulls.

**H2 passes** iff, in D **and** in H: `M_spec >= 1/10`, with the same four null conditions.

**Verdict:** `PHASE1_PASS` if both pass; `PHASE1_PARTIAL` if exactly one passes, or a statistic
passes in one set only; `NOT_SHOWN` otherwise. Every failing clause is reported.

## 8. What a pass would and would not mean (fixed in advance)

A pass says: name-free structure recurs across separately named units, beyond scrambled
surrogates, in forms Lean's core library lacks. It does **not** say the continuum thesis is true of
physical reality. Three confounds cannot be removed with this corpus and are stated now so they
cannot be discovered later as excuses or rescues:

1. **Authorship.** The units were written by one team with one toolchain and shared habits.
   Recurrence may be house style or copied scaffolding. In H, several units are successive tracks
   of one line of work; the statistic does not separate these.
2. **Selection.** The team chose what to formalise, and the thesis guided the choice.
3. **A theorem corpus is not telemetry.** The essay's hypothesis concerns measured data. Formal
   statements can show how our own results are organised, not how nature is.

Whatever the verdict, novelty defaults to `N0` (Law 4) until Phase 2 and an outside reading.

## 9. Exploratory analyses (reported, never counted toward the verdict)

Census by unit and kind; recount of the ledger's declared theorem totals and axiom profile from the
compiled artefacts; unit-by-unit match matrix; the largest cross-unit schema families and whether
discovery-set families reappear in the held-out set; recurrence by dependency depth; definitions
that are identical across units up to renaming (content hash over kernel terms); and, for at most
three candidate families, an attempt to state one general theorem in Lean and derive both instances
from it. Phase 2 then names the surviving families in standard terms and grades them against
Gate 5 (typed objects, explicit map, exact identity, predictive transfer).

## 10. What the analyst had seen when this was written

Repository READMEs, the Aletheia specification, the thesis essay, directory and file names, line
counts, `import` lines, and the tail of two compiler error messages from the two units that fail to
build. No theorem statement of any unit had been exported, parsed or read. The instrument code was
developed against the control corpus (`Init`) and a seven-declaration synthetic file only.

## 11. Deviations

Any change to instrument code or to this plan after the registration commit is listed in
`REPORT.md` with its reason and its effect on every number it touches.
