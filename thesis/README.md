# Thesis: On Relational Perception

[`continuum.md`](continuum.md) is the research framework behind this repository: the essay "On Relational Perception: A Framework for Reading the Continuum". It is a research program, not a result. The site at <https://foundation-0.github.io/continuum/> grades it as *Proposed*.

## Status of the claims

The essay mixes three kinds of statement, and the text labels each one:

- **Known results**, cited where they appear: Cantor's theorem, the Yoneda lemma, Tomita–Takesaki modular theory, Čech obstructions, the Kibble–Mermin classification of defects, the JKO Wasserstein gradient flow, the Crooks–Seifert entropy-production formula, adjunctions and adjoint equivalences, Ryu–Takayanagi, log-periodic expansions, Lawvere's fixed-point theorem and Lambek's lemma.
- **Hypotheses and conjectures**, marked as such: that the four transformations of Section II organize measured telemetry across domains, the thermal time hypothesis, emergent space from entanglement, S-duality in general, and recursive closure $\mathcal{X} \simeq F(\mathcal{X})$.
- **Proposals**: the observer quotient, the commutation defect $\delta_{\mathrm{emg}}^{(k)}$ as a test for real abstraction levels, the compression map $\mathfrak{T}_k$, and the program in Section IV.

Nothing in this directory is executed or checked by CI. The audited instruments that test specific claims live in [`periodic-table-invariants/`](../periodic-table-invariants/README.md) and [`studies/`](../studies/).

## Provenance

The essay was distilled from a working session and first proposed in pull request #1 as `continuum.md` (SHA-256 `516f6080563f223a4d8da437d37aaff479988f08f9079bfa48116cbb4fdc3150`, commit `8d3e7345`). This version differs from that file as follows:

- It restores the four display equations that the earlier file had dropped (the observer-invariant limit, entropy production, the commutation defect and level compression), and adds a fifth for the modular flow.
- It puts all mathematics in `$…$` or `$$…$$` so GitHub renders it.
- It relabels the cross-domain telemetry claim in Section II as a working hypothesis.
- It corrects or qualifies six mathematical statements: adjunctions versus exact translations, observation methods as a monoid with a well-defined limit, noise versus cohomological obstruction, the typing of the level-compression formula, Lawvere's theorem versus Lambek's lemma, and the faithful normal state required by Tomita–Takesaki together with the thermal time attribution.
- It narrows several scope statements: Wasserstein gradient flows, topological defects versus elementary particles, multifractal spectra and IFS attractors, the Yoneda lemma and the countability of symbol systems.

The session transcript and the Google Docs exports from pull request #1 are not part of this repository.
