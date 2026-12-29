# Third-party files in this repository

The site in `site/` runs on its own engine, written for this repository.
Its only third-party files are three typefaces, vendored as WOFF2 subsets
from the Fontsource builds of the upstream fonts:

| Files | Typeface | Licence |
|---|---|---|
| `site/assets/fonts/anybody-*.woff2` | Anybody (variable width and weight), from `@fontsource-variable/anybody` 6.0.1 | SIL Open Font License 1.1, [`licenses/OFL-1.1-anybody.txt`](licenses/OFL-1.1-anybody.txt) |
| `site/assets/fonts/source-serif-4-*.woff2` | Source Serif 4 (variable, optical size and weight), from `@fontsource-variable/source-serif-4` 5.3.2 | SIL Open Font License 1.1, [`licenses/OFL-1.1-source-serif-4.txt`](licenses/OFL-1.1-source-serif-4.txt) |
| `site/assets/fonts/jetbrains-mono-*.woff2` | JetBrains Mono (variable weight), from `@fontsource-variable/jetbrains-mono` 5.3.1 | SIL Open Font License 1.1, [`licenses/OFL-1.1-jetbrains-mono.txt`](licenses/OFL-1.1-jetbrains-mono.txt) |

`npm test` checks that every font file in `site/assets/fonts/` has its
licence beside it.

Earlier versions of the site ran on Eido, the design language of ML Weft
([Moissanite-Labs/weft-eido](https://github.com/Moissanite-Labs/weft-eido),
Apache-2.0), vendored at commit `be27665255d9aa2553060d275f7d1b1b3306c703`.
It was removed when the page moved to its own engine; the dated audit in
`audits/2026-11-22/` describes the site as it was then.
