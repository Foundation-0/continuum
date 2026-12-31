# Collective synchronisation: exact operator statements

This directory holds a machine-checked study of how groups of oriented agents stay aligned. It covers spin dynamics on graphs, damped waves, delayed feedback, nearest-neighbour graphs, far-field expansions, phase locking and wavefront schedules. The subject is mathematics only; nothing here is fitted to observations of birds.

Start with `PURE_MATH_OPERATOR_MAP.md` to use a result, or `FINDINGS.md` for a one-page summary.

## Files

| File | Content |
|---|---|
| `PURE_MATH_OPERATOR_MAP.md` | operators, hypotheses, thresholds and counterexamples, indexed by theorem name |
| `FINDINGS.md` | summary |
| `lean/AvianSyncPureMath.lean` | 160 theorems with proofs |
| `lean/check.sh` | build, source scan, axiom audit and kernel replay |
| `lean/lakefile.lean`, `lean/lake-manifest.json`, `lean/lean-toolchain` | pinned Lean and Mathlib v4.36.0 |
| `lean_replay.txt` | transcript of the Lean check, with the axioms of every theorem |
| `verify_avian_sync_math.py` | exact rational witnesses and 35 negative controls |
| `oracle_replay.txt` | transcript of the script |
| `SHA256SUMS` | checksums of all files above |

## Reproduce

The script needs only the Python standard library and runs in about a second:

```
python3 -I -B verify_avian_sync_math.py
python3 -I -O -B verify_avian_sync_math.py
python3 -I -B -W error verify_avian_sync_math.py
```

The three outputs are byte-identical, and each run exits with status 0.

The Lean check writes build products next to its sources, so run it on a copy:

```
cp -r lean /tmp/lean_check && cd /tmp/lean_check
lake exe cache get
sh check.sh
```

`check.sh` replays every declaration the theorems depend on into an empty environment. `sh check.sh --full-replay` also replays the imported declarations they never use, which takes several minutes. The archived `lean_replay.txt` records the default replay of the source at `4f0286ae` (SHA-256 `f0952b210d2fccc665880d6820fe3aa06d103a69b547e32e7e3b45964b1ac1ef`). The current Lean source has SHA-256 `012b124c06fdef60e0bae0669cb90c3387614720d612a894ac79b30bc913b578`; the only changes are two docstrings. This is not a new replay of the current source. The additional replay of unused imports was not completed. No CI workflow currently builds the study. The archived `oracle_replay.txt` has one mechanically relabelled line (C49) to correct the description of its unchanged check; it is not a newly generated replay. The archived results otherwise remain byte-identical.

Checksums:

```
sha256sum -c SHA256SUMS
```

## Scope

The Lean file is the proof. The script tests finite instances and the algebraic identities behind the theorems, so it can expose a misread statement but does not prove one. Three of its 49 checks use floating point with a stated residual bound.

Section 9 of the operator map lists what is not proved.
