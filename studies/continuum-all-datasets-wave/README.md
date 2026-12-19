# Continuum transformation wave

This CPU study applies the same operators to nine ordered clouds in seven domains. It asks which measurements survive changes of coordinates, which distinguish the observed order from permutations and when low-rank coding benefits from modular wraps.

[Measurements and adjusted p-values](RESULTS.md) · [Rate–distortion curves](fixtures/pareto.svg) · [Machine-readable results](fixtures/results.json) · [C interface](csrc/continuum_wave.h)

## Universal continuum invariants

The rational oracle checks five families of identities. Each discrepancy is exactly zero on its finite cases. The real-data audit checks numerical accuracy separately. Across nine clouds, the maximum relative Z10 error was 4.04 × 10⁻¹⁴, the largest absolute change in PR/d under Haar rotation was 1.89 × 10⁻¹⁵ and every midpoint and spectral check passed.

For empirical comparisons, the reporting threshold is at least seven wins among the eight original stream labels. D5b adds a ninth test to **every** Holm family. D4a uses the full 135M replay here. Counts describe this sample. Shared algebra gives no evidence of a common physical mechanism.

| Measurement | Original eight | With frames | Interpretation |
|---|---:|---:|---|
| Radial anisotropy | 8/8 | 9/9 | Independent column permutations raised PR/d |
| CAT distance | 8/8 | 9/9 | The first two regimes were more separated than after reordering |
| Lag coherence | 8/8 | 9/9 | Spectral shape distinguished the recorded order |
| Hermite cubic | 8/8 | 9/9 | Panel reconstruction distinguished order and both linear comparisons were positive |

## Domain-specific boundaries and obstructions

| Comparison | Original eight | With frames | Where the comparison fails |
|---|---:|---:|---|
| Quadratic map | 5/8 | 6/9 | Clean gains were negative on D1, D2 and D3 |
| Paired quadratic advantage | 0/8 | 0/9 | No positive panel advantage cleared the adjusted threshold |
| Fixed wrap | 1/8 | 1/9 | Only D7 beat both budget baselines |
| Haar axis sparsity | 0/8 | 0/9 | No excess over rotations |

The cubic clean gain on D2 was only 0.0013%. Its permutation result concerns **order**, with no significance test for that small gain over linear smoothing. At the quadratic stopping probability, the quadratic map had lower spiked error than the cubic on every stream in this single corruption draw. The change in theoretical real cotype upper bound from 3024 to 32 is a factor of 94.5. Prediction gains are measured separately.

At fixed rank two, D2 relative squared error rose from 0.54734 to 0.55804 with wraps, costing 712 extra bits. D4b rose from 0.04700 to 0.11594 for 311 extra bits. Both adaptive fits chose zero wraps within those payloads, reaching 0.36157 and 0.02455. One-bit scalar quantization still won on D2. On D7, gains and losses summed to 75.26 times the magnitude of the net log-volume change. Directed gaps retain both contributions.

## Reproduce the checks

From this directory on Linux with Python 3.12, Make and GCC or Clang with checked 128-bit integer support, run

```sh
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
make -j2 check
printf '4 2\n1 1\n1 -1\n-1 1\n-1 -1\n' | build/wave
```

The CLI reads N, d and N × d numbers and emits the radial diagnostics, volumes and row-major Z10 matrix as JSON. The shared library exposes the complete bank. Tests compile strictly with C11, run ASan and UBSan, compare three isolated rational runs byte for byte and replay [12 × 4 extracted summaries](fixtures/sections.json) with only the standard library. Each summary stores means of twelve consecutive sections and four interleaved column groups, rounded in units of 1/256. CI checks the recorded full-cloud decisions and recomputes small-cloud invariants. It also checks that `inputs.lock.json` agrees with every hash in the recorded results. A full extraction requires the local inputs described next.

### Full replay: inputs are pinned, and some are not public

**The full nine-stream replay cannot be run from this repository alone.** It reads local inputs that are not committed here. Several are restricted, and six are not yet pinned (see below). [`inputs.lock.json`](inputs.lock.json) lists every file the replay reads. For each it gives the path relative to its base directory, the expected SHA-256, whether it is public or restricted, and where to get it. It also lists the expected SHA-256 of each extracted table. Only relative paths and hashes are committed, never data.

`make replay` enforces the lock twice:

1. **Before reading anything,** [`scripts/inputs_lock.py`](scripts/inputs_lock.py) hashes every listed input. The run stops with `FAIL` if an input is missing, does not match its pin, or has no pin yet. Imported code (verge, math0) is checked before it is imported.
2. **After each stream is extracted,** its table hash, and its passage, token and weight hashes where present, must equal the measured run's values in [`fixtures/results.json`](fixtures/results.json). Any difference stops the run.

`make inputs` prints the same report without running anything.

| Status | Inputs | How to obtain |
|---|---|---|
| Public, pinned and checked upstream | D3 e5-small tokenizer and weights, D4a SmolLM2-135M config, tokenizer and weights, D5 verge (9 modules), D6 math0 `mzv.py`, D7 Jing Fang table | URL and revision in the lock. D5, D6 and D7 were re-extracted from these sources and match the recorded tables bit for bit. |
| Restricted, pinned from the measured run | D2 catalog, D3 lexicon panel, D4b two result files, D5b `path.npz` | Held by the Foundation-0 maintainers. Hashes are those the measured run recorded. |
| **Not yet pinned** | D1 three MaleCNS feather tables, D3 QDL catalog and discipline-text tree, D4a Bayt README | The measured run recorded only derived hashes for these (row counts, passage and token hashes, tables). Until a maintainer pins them, `make replay` stops. |

To pin the remaining inputs, a maintainer with the reference data runs the command below. It fills only null pins. It refuses to write if any existing pin is missing or differs. It never changes an existing pin. Then run `make replay`. Step 2 shows whether the newly pinned files reproduce the measured tables before the lock is committed.

```sh
python3 -I -B scripts/inputs_lock.py --root "$CONTINUUM_DATA_ROOT" --model-dir "$CONTINUUM_MODEL_DIR" --record
```

To replay, set `CONTINUUM_DATA_ROOT` to a directory containing `hf-datasets`, `Projects` and `.cache/huggingface/hub`, or pass `--root`. Set `CONTINUUM_MODEL_DIR` to the SmolLM2-135M files from revision `93efa2f097d58c2a74874c7e644dbc9b0cee75a2`. The lock requires them. The reader imports the pinned verge and math0 code, so use the pinned revisions in the lock. The measured replay used Python 3.12, NumPy 2.5.5, PyArrow 26.0.1 and tokenizers 0.23.3. No script downloads weights. Without `CONTINUUM_MODEL_DIR` the reader would use two layers of the cached 360M model instead. That is a distinct comparison, not a replay of these results. It runs only with `--unlocked`, which skips both checks, prints a warning and marks the output `"input_lock": "bypassed"`.

```sh
make inputs
make replay
python3 -I -B scripts/tables.py build/replay/results.json > build/replay/RESULTS.md
python3 -I -B scripts/pareto.py build/replay/results.json > build/replay/pareto.svg
```

The measured replay took 17.75 seconds. Peak Linux VmHWM was 443,464 kB, below the 1,048,576 kB limit. Per stream, 512 draws of each family including auxiliary tests took 0.037–0.429 seconds (1.880 seconds summed over streams). Z10 took 4.65–113.39 µs and was slower than NumPy eigh on D4a, D5 and D5b. Timings include the C binding or NumPy call, vary by host and are excluded from equality checks.

## Inputs and order

[Extraction code](scripts/clouds.py) records shapes, axes and hashes of the ordered little-endian float64 tables. Arrow IPC reads one batch at a time with a single CPU worker. Embedding lookups seek individual rows. The results retain aggregate diagnostics and omit raw rows, tokens, weights and body identifiers.

| Stream | Shape | Ordered sample |
|---|---:|---|
| D1 | 512 × 16 | MaleCNS v1.0 weighted hubs with soma coordinates, ranked by soma z |
| D2 | 2,421 × 14 | wave9 TESS/Gaia catalog, increasing orbital period |
| D3 | 384 × 16 | Heritage text in QDL category and discipline order. 192 catalog records and 192 text excerpts, including al-Bīrūnī, Ibn al-Nafīs and al-Ṭūsī. Pooled multilingual-e5-small embedding sub-bands and separate Bayt root-spelling trigram counts |
| D4a | 384 × 32 | Bayt README tokens, 16 split-half rotation pairs from head zero in the last layer. Values supply lag and low-frequency power per layer and head. All 210 projection matrices have row-wise four-bit relative reconstruction losses |
| D4b | 90 × 6 | SmolLM2-135M recorded diagnostics by layer and KV head, plus the aggregate projection loss report |
| D5 | 500 × 16 | Five verge families, 100 cases each by shape and prestress. Each row samples the minimum Bloch eigenvalue at 16 phases |
| D5b | 793 × 16 | incentre-lattices path frames, cell and scatter Gram entries, volume and radii |
| D6 | 331 × 16 | Primitive a + b = c, c ≤ 1600, quality ≥ 0.78, by log c and quality. Radical and valuation features, with a separate Hoffman double-shuffle rank check modulo 127 at weights 2–9 |
| D7 | 60 × 10 | Jing Fang pitch and calendar table in transmitted order, preserving seven string discrepancies |

D3 measures a lexical embedding proxy. Its trigram matches do not infer morphology. Ordering features such as period or height can themselves make a sequence predictable. Sorting, case enumeration and temporal order have different interpretations.

### Directed ablation on D1

We streamed 25,568,639 weighted body-pair records, 211,577 body annotations and 1,835,518 neurotransmitter predictions. The graph selects the strongest 736 visual projection, 263 intrinsic central-brain and 25 descending bodies with located somata. Of 41,784 induced edges, 39,047 had assigned source polarity. The presynaptic convention assigns positive sign to acetylcholine and negative to GABA and glutamate. Receptor context can change the latter. Unknown sources are excluded.

BFS starts at the visual inputs. Backward edges numbered 2,991 (7.66% of reachable edges). Dropping those alone retains 29,705 lateral edges, so we also test strict depth increase. [The stationary walk](scripts/feedback.py) uses contact weights, 15% restart at inputs and forced restart at sinks. Loop current sums absolute net flux over unordered physical pairs inside strongly connected components. Skewness uses presynaptically signed flux differences oriented by soma z. These are model ablations. All shortest input paths survive by construction.

| Arm | Edges | Cyclic nodes | Loop current | Skewness | Descending reached |
|---|---:|---:|---:|---:|---:|
| Full recurrent | 39,047 | 989 | 0.54029 | −3.720 | 25/25 |
| No backward edges | 36,056 | 986 | 0.42107 | −4.452 | 25/25 |
| Strict feedforward DAG | 6,351 | 0 | 0 | −10.210 | 25/25 |

## Operator and inference protocol

1. **Caelis and Z10.** Center each column and scale by population deviation, retaining constant columns as zeros. Detect identity sample or population covariance before radial projection with ε = 10⁻⁸. The Faddeev–LeVerrier trace recurrence uses a common orthogonal basis. Omitting each eigenvalue in the generating polynomial evaluates the adjugate tower without subtractive loss, in O(Nd² + d³) overall. Compare the Thomson quadratic at λ = 1/2 with a direct Cholesky solve. Whitening uses only the ridge 0.001, a row-sum upper bound, two degree-ten Landen/AGM sign maps with five positive poles each and Cholesky solves. The spectral decomposition for the tower is independent of whitening.
2. **Smoothing.** Sample up to 512 equally spaced rows and restandardize. At t = 6, periodize the nearest-neighbor walk's geometric resolvent on the cycle so symmetry survives removal of the diagonal and renormalization. This joins the endpoints even on nonperiodic streams. At both p = 1/7 and p = 2/8, sort each column once and integrate gaps against both upper-tail potentials and the linear tail. Compare to projection onto constant sequences. Report relative ℓ₁ error against the clean target and a seeded independent 5% ±8-standard-deviation spike stress. Cotype ratios divide squared ℓ₁ displacement plus t times mean squared one-step edge distance by the Cesàro mean over steps 1 through t. Only the full resolvent is used for theorem checks, including the sixfold anchor bound, G/W ≤ 2 and the 20-direction complex projection with upper bound 52.
3. **Coding.** RMS-normalize up to 128 equally spaced smoother rows and round at f = 8. Fit integer outer products with five alternating bounded least-squares updates, giving Z = UV/2ᵇ. Compare plain fits with fits that remove multiples of 2ᑫ. Sweep r in {0,1,2,4,8,d} capped at d, b in {2,3,4,6,8}, q in {1,2,3,4}. Charge 32 bits plus (m+d)r(1+⌈(q+b)/2⌉). For K nonzeros add 23 + K(⌈log₂(md)⌉ + w), where w includes sign. Admit a wrapped candidate only for strictly lower integer squared residual than the best affordable plain fit. The fixed arm uses (2,3,2). Scalar baselines store mean magnitude at one bit or peak at 2–10 bits. SVD32 stores both factors with singular values folded into the left factor. These are modeled payloads. The robust cut-rank theorem assumes a shared-index product and exact flattening rank. The oracle checks that case. Substitution of the 95% energy rank on real clouds yields only a diagnostic.
4. **CAT geometry.** Split the ordered table into consecutive thirds A, C, Z, leaving the remainder in Z. Add 0.01 I to each second moment. For half-log generalized eigenvalues, report mean positive and negative parts and RMS length. Integrate the tail exactly between its breakpoints, then check the geometric midpoint inequality, midpoint volume drift and arithmetic chord inflation.
5. **Spectra.** Clip standardized values to ±4, multiply by four and round. For four zero-padded shifts, diagonal sums of the integer Gram give Bartlett-tapered lag coefficients. Checked fraction-free LDL finds the largest integer g with Gram ≥ gI. The normalized bound is g divided by lag-zero energy. The grid minimum is descriptive. The D5 phase-order calculation also sums all 500 traces along the recorded phase grid, giving a lower margin of 0.28820. The PSD certificate concerns the autocorrelation polynomial, with no inference of continuous mechanical stability.
6. **Nulls.** Seed `xoshiro256**` separately per stream. Group A shuffles each column independently and flips one fair sign per column, testing high radial anisotropy and low fixed wrapped error. Group B permutes joint rows, preserving the global Gram while testing high CAT distance, high squared normalized lag energy and low clean reconstruction error on an evenly spaced panel of up to 64 rows. Paired error uses cubic minus quadratic on identical permutations. Group C uses Gaussian QR with positive diagonal for Haar O(d), testing low ℓ₁/Frobenius ratio. Rotation-invariant PR/d is a drift check.

Each one-sided p-value includes ties within 10⁻¹³ and adds one to both exceedances and draws. Holm correction runs separately for each statistic across all nine streams. The floor is 1/513 raw and 9/513 ≈ 0.017544 for the smallest adjusted p. A WIN requires adjusted p < 0.02 and directional z ≥ 2. A failed material comparison gives OBSTRUCTION even when the permutation test detects structure. Cubic and quadratic require positive clean and spiked gains over their own linear controls. The fixed code must beat the best affordable plain and scalar options. Paired superiority also requires a positive observed advantage. Otherwise the result is NULL. The comparison is exploratory across statistics.

## Sources and scope

The [rational oracle](scripts/exact_q_continuum_wave_oracle.py) checks polynomial coefficients, median expectations, flatness inequalities, reconstruction energies, commuting log-height laws and exact Gram decisions. It tests finite examples. The definitions follow [Caelis](https://github.com/Foundation-0/continuum/tree/c45ea8a37de5318deda4c415bf488cded68f6358/studies/caelis-continuum-inversion-v1), [hist0ria](https://github.com/Foundation-0/hist0ria/tree/1baa646c6a93734420ef6eb13a73a97872a53742/benchmarks_wave3), [math0](https://github.com/Foundation-0/math0/tree/306b407ffa05f583bb1910aa9dc69b709109688a/dec12_engines), [verge](https://github.com/Foundation-0/verge/tree/b422c9a18c282e6933b99b51443a0f3564487e34/verge), the [OpenAI mathematics preprints](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints) on metric Markov cotype, arithmetic tensor geometry and adelic comparison, the [sharp flatness study](https://doi.org/10.5281/zenodo.24833486) and the [flyking-pro graph intervention](https://github.com/h1neolzr7f/flyking-pro).
