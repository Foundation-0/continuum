# Reproducing the φ pilot

Read [FINDINGS.md](FINDINGS.md) for the short verdict and [PHI_KEYSTONE_CONTINUUM_REPORT.md](PHI_KEYSTONE_CONTINUUM_REPORT.md) for proofs, source locators, controls and scope. [DESIGN.md](DESIGN.md) records the test choices made after source inspection. No external data files or network calls are needed to verify the results with the listed tools installed.

## Run locally

Use this directory on Linux with Python 3.11 or newer, a POSIX shell, GNU coreutils, Lean 4.36.0 and the matching `leanchecker`. The recorded Python run used 3.14.8. The Lean script selects `leanprover/lean4:v4.36.0` through elan and calls `$HOME/.local/bin/leanchecker`. Lean imports only `Init`.

```sh
cd studies/phi-keystone-continuum
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
./replay_python.sh
./replay_lean.sh
sha256sum -c SHA256SUMS
```

`replay_python.sh` recomputes the complete JSON under `-I -B`, `-I -O -B`, `-I -B -W error` and `-I -O -B -W error`. Each byte stream must match [receipt.json](receipt.json). It also checks rejection of a same-length modification in a temporary directory. [python_replay.txt](python_replay.txt) records the four hashes. The verifier independently exercises 20 certificate mutations, checks rejection of division by zero and rejects bare assertion statements or floating-point literals in its source.

`replay_lean.sh` compiles [PhiKeystone.lean](PhiKeystone.lean) to a temporary directory, checks the per-theorem axiom output and runs `leanchecker --fresh --verbose PhiKeystone`. A fresh replay includes the imported environment and can take a few minutes. [lean_replay.txt](lean_replay.txt) records the version, source hash, axiom output and successful exits. The kernel proves the polynomial obstruction for a transcendental evaluation. The classical transcendence of real π is an external theorem.

For a single quick check run the following with the exported environment above.

```sh
python3 -I -B -W error verify_phi_keystone.py --check
```

Without `--check` the verifier writes the canonical JSON to standard output. Neither replay script modifies the sealed files. The manifest covers every delivered file except itself. It verifies byte integrity and provides no third-party signature.

## Reading the receipt

* `bases` contains the target and five controls, indexed by `phi`, `pi`, `e`, `sqrt2`, `silver` and `rho`. The `interval_90` bounds have denominator $10^{90}$. Other real intervals have denominator $10^9$. They enclose the true value from both sides. Exact algebraic relationships are proved separately.
* `words` gives integers 1 through 10 with exactly 30 fractional places. `d_one` uses fractional places alone. `stopped` records exact zero residual by place 30. `cf` includes the integer part. Inverse coefficients are in ascending powers.
* `timing.gaps` uses $0\le j<N$ and lists the minimizing denominator $q$, nearest integer $p$ and bounds for $|q\beta-p|$. `norm_min` weights by $q$ through 256. `register` assumes eight raw bits. `packing` uses 12 unit directions.
* `gold` and `silver` list $g_1$ through $g_{48}$ and denominator periods. `plastic.orbits` uses rows $[p,q,\text{preperiod},\text{period}]$. `language.extra_columns` counts sums requiring zero, one or two additional fractional columns. `queue.reset_coefficients` uses ascending powers of the burst marker.
* `rejected` lists the rejection predicates triggered within the run. There is no claim of comprehensive fault coverage, device execution or novelty.
