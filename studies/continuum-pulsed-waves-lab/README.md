# Continuum Pulsed-Wave Empirical Laboratory

Iterating non-commuting mathematical transformations in pulsed sequences across an empirical continuum $X \in \mathbb{R}^{N \times d}$ ($\mu = \frac{1}{N}\sum_{i=1}^N \delta_{x_i}$, moment operator $S = \frac{1}{N}X^\top X$) does not behave like a single static preconditioner: it acts as a discrete dynamical system whose commutators, determinants, and spectral fixed points split the parameter space into distinct phases. This study implements seven continuum wave operators, tests single-shot, Lie–Trotter, symmetric Strang, and braided wave trains against matched nulls (`B = 200`) across five statistical continuums (`C1`–`C5`), and cross-checks the underlying algebraic laws with a zero-shared-code exact-$\mathbb{Q}$ (`fractions.Fraction`) oracle.

## Seven Continuum Wave Operators

All operators live in [`pulsed_waves/operators.py`](pulsed_waves/operators.py) with pure CPU NumPy/SciPy float64 execution (`< 150 MiB` peak RSS) and zero bare `assert` statements:

1. **`W_a` (Wishart Möbius Whitening Pulse):** $X \mapsto X (S + a I_d)^{-1/2}$, inducing the exact eigenvalue recurrence $f_a(\lambda) = \frac{\lambda}{\lambda + a}$ and exact one-parameter fractional semigroup $f_a^{(\alpha)}(\lambda) = \frac{\lambda}{a^\alpha + \frac{1 - a^\alpha}{1 - a}\lambda}$ ($\frac{\lambda}{1 + \alpha \lambda}$ at $a = 1$). Its continuous generator $\dot{\lambda} = -\frac{\ln a}{a-1}\lambda(\lambda - (1 - a))$ undergoes a transcritical bifurcation at $a_c = 1$: alive equalization ($\lambda_t \to 1 - a$, $\kappa_t \to 1$) for $0 < a < 1$, critical $1/t$ algebraic decay at $a = 1$, and exponential extinction ($\lambda_t \sim a^{-t}$) coupled with a frozen incomplete-equalization floor $\kappa_\infty(a) = \frac{\lambda_{\max}(a - 1 + \lambda_{\min})}{\lambda_{\min}(a - 1 + \lambda_{\max})} > 1$ for $a > 1$.
2. **`D` (Heteroscedastic Diagonal Energy Scaling):** $X \mapsto X \operatorname{diag}(d_j^\alpha)$, modeling spiked and log-normal anisotropy.
3. **`Q` (Isometric Mixing Pulses):** Exact rational chained Cayley $SO(d)$ rotations built from `(15/17, -8/17)` Pythagorean blocks ($\det Q = +1$), exact rational 3D Cayley rotations $Q = (I-K)(I+K)^{-1} \in SO(3)$, Sylvester–Walsh Hadamard $H_m$ ($\det = \pm 1$) and block-local $I_b \otimes H_m$, exact rational circulant weighing matrices `CW(28, 16)` ($W/4$) and `CW(52, 36)` ($W/6$, touching all `13/13` 4-blocks), and improper reflections $R \in O(d)\setminus SO(d)$ ($\det R = -1$).
4. **`P_sphere` (Hyperspheric Radial-Angular Lift):** $x_i \mapsto x_i / \max(\|x_i\|_2, \epsilon)^\alpha$, projecting nonzero empirical mass onto $S^{d-1}$ at $\alpha = 1$ while preserving $0 \mapsto 0$.
5. **`Pi_perp` (Inductive Background/Hub Orthoprojector):** $X \mapsto X(I_d - \alpha W^\top W)$ with orthonormal rows $W \in \mathbb{R}^{k \times d}$ fit strictly on training/reference splits (zero test leakage).
6. **`G_sinkhorn` (Log-Mass Gauge / Symmetric Vande-Vate Sinkhorn Pulse):** Log-domain doubly-stochastic row/column energy balancing (inductive frozen column gauge + per-row normalization) and inductive dual-potential kernel hub debiasing.
7. **`A_asym` (Asymmetric Sign-Preserving Rational Soft-Barrier):** $A_{c,\beta,\alpha}(z) = \frac{z}{1 + (\alpha/c)z}$ for $z \ge 0$ and $\frac{z}{1 - (\alpha\beta/c)z}$ for $z < 0$; strictly monotone, sign- and zero-preserving, bounded, exact over $\mathbb{Q}$, and an exact composition semigroup $A_\alpha \circ A_\gamma = A_{\alpha+\gamma}$.

## Experiments (`C1`–`C5`) and What Fails Honestly

- **`C1` (Spiked Heavy-Tailed Wishart, $\kappa_0 = 1000$):** Verifies the $a_c = 1$ bifurcation to `7.11e-15` max eigenvalue error across $a \in \{0.05, 0.15, 0.50, 1.00, 1.50\}$, confirms exact $O(d)$-equivariance `[W_a, H_32] = 0` (`2.90e-15`), and demonstrates that pulsing non-commuting `(A_asym o W_0.15)^4` reaches `15.69 dB` 3-bit uniform SQNR (`+13.74 dB` over raw, `+6.94 dB` over best single-shot, `p = 0.0149` vs `B = 200` matched-length random-order nulls; reversed order loses `-1.44 dB`).
- **`C2` (Cross-Block vs Block-Local Spikes, $d = 52 = 13 \times 4$):** On weighted 3-bit quantization, scale-before-rotate `(X D) Q` beats broken `(X Q) D` by `+12.20` to `+12.84 dB` on `CW(52, 36)` (`0.00 dB` on isotropic controls). `CW(52, 36)` outperforms block-local `I_13 (x) H_4` and `B = 200` random block-$O(4)$ nulls (`p = 0.0050`) on cross-block Walsh/burst spikes (`15.64 dB`, crest `3.87` vs `7.55`), while inverting cleanly on CW-aligned adversarial spikes (`10.00 dB` vs `12.88 dB` / `13.69 dB`).
- **`C3` (Chiral $SO(3)$ Multi-Cluster Manifolds):** Unsigned Cayley–Menger $e_3(S)$ is reflection-blind (`0.0` mirror gap, `0.483` test accuracy). Pure-angular third-order tensor cumulant signatures retain `1.000` held-out accuracy (`p = 0.0050`) across `Cayley SO(3)` and `P_sphere o Cayley SO(3)` pulses, whereas improper reflections $R^t$ ($\det = -1$) induce exact period-2 chirality inversion (`0.000` at odd $t$, `1.000` at even $t$), radial-only chiral channels collapse under `P_sphere`, and aggressive Wishart whitening induces isotropic $S \to (1-a)I$ Krylov degeneracy even while preserving `100%` of geometric triple-product signs.
- **`C4` (Inductive Document Corpus Retrieval, `0` Test Leakage):** Supports live evaluation against any `epistemic_rag_graph.v1` SQLite corpus via `--sqlite-path` plus a built-in deterministic planted-hub synthetic corpus for public CI. On a 426-document real corpus (`297` train / `129` held-out test, `d = 48`), fixed `Pi_perp o P_sphere` saturates identically at `t = 1` (`1.76e-15`), single-shot `W_0.15 -> P_sphere` improves MRR (`0.2034` vs `0.1972` raw), and `Pi_perp` / braided pulses substantially reduce Hub Gini (`0.7761 -> 0.5721`) and raise `r_eff` (`6.44 -> 32.80`), but pulsing beyond `t = 1` lowers out-of-sample Recall@5 (`0.1013 -> 0.0744`) by amplifying noisy tail singular modes—contrasting sharply with the planted-hub synthetic control (`R@5: 0.250 -> 0.448`) where background hubs are strictly orthogonal to topic signal.
- **`C5` (Dynamical Stability, Limit Cycles, and Splitting Order):** Maps fixed points, critical $1/t$ decay, exponential extinction (`W_1.50`, `Pi_perp o Q_haar`), exact measure 2-cycles (`P_sphere o Q_swap o D`, `s_d2 = 6.4e-17`), and a Grassmann resonant 2-cycle cavity (`Pi_perp o H_8` with $\dim(W^\perp \cap H_8 W^\perp) \ge d - 2k$). Confirms Strang $O(\Delta t^2)$ vs Lie–Trotter $O(\Delta t)$ scaling on both linear flows (`2.0001` vs `1.0007`, `1046x` gain at $M=128$) and nonlinear Wishart–diagonal flows (`1.9884` vs `1.0268`, `458x` gain), shows that embedding an unsymmetrized sub-product collapses 3-op Strang back to `1.0403` while 5-stage palindromic nesting restores `1.9905`, and measures the $O(1/M)$ Zeno energy-retention law for fine-step `(Pi_perp o Q^{1/M})^M`.

## Reproduction & Verification

```bash
cd studies/continuum-pulsed-waves-lab

# 1. Exact-Q independent oracle (919/919 checks, 0 floats in AST, 3x parity)
python3 -I -B scripts/exact_q_wave_oracle.py
python3 -I -O -B scripts/exact_q_wave_oracle.py
python3 -I -B -W error scripts/exact_q_wave_oracle.py

# 2. Unit, invariant, and R5 must-fail test suite (3x parity)
python3 -I -B tests/test_pulsed_wave_lab.py -v
python3 -I -O -B tests/test_pulsed_wave_lab.py -v
python3 -I -B -W error tests/test_pulsed_wave_lab.py -v

# 3. Fail-closed full verifier + SHA-256 manifest
python3 -I -B verify_pulsed_wave_lab.py
sha256sum -c SHA256SUMS

# 4. Run full C1-C5 laboratory (optional --sqlite-path for a real corpus)
python3 -I -B scripts/run_pulsed_wave_lab.py --n-null 200 --out-json /tmp/lab_out.json
```
