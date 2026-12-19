# Causal Dual-Timescale Endocrine Gating: Pure-`Init` Lean 4 & Exact-Rational Certification

Author: Ahraz Arifuddin

Memoryless single-threshold gates track clean step jumps immediately, yet chatter on every step under small boundary oscillations and false-trigger on brief glitches. Pairing a fast state with a slow, strictly causal exponential-moving-average broadcast variable and a two-threshold hysteresis deadband eliminates boundary chatter and short-impulse false crossings while preserving prefix causality and discrete Schur–Cohn stability.

## Pure-`Init` Lean 4 Formalization (`CausalEndocrine`)

Built under Lean `v4.36.0` with zero external dependencies (`Init` only), zero `sorry`, and zero axioms (`#print axioms` reports no axioms for all 49 public theorems, verified via `leanchecker --fresh`).

- `CausalEndocrine/Arithmetic.lean`: constructive `Int` / cleared-denominator algebra and order lemmas (`[]` axioms).
- `CausalEndocrine/PrefixCausality.lean`: universal discrete-time prefix causality (`prefixCausality`: streams agreeing through index $t$ yield identical slow states and gated outputs regardless of arbitrary future perturbations) plus a constructive non-causal lookahead counterexample (`lookaheadViolation`).
- `CausalEndocrine/InvariantRegion.lean`: exact cleared-denominator slow-hormone update proving monotonicity (`emaMonotone`), universal bounded-box invariance (`boxInvariant`), sign preservation (`signPreserved`), an unstable-step escape counterexample at $\varepsilon > 1$ (`overshoot`), and impulse glitch immunity (`glitchBound`, `noCrossing`).
- `CausalEndocrine/SchurCohn.lean`: exact discrete quadratic Lyapunov identity (`energyIdentity`) establishing the bi-implication between the discrete Jury / Schur–Cohn stability triangle and quadratic Lyapunov contraction (`stabilityTriangle : jury p ↔ contracts p`), nonnegative single-step loss (`lossNonnegative`), and strict two-step contraction off the origin (`strictTwoSteps`).
- `CausalEndocrine/HysteresisChatter.lean`: formal zero-chatter deadband theorem (`deadband` vs `alternation`) proving zero switches inside $(\theta_{\mathrm{lo}}, \theta_{\mathrm{hi}})$ against switching every step for a single threshold, plus an explicit honest clean-step null witness (`cleanStepNull`) showing where a memoryless fast gate beats a slow gate at zero switching cost.
- `VerifyAxioms.lean`: exhaustive `#print axioms` verification across all 49 public theorems.

## Exact-Rational Python Verification (`verify_causal_endocrine_gating.py`)

Stdlib-only exact-`ℚ` verifier (zero floats in exact checks, zero bare `assert`s) writing deterministic sorted JSON `CAUSAL_ENDOCRINE_GATING_CERT.json` (SHA-256 `1ddfd6c90f95e8ee5939de36e5bcaf060a23d2a3bf6286a058152600d8d1d688`):

- `15/15` checks passing (`failures = 0`) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (bit-identical JSON across all three modes).
- Boundary chatter reduced `59/59 -> 0/59` (`100%`) and impulse glitch triggers reduced `8 -> 0` under dual-timescale endocrine gating.
- Exact prefix causality verified across cutoffs $T_0 \in \{10, 25, 40\}$; exact $2\times 2$ Schur–Cohn threshold $K_{\mathrm{crit}} = 25/4$ verified with `3/3` adversarial kills ($K = 7 > 25/4$, lookahead filter, and overshoot $\varepsilon = 5/4$).
- Honest scope boundary recorded: on a clean glitch-free step with zero switching penalty ($c_{\mathrm{sw}} = 0$), `FAST_ONLY` strictly outperforms `DUAL_ENDOCRINE` by avoiding slow-filter lag.

## Reproduction

```bash
cd studies/causal-endocrine-gating
lake build
lake env leanchecker --fresh CausalEndocrine
lake env leanchecker --fresh VerifyAxioms
python3 -I -B verify_causal_endocrine_gating.py
python3 -I -O -B verify_causal_endocrine_gating.py
python3 -I -B -W error verify_causal_endocrine_gating.py
sha256sum -c SHA256SUMS
```
