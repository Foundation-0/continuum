# Honest negative result: ordered lag-1 memory in a quantized residual stream

## What we tested

We compressed the residual stream of a 28-block transformer language model
between blocks 20 and 24. The stream splits into 24 channel groups of 64;
the lowest-energy group is dropped and the rest are rotated with a 64-point
Hadamard transform and quantized.

The candidate arm stores two 4-bit slots per group: the current state plus
an ordered lag-1 memory term recomputed from the previous block, in the
style of the Mori-Zwanzig memory equation. Four matched controls share the
same two-slot 4-bit budget: plain Markov with no lag term, a fitted scalar
gain, a shuffled lag term, and a ridge correction.

Error is measured as KL divergence, meaning how far the compressed model's
next-token distribution drifts from the original.

## What worked

Within the fixed 4-bit budget the ordered lag-1 candidate beat all four
controls on 95 to 96 of 96 held-out documents (Holm-corrected sign test
p <= 3.7e-27), with 9.24% lower mean KL than the Markov control and 5.6%
prefill overhead against a 20% ceiling. The shuffled-lag control was
actively harmful, worse than no lag term at all, so the gain comes from
temporal order rather than from the extra bytes.

## Why it still lost

An 8-bit single-slot control used 92 fewer bytes per token and won 96 of 96
documents with 2.08x lower KL (0.0646 against 0.1345), nearly matching the
unquantized projection floor of 0.0645.

Scalar quantization error scales as variance times 2^(-2b), so splitting 8
bits into two 4-bit slots raises the quantization floor by about 2^8 = 256x.
The lag term can compensate only by removing the predictable fraction of
variance; the measured effective lag-1 correlation is about 0.40, where the
crossover at this byte budget requires 0.998.

The measured excess-KL ratio of 425x matches the predicted order, and the
crossover bit budget works out to 0.26 bits, far below any hardware width.

## Why the fast-bath hypothesis failed

The preregistered Mori-Zwanzig promotion criterion required the discarded
coordinates to respond to the lag input at no more than 0.20 of its
magnitude, which is what a fast thermal bath would give. The measured ratios
climbed 0.82, 0.88, 0.94 across blocks 21 to 23, and both the lag magnitude
and its transported effect grew monotonically toward the final block.

Deep blocks near the unembedding act as near-identity residual transports:
an injected direction persists coherently along the slow next-token readout
coordinates instead of dissipating into fast orthogonal fluctuations. The
fluctuation-dissipation separation that the memory-kernel criterion assumes
does not hold in this window.

## Conclusion

We recommend closing this stage with an obstruction theorem. Ordered lag-1
memory carries real signal inside a fixed low-bit budget, but at moderate
precision single-slot scalar quantization dominates at equal bytes, and once
8-bit quantization is in use the retained-subspace truncation, not
quantization, accounts for 99.7% of the remaining error.
