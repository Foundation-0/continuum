# Adversarial audit of the local arithmetic certificate

The verified scope is the conditional arithmetic replacement and the reproducible example of lost strict positivity. This revision withdraws source reconciliation and reported external computation metrics because the original local reference snapshots cannot be retrieved or authenticated from this package. No finding about a third party's implementation or result follows.

## Independent derivation of the integer bound

Let \(n\ge0\), \(k\ge1\), \(B\ge2\) be integers and \(Q=B^k\). For normalised magnitudes \(x,y\in[0,1]\) choose \(i=\min(\lfloor Qx\rfloor,Q-1)\) and \(j\) likewise. Restore the signs after splitting. Even at 1 the closed cells contain the inputs. Monotonicity in both coordinates gives

\[
 0\le Q^2xy-ij\le(i+1)(j+1)-ij=i+j+1\le 2Q-1.
\]

With either sign the absolute error has that bound. The triangle inequality gives \(E=n(2Q-1)/Q^2\) per entry. Aligned unit endpoints attain it. Interior grid operands have zero error. Exact positive input scales multiply the bound by their product. Extra uncertainty in the inputs or rounding the answer requires its own allowance.

Every signed numerator is a polynomial in \(B\) of degree below \(k\). Distributivity gives all \(k^2\) pairs. Each coefficient **before combining equal powers** is a sum of \(n\) products of digits of magnitude at most \(B-1\). The same bound \(n(B-1)^2\) applies to any subsum of those terms. If twice the bound is below \(2^w\), two permissible totals with

the same residue differ by a multiple of \(2^w\) of smaller magnitude and hence coincide. At equality the two signs of \(2^{w-1}\) collide. Intermediate wraps are harmless for a ring identity evaluated entirely modulo that word size. A saturating operation, an undefined signed overflow or an early signed interpretation needs another argument. Recombination

can exceed a single word.

For a finite binary64 input one possible exact normalisation divides by \(2^{1024}\) symbolically. Every resulting magnitude is below 1 and is a multiple of \(2^{-2098}\). Thus \(B=2,\ k=2098\) suffices for the entire finite input range. At \(n=2^{24}\) even the 32-bit digit condition holds. This is an existence calculation. The alternative with 70 digits of

30 bits gives 2,100 fractional bits. For the same length the two bounds are strictly below \(2^{84}\) and \(2^{4224}\), respectively. The physical unit is \(2^{2048-4200}=2^{-2152}\). A 133-limb accumulator of 32-bit words has ample capacity. For radix \(R=2^{32}\), the largest local multiply-add including carry is \((R-1)^2+2(R-1)=R^2-1\). The exponent

shift and large integer recombination must themselves be exact.

The arithmetic proposal removes reliance on a particular floating product algorithm **for the replaced operation**. For example \(x=y=1/8,\ Q=4\) gives zero after clipping and truncation, with absolute error \(1/64\) inside \(E\) but relative error one. The stipulated no-loss contract would reject that error. A caller must propagate the absolute enclosure, use

a sufficiently accurate conversion with a proved comparison, or work with exact values. For a Gram diagonal, a sum of exact squares supplies its own sign. A generic symmetric error interval around a tiny number need not supply it.

## Inertia and lost margins

For a positive spectral interval [1-e, 1+e] with 0≤e<1, inversion gives [1/(1+e), 1/(1-e)]. The lower endpoint is at least 1-e because 1-e²≤1.

Congruence by a block unit triangular matrix subtracts \(A^{-1}B\) times the surviving coordinates from the pivot coordinates. This cancels both cross blocks and leaves \(C-B^TA^{-1}B\). It preserves inertia because it is bijective. A nonpositive free subspace and a positive subspace of complementary dimension must intersect trivially. Their dimensions then

force the latter to project bijectively onto the prescribed coordinates. Mere equality of counts without the free sign cannot establish this. A lower form can bound the negative index from above since every negative subspace remains negative for the lower form.

For a real symmetric box **on the complement**, the adverse error for a fixed vector \(x\) is attained by \(E_{ij}=-R_{ij}\operatorname{sgn}(x_i)\operatorname{sgn}(x_j)\), choosing either sign at zero. The simultaneous reversal gives the same error. This proves the sign test for every vector. The cheaper strict row bound follows by charging each cross term

with \(2|x_i x_j|\le x_i^2+x_j^2\). Carrying only vertices through a nonlinear elimination is different. The complement \(b^2\) for pivot \(-1\) and zero trailing diagonal loses strict positivity at the interior of \([-1,1]\). For independent scalar uncertainties of radii \(u_1,u_2\), subtraction fills the whole interval of radius \(u_1+u_2\). Equality with

the margin permits a zero.

In units \(d=2^{-56}\), the square of \(b=1+3\cdot2^{-28}\) has offset 9 from \(1+3\cdot2^{-27}\). Its neighbours have offsets 0 and 16. The upper neighbour \(c\) wins by distances 7 against 9. Separate rounding therefore erases the pivot and directed subtraction gives \([0,16d]\). With the first coordinate fixed to zero, the shear \((x,y)\mapsto(x-by,y)\)

diagonalises the remaining block with pivots \(1,7d+e\) for trailing entry \(c+e\). For \(|e|\le d\), \(4d<6d\le7d+e\le8d<9d\) certifies the square root interval. The determinant is at least \(6d\), the trace at most \(1+c+d<3\), so the least eigenvalue exceeds \(2d\) in the original plane. At \(-7d\) and \(-8d\) the pivot is respectively zero and negative.

The repair is certified for this family only.

## Lean source review

I checked every line of `ArithModelOzakiClosure.lean` with Lean 4.34.1 through standard input, with warnings treated as errors. The source is distributed as `uncompiled_source`. No build or compiled artefact was needed. I also requested a dependency report for each of the 16 theorems in the input stream. The union was confined to `propext`,

`Classical.choice` and `Quot.sound`. The raw source passed the forbidden-token scan.

| Span | Proof obligation and check |
|---|---|
| `ArithModelOzakiClosure.lean:1-20` | The single import is `Std`. Implicit declaration is disabled. The four nonnegative products of the two pairs of signed bounds add in pairs to give both sides of the product estimate. Distribution precedes linear arithmetic. |
| `ArithModelOzakiClosure.lean:21-80` | The recursive total includes indices zero through the predecessor of the length. Induction checks congruence, addition of radii, addition, subtraction, both multiplication laws and interchange of sums, including a zero length in either position. |
| `ArithModelOzakiClosure.lean:81-102` | Modular addition commutes with reduction. The shifted representative lies in the required interval because the lower endpoint is inclusive and the upper endpoint exclusive. |
| `ArithModelOzakiClosure.lean:103-125` | The radius after adding the next digit is exactly \((B^k-1)+B^k(B-1)=B^{k+1}-1\). The induction hypothesis itself entails a nonnegative radius. |
| `ArithModelOzakiClosure.lean:126-145` | The two digit indices are independent. The product radius and the strict capacity give the hypotheses for recovery with half modulus \(H\). |
| `ArithModelOzakiClosure.lean:146-163` | The two distribution steps must run in order. Two interchanges and congruence restore the same dot indices. Associativity and commutativity move the powers together without deleting either cross term. |
| `ArithModelOzakiClosure.lean:164-194` | Write \(a,b\) for decoded integers. The identity \(XY-abD^2=(X-aD)Y+aD(Y-bD)\) explains the asymmetric input bounds. The two radii are \(QD^2\) and \((Q-1)D^2\). Summation and division by \((QD)^2\) give the stated bound for \(D>0\) and the stated radix. |
| `ArithModelOzakiClosure.lean:195-226` | The nested word sum reduces the full sum modulo \(2L\). Repeated reduction is idempotent. The extra condition \(n(Q-1)^2<L\) permits a single wide lift. Without it a word that suffices for a digit dot can lose the high bits of the reconstruction. |

Two initial rewrites failed elaboration. Ordering the distribution steps at line 154 and unfolding both recursive sums at line 205 resolved them. The checked statements take fitted digits and residual bounds as inputs. The choice of digits, the rational interpretation, the example attaining equality and the implementation of word operations are separate from

the formal conclusions. In particular the wide formula reduces mathematical products. Its implementation must preserve residue arithmetic throughout.

## Reproduction and negative controls

The independent script uses only the standard library. It does not read the other verifier or any reference material in its normal mode. Run it in an empty directory containing just that script.

```sh
python3 -I -B verify_buckmaster_tomography_independent.py
python3 -I -O -B verify_buckmaster_tomography_independent.py
python3 -I -B -W error verify_buckmaster_tomography_independent.py
```

Each run produced the same 195 bytes on standard output, zero bytes on standard error and no cache files. The script uses long division, a difference of modular products and nested Horner evaluation. It checks 163,708 closed-cell corners, 360 signed dot cases plus a full-range reconstruction and 94,356 signed residual pairs. A second evaluation uses modular

powers for a fitting wide word. Negative controls cover the half-modulus collision, a lost high word, a relative bound missed by an absolute enclosure, the smallest subnormal and singular or indefinite pivots. For 216 real symmetric boxes it compares the reduced sign criterion with all 64 corners. For 640 register cases it compares explicit hidden histories

with the predicted bit requirement. These finite checks supplement the proofs.

In the complete package, `python3 -I -B verify_buckmaster_tomography_independent.py --package` additionally verifies the exact eight-file payload inventory and digests in `SHA256SUMS.txt` and pins the reviewed Lean source. The manifest detects changes relative to the supplied list. It does not establish authorship.
