# Adversarial audit of the Navier-Stokes certificate analysis

## Verdict and scope

The evidence supports a conditional arithmetic replacement and a reproducible example of lost strict positivity. The cause of the reported sample failures remains open. I found no counterexample to the certificate. I checked the supplied analysis against the source snapshots and worked through the algebra independently. I did not rerun the full numerical

computation or rebuild the accompanying formal library.

The distinction matters even for the last step. In `refs/buckmaster_ns/lean/Solution.lean:350-355` the cell condition is an input to a theorem giving both breakdown conclusions. In `refs/buckmaster_ns/README.md:36-44` the authors report a successful computation. The separation of data, computation and formalisation, including the qualification about the

patched package, is explicit at `refs/buckmaster_ns/README.md:57-69`. These are different pieces of evidence. The local arithmetic module concerns only the algebra identified below.

## What the evidence covers

* **Arithmetic.** `refs/buckmaster_audit/ASSUMPTIONS.md:5-21` separates specification, source, testing and measurement. Modular integer arithmetic still requires the implementation to realise the specified operations. The abstract arithmetic witness and the sets of possible results in `refs/buckmaster_audit/Audit/Common/Assumptions.lean:8-19` and

  `refs/buckmaster_audit/Audit/Common/Prog.lean:7-34` do not certify a binary. The factor and triangular solve can propose arbitrary values at `refs/buckmaster_audit/Audit/Common/Assumptions.lean:150-157`. A residual check can justify using a particular proposal.

* **Products.** The trials in `refs/buckmaster_audit/Audit/Common/Sources.md:419-424` cannot prove that a general product routine never mixes blocks. For the three relevant stages, `refs/buckmaster_audit/Audit/Common/Assumptions.md:90` separates that structural explanation from the checks on the numbers. In

  `refs/buckmaster_audit/Audit/Common/CheckedProduct.lean:42-69` the finite error allowance has a relative term \((J+1/20)u\sum|x_jy_j|\). Where loss is allowed the check adds \(J\eta/2\), the weaker predicate adds \((1+u)^J J\eta/2\), and the signed predicate brings a further condition. Zero sums of moduli, nonfinite results and the small diagonal case need

  separate consideration.

* **Repetition.** The stage totals add to 108 work units, 1,636,127 products and 12,179,959,356,690 real numbers. Matching stored outputs is evidence about a repetition. The original intermediate products were discarded. Completeness of the export, a common script, the proposal exception and the extra diagonal test limit the inference. See

  `refs/buckmaster_audit/CUDA.md:219-233` and `refs/buckmaster_audit/CUDA.md:246-269`. The separate function checks covered 222 units. The report accounts for 1,479,624 exceptional values and explains which branches actually use the results at `refs/buckmaster_audit/CUDA.md:124-129` and `refs/buckmaster_audit/CUDA.md:158-172`.

* **Host calls and data transfer.** The two vector trials include regenerated arguments and a random test. The first was undertaken before completion. Compare `refs/buckmaster_audit/Audit/Common/Assumptions.md:143` with the wider host checks and exclusions at `refs/buckmaster_audit/CUDA.md:180-189`. In `refs/buckmaster_audit/Audit/Common/Assumptions.md:182`

  the trust placed in keys, files, repeated lists and work allocation differs from the reading of the failure flags and the data-specific row bound \(39\,936\le65\,536\). None of these limitations by itself exhibits a wrong stored value.

## Reading the error table

I counted lines by line feeds, including blank lines. Page breaks in the extracted text are not additional lines. The printed layout of Table 3 on page 10 resolves blank cells that disappear in the text. With the first library numbered 1, the row labels and headings are at `refs/zimmermann_glibc244/glibc244.txt:907-947`. The following are displayed binary64

errors in units of the last place.

| Column | Function | Entry | Source |
|---|---|---:|---|
| 1 | sinh | 1.94e19 | `refs/zimmermann_glibc244/glibc244.txt:1111-1117` |
| 9 | j0, j1 | 2.42e33, 8.19e32 | `refs/zimmermann_glibc244/glibc244.txt:1064-1071` |
| 9 | y0, y1 | 8.19e32, 2.42e33 | `refs/zimmermann_glibc244/glibc244.txt:1147-1156` |
| 12 | j0, j1 | 3.08e20, 1.73e21 | `refs/zimmermann_glibc244/glibc244.txt:1064-1071` |
| 12 | y0, y1 | 1.18e21, 1.17e21 | `refs/zimmermann_glibc244/glibc244.txt:1147-1156` |
| 8 | pow | Inf | `refs/zimmermann_glibc244/glibc244.txt:1206-1215` |

The integration issue concerns version 2.44. The wrong infinity sign belongs to the power example. See `refs/zimmermann_glibc244/glibc244.txt:835-852` and `refs/zimmermann_glibc244/glibc244.txt:869-870`. The certificate environment lists version 2.39 at `refs/buckmaster_audit/ASSUMPTIONS.md:12`. Even the same function name on another system would not

identify the calls in this computation.

Write the magnitude of a normal exact result as \(m2^e\), \(1\le m<2\), and put \(u=2^{-53}\). An error of \(p\) units of the last place has relative size \(2pu/m\). Thus \(p\le a/2\) suffices for \(au\), and the boundary is sharp at \(m=1\). At the least positive subnormal, one step has relative size one. Nonfinite comparisons have their own rules. The

definitions, upward rounding and search limitations are at `refs/zimmermann_glibc244/glibc244.txt:63-78`, `refs/zimmermann_glibc244/glibc244.txt:100-105` and `refs/zimmermann_glibc244/glibc244.txt:771-773`. For instance 1.94e19 bounds the observed maximum from above, while the observation exceeds 1.93e19. A search need not find the true maximum.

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

The arithmetic proposal removes reliance on a particular floating product algorithm **for the replaced operation**. For example \(x=y=1/8,\ Q=4\) gives zero after clipping and truncation, with absolute error \(1/64\) inside \(E\) but relative error one. The original no-loss contract would reject that error. A caller must propagate the absolute enclosure, use

a sufficiently accurate conversion with a proved comparison, or work with exact values. For a Gram diagonal, a sum of exact squares supplies its own sign. A generic symmetric error interval around a tiny number need not supply it.

## Inertia and lost margins

The independent implementation lists \(30+33+1=64\) conditions and zero proved for Stage 13. Of the 30 conditions on the structure of the elimination and the base point, 29 held in a trial. The report gives no outcome for the remaining condition. The elimination ran on constructed data. The reported failure to establish a bound on some sampled matrices may

precede elimination. See `refs/buckmaster_julia/STATUS.md:243-259` and `refs/buckmaster_julia/status/stages.toml:159-175`. The implementation and inputs are absent from that snapshot, as recorded at `refs/buckmaster_julia/README.md:3-11` and `refs/buckmaster_julia/README.md:55-59`.

The other programme checks inverse residuals and uses opposite allowances for the two signs of the eliminated block at `refs/buckmaster_ns/certificate/nsorbit/cells/elimination.py:171-198` and `refs/buckmaster_ns/certificate/nsorbit/cells/elimination.py:210-248`. For \(0\le e<1\), the spectral interval \([1-e,1+e]\) inverts to \([1/(1+e),1/(1-e)]\). The

lower end is at least \(1-e\) since \(1-e^2\le1\). The negative pivot cap, strict surplus comparison, doubled complex counts and final equality are distinct checks at `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:1202-1226`, `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:1274-1301`,

`refs/buckmaster_ns/certificate/nsorbit/assembly/final_system.py:589-617` and `refs/buckmaster_ns/certificate/nsorbit/count/count.py:50-67`.

Congruence by a block unit triangular matrix subtracts \(A^{-1}B\) times the surviving coordinates from the pivot coordinates. This cancels both cross blocks and leaves \(C-B^TA^{-1}B\). It preserves inertia because it is bijective. A nonpositive free subspace and a positive subspace of complementary dimension must intersect trivially. Their dimensions then

force the latter to project bijectively onto the prescribed coordinates. Mere equality of counts without the free sign cannot establish this. A lower form can bound the negative index from above since every negative subspace remains negative for the lower form.

For a real symmetric box **on the complement**, the adverse error for a fixed vector \(x\) is attained by \(E_{ij}=-R_{ij}\operatorname{sgn}(x_i)\operatorname{sgn}(x_j)\), choosing either sign at zero. The simultaneous reversal gives the same error. This proves the sign test for every vector. The cheaper strict row bound follows by charging each cross term

with \(2|x_i x_j|\le x_i^2+x_j^2\). Carrying only vertices through a nonlinear elimination is different. The complement \(b^2\) for pivot \(-1\) and zero trailing diagonal loses strict positivity at the interior of \([-1,1]\). For independent scalar uncertainties of radii \(u_1,u_2\), subtraction fills the whole interval of radius \(u_1+u_2\). Equality with

the margin permits a zero.

In units \(d=2^{-56}\), the square of \(b=1+3\cdot2^{-28}\) has offset 9 from \(1+3\cdot2^{-27}\). Its neighbours have offsets 0 and 16. The upper neighbour \(c\) wins by distances 7 against 9. Separate rounding therefore erases the pivot and directed subtraction gives \([0,16d]\). With the first coordinate fixed to zero, the shear \((x,y)\mapsto(x-by,y)\)

diagonalises the remaining block with pivots \(1,7d+e\) for trailing entry \(c+e\). For \(|e|\le d\), \(4d<6d\le7d+e\le8d<9d\) certifies the square root interval. The determinant is at least \(6d\), the trace at most \(1+c+d<3\), so the least eigenvalue exceeds \(2d\) in the original plane. At \(-7d\) and \(-8d\) the pivot is respectively zero and negative.

The repair is certified for this family only.

## No forced-flow inference

The cited manuscripts concern unforced flow. The certificate uses auxiliary fields whose total multiplier must vanish. The recursive analysis distinguishes the linear return projection, weighted test rows and free coordinates. Its rescaling gives the squared gradient factor \((T-t)^{-1/2}\). The tested residual, coercive transfer and component inclusions

have different logical roles. In particular the contraction estimate needs positive slack and the finite box argument needs continuity. See `refs/buckmaster_ns/lean/ExtendedCertificateChallenge.lean:155-191` and `refs/buckmaster_ns/certificate/nsorbit/final.py:609-647`.

A property inferred from measurements must be constant on each fibre. For a concrete check, take three parallel sine shears of frequencies 1, 2 and 3 with coefficients \((5,-8,3)\). Both their coefficient sum and their squared-frequency weighted sum vanish. An observer recording the sum of these Fourier coefficients therefore sees zero for the velocity and

the corresponding force of a time-dependent multiple. Convection vanishes, but for amplitude \(t\) and positive viscosity the force pairs strictly positively with the fixed shear. Identical measurements need not determine the unforced identity. This does not give competing solutions for fixed data and fixed forcing. Nor does the bit threshold for a

prescribed register specify the PDE evolution. The threshold concerns equality of projected histories under a given shear word.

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
