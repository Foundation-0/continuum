# Inside the Alpöge and Buckmaster certificate for unforced Navier-Stokes breakdown

**What is at stake.** A successful numerical enclosure must deliver the hypotheses of an analytic existence theorem. A missing execution guarantee can prevent that inference. It does not supply a counterexample to the theorem. The strongest way to reduce that dependence is to specify a check on the numbers themselves. This study gives such a check for matrix

products, and a separate exact test for the sign information needed during elimination.

* **Products.** The generic exclusion of mixed-row algorithms has empirical support. For the reported run the audit goes further by checking a weaker value contract. Signed radix slices can recover the exact product with two explicit capacity bounds, even if the modular algorithm mixes rows. A finite integer comparison then tests the original tolerance.

* **Elimination.** The independent Julia report leaves the cause of its sample difficulties open. A three-dimensional rational example exhibits complete loss of a positive pivot with exactly representable inputs. A change of variables recovers a uniform positive lower bound for a whole interval of matrices.

* **Transfer.** The numerical tests, weighted estimate, finite-dimensional correction and physical blow-up statement are distinct implications. The closing section and the [recursive analysis](RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md) identify the missing information in a proposed transfer to a forcing model or a discrete resolution threshold.

All file references use the supplied snapshots and count lines by LF, including in the extracted tables. The named software versions and function identifiers distinguish implementations. Reported trials and numerical runs were not repeated here.

## What the computation must establish

A specification states a contract. Reading source identifies a version's implementation. A check on regenerated values bears on a particular computation. A sample or a run record has its own scope. These evidence classes appear in `refs/buckmaster_audit/ASSUMPTIONS.md:3-12`. The audit separates the mathematical implication, the numerical routines,

translation by reading and coordination of the run (`refs/buckmaster_audit/README.md:17-25`).

The checked configuration (`refs/buckmaster_audit/ASSUMPTIONS.md:12`) includes glibc 2.39, CUDA 13.0.1, PyTorch 2.9.1, NumPy 2.5.5, Python 3.13.5, python-flint 0.9.0, FLINT 3.6.0 and Triton 3.5.1. The driver version for that computation is unknown. The original computation lacks the same version records. Some supporting trial records are absent from the

audit repository (`refs/buckmaster_audit/Audit/Common/Sources.md:5-19`). Counts below are reported results. This analysis examines the sources without replaying those computations.

### Conditional mathematics and its concrete witness

In `refs/buckmaster_audit/Audit/Common/Assumptions.lean:8-19`, the arithmetic is a parameter. The theorem `arith_exists` supplies a witness to the requirements. It identifies no executing processor. At `refs/buckmaster_audit/Audit/Common/Prog.lean:7-44` a call is a set, sequencing binds via an existential intermediate, and a failed requirement has no output.

The existence rules at `refs/buckmaster_audit/Audit/Common/Prog.lean:48-60` require the relevant premises, including success of a guard.

Write \(p(x)\) for the specified set of outputs, \(G\) for the assumptions on the input and \(Q\) for the conclusion. From

\[
 G(x)\Longrightarrow\forall r\in p(x),\ Q(x,r),
 \qquad G(x)\Longrightarrow\exists r\in p(x)
\]

one cannot deduce \(Q(x,r_{\rm run})\). Take \(G\) true, \(p(x)=\{0\}\), \(Q(x,r)\) the predicate \(r=0\), and \(r_{\rm run}=1\). The missing premise is concrete membership with the **same** input \(x\). Conversely, given membership at each step and equality of each stored object with the next input, induction using the bind rule supplies membership for the

entire composition. This pinpoints the role of file and stream integrity.

* Warp permutation and grouping are explicit. Out of bounds writes remove the postcondition on shared memory, out of bounds reads may return anything, and competing in-bounds writers need only supply one of their values (`refs/buckmaster_audit/Audit/Common/Assumptions.lean:40-74`).

* A non-finite complex component is assigned zero by the value projection. The separate finiteness predicate is indispensable. The modulus contract bounds finite outputs relative to the rounded norm with an absolute allowance, and its existence proof permits positive infinity (`refs/buckmaster_audit/Audit/Common/Assumptions.lean:26-30`,

  `refs/buckmaster_audit/Audit/Common/Assumptions.lean:76-93`).

* A sum ranges over reduction trees, with zero for the empty sum. The lower bound and small-sum exactness require non-negative inputs and the indicated finiteness conditions. A maximum is selected from the inputs, with a special NaN rule and an existence proof for non-empty arrays (`refs/buckmaster_audit/Audit/Common/Assumptions.lean:101-148`).

* Proposed Cholesky factors and triangular inverses may be arbitrary arrays (`refs/buckmaster_audit/Audit/Common/Assumptions.lean:150-157`). The mathematical work lies in the subsequent verification. A bad proposal can stop a computation without invalidating a successful verification. Further product predicates and arguments by hand remain material

  (`refs/buckmaster_audit/LIMITS.md:71-80`).

### The product contract and every affected site

Put \(u=2^{-53}\), \(\eta=2^{-1074}\), \(T=\sum_{j=1}^J x_j y_j\) and \(S=\sum_{j=1}^J |x_j y_j|\). Split a complex dot product of length \(n\) into two real ones of length \(J=2n\), using \((a,-b)\cdot(c,d)\) and \((a,b)\cdot(d,c)\) for real and imaginary components. Each has its own \(S\). The finite-output test requires finite factors and

\[
 |C-T|\le (J+1/20)uS + A,\qquad S=0\Longrightarrow C=0,
 \qquad A\in\{0,J\eta/2\}.
\]

The line fixes \(A\). The Lean predicate `Checked` enlarges the second choice by \((1+u)^J\) compared with `CheckPassed`. A negative infinity needs a negatively signed product. Every non-finite output needs a non-finite factor or \(S\ge(1-2^{-28})2^{1022}\). The signed variant also preserves non-negativity in the absence of negative products

(`refs/buckmaster_audit/Audit/Common/CheckedProduct.lean:38-93`). Loss on a Gram diagonal can swamp a small sum of squares. For \(J=3\), \(S=T=\eta/4\) and \(C=-\eta\), the error \(5\eta/4\) fits \(3\eta/2\). The sign test excludes this result. Conversely, on a line with \(A=0\), even exact accumulation followed by nearest rounding cannot always suffice. For

\(J=1\) and \(x=y=2^{-538}\), the best binary64 answer is zero with relative error one. A representability argument or a checked output condition must accompany any replacement.

The rules in `refs/buckmaster_audit/checks/cublas/cublas_checked.py:89-109` and the combined length guard in `refs/buckmaster_audit/checks/cublas/cublas_checked.py:141-144` give the following map. Numbers in parentheses bound \(J\). A pair gives real and complex limits in that order. The list covers six sites in `bounds_second_model`, nine in `holds` and ten

in `cell_models` (`refs/buckmaster_audit/Audit/Common/Sources.md:424-425`).

| Stage and loss rule | Locations in the certificate |
|---|---|
| Second bounds, loss allowed | `refs/buckmaster_ns/certificate/nsorbit/bounds/cell_polynomials.py:337` (100 combined for two contractions) |
| Second bounds, zero loss | `refs/buckmaster_ns/certificate/nsorbit/bounds/second_model_suprema.py:349-350` (100 each), `refs/buckmaster_ns/certificate/nsorbit/bounds/second_model_suprema.py:366` (2500, 5000), `refs/buckmaster_ns/certificate/nsorbit/bounds/second_model_suprema.py:496` (2400), `refs/buckmaster_ns/certificate/nsorbit/bounds/second_model_suprema.py:500` (10) |
| Holds, zero loss | `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:58` and `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:332` (49), `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:496` and `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:509` (2401) |
| Holds, loss only for complex factors | `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:304-305` and `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:330-331` (49, 98) |
| Holds, loss allowed | `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:692` (169), `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:709-711` (2401), `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:738-743` (432000, plus the diagonal test on line 741) |
| Cell models, loss allowed | `refs/buckmaster_ns/certificate/nsorbit/models/cell_models.py:223` (2500), `refs/buckmaster_ns/certificate/nsorbit/models/cell_models.py:229-231` (4 each on lines 229 and 231), `refs/buckmaster_ns/certificate/nsorbit/models/cell_models.py:573` (10201) |
| Cell models, zero loss | `refs/buckmaster_ns/certificate/nsorbit/models/cell_models.py:488` (2500), `refs/buckmaster_ns/certificate/nsorbit/models/cell_models.py:514` (10201), `refs/buckmaster_ns/certificate/nsorbit/models/cell_models.py:723-724` and `refs/buckmaster_ns/certificate/nsorbit/models/cell_models.py:729` (1200) |
| Cell models, proposal only | `refs/buckmaster_ns/certificate/nsorbit/models/cell_models.py:362` |

**Why the product contract matters.** The trial-supported algorithmic explanation is that each dot product uses only its own terms, with four real products for complex pairs. Ordinary dispatch does not promise this. The audit reports four shapes on one card, 106 representative and 15 further products on another, and additional checks

(`refs/buckmaster_audit/Audit/Common/Sources.md:414-424`). Two exact cases show why the distinction matters.

1. Let \(H=2^{60}\), \(A=\operatorname{diag}(1,H)\) and \(B=\operatorname{diag}(1,0)\). In one level of the usual seven-product Strassen formula, \(C_{11}=M_1+M_4-M_5+M_7\). The terms evaluate in binary64 to \(\operatorname{RN}(1+H)\cdot1=H\), \(H(0-1)=-H\), \(1\cdot0=0\) and \((-H)\cdot0=0\). The spacing above \(H\) is 256. The computed zero misses

   \(T=S=1\) by one, exceeding \((2+1/20)u+\eta\). This refutes automatic componentwise accuracy of that algorithm. It gives no evidence that cuBLAS used it.

2. Even without inter-row mixing, three real products may erase the imaginary part of \(1(1+2^{-60}i)\), since \(\operatorname{RN}(1+2^{-60})-1=0\). The error equals the entire imaginary \(S\). The alternative norm estimates for twelve arrangements use both components and cannot supply this componentwise test. The source distinguishes the narrower

   whole-product estimate by hand, the finite-result Lean bounds and excluded rescaled variants (`refs/buckmaster_audit/Audit/Common/Assumptions.md:99-114`).

**What the replay buys.** The three stages need the value contract. Their argument for the checked computation goes beyond shape trials (`refs/buckmaster_audit/Audit/Common/Assumptions.md:90`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:133`). The card replay checked all 108 units, including diagonal signs in the three relevant units. A processor

replay using balls checked 1,636,127 products comprising 12,179,959,356,690 real numbers, with zero failed or undecided (`refs/buckmaster_audit/CUDA.md:225-255`, `refs/buckmaster_audit/checks/cublas/README.md:46-65`). The original intermediate products were discarded. Agreement of stored arrays can transfer a proved property of those arrays if inputs agree.

It cannot identify the intermediate history, since even the map \((a,b)\mapsto a+b\) is many-to-one. Both replays depend on the stage recorder, the processor export omits vanishing products, a proposal is exempt, the small diagonal sign relies on the card check, and the ball implementation is trusted (`refs/buckmaster_audit/CUDA.md:257-279`).

Five further stages select the program's own fused products (`refs/buckmaster_ns/certificate/nsorbit/driver/stages.py:70-75`). This substitution relies on which operations the array library dispatches. The CPU matrix and `einsum` assumptions survive any change to cuBLAS (`refs/buckmaster_audit/Audit/Common/Assumptions.md:151`,

`refs/buckmaster_audit/Audit/Common/Assumptions.md:155`).

### Elementary functions, vector dispatch and the ulp test

For an exact normal result \(z\) in \([2^e,2^{e+1})\) in modulus, one binade spacing is \(2^{e-52}\). Hence \(u<\operatorname{ulp}(z)/|z|\le2u\). If the error is \(d\) such units, its relative error is at most \(2du\) and, for \(d>0\), strictly greater than \(du\). For budgets \(3u,3.1u,5u,5.1u\), sufficient cut-offs are respectively \(3/2,31/20,5/2,51/20\)

exact-result ulps. The spacing ratio reaches its maximum at the lower binade endpoint. Exceeding a cut-off alone is inconclusive. An error above the full coefficient necessarily exceeds the budget on a normal result.

For \(k\) ulps **from the correctly rounded result** \(r\), with both numbers normal and finite and nearest rounding in range, the triangle inequality gives

\[
 |y-z|\le 2ku|r|+u|z|\le ((1+u)(1+2ku)-1)|z|.
\]

One and two such units give \(3u+2u^2<3.1u\) and \(5u+4u^2<5.1u\). Neither expression reduces exactly to its linear term. Below the normal range use an absolute allowance in multiples of \(\eta\). See `refs/buckmaster_audit/Audit/Common/Assumptions.md:43-44`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:133` and

`refs/zimmermann_glibc244/glibc244.txt:59-78`.

**Reading the comparison correctly.** The binary64 search reports largest known errors rounded upwards. Hardware dispatch can change results (`refs/zimmermann_glibc244/glibc244.txt:96-111`, `refs/zimmermann_glibc244/glibc244.txt:826-834`). Table 3 loses its empty columns in plain text. Align the function labels at

`refs/zimmermann_glibc244/glibc244.txt:907-947` with page 10 of the accompanying PDF, retaining blanks. Two apparent attributions change.

| Entry in Table 3 | Reported error in exact-result ulps | Evidence |
|---|---|---|
| glibc 2.44, `sinh` | \(1.94\cdot10^{19}\), finite | `refs/zimmermann_glibc244/glibc244.txt:835-838`, `refs/zimmermann_glibc244/glibc244.txt:1111-1117`. The CORE-MATH integration regression has input `0x1.2b705c15abeb9p+5` in `refs/zimmermann_glibc244/glibc244.txt:1248`, `refs/zimmermann_glibc244/glibc244.txt:1267-1292`. |
| CUDA 13.3.1, `j0`, `j1`, `y0`, `y1` | \(3.08\cdot10^{20},1.73\cdot10^{21},1.18\cdot10^{21},1.17\cdot10^{21}\) | `refs/zimmermann_glibc244/glibc244.txt:1064-1071`, `refs/zimmermann_glibc244/glibc244.txt:1147-1156`. The input column is at `refs/zimmermann_glibc244/glibc244.txt:2005-2036`. |
| MSVC 2026, `j0`, `j1`, `y0`, `y1` | \(2.42\cdot10^{33},8.19\cdot10^{32},8.19\cdot10^{32},2.42\cdot10^{33}\) | Same rows, with the other input column at `refs/zimmermann_glibc244/glibc244.txt:1815-1845`. The repeated value belongs to `j0` and `y1`. |
| LLVM libc 22.1.8, `pow` | Infinite error | `refs/zimmermann_glibc244/glibc244.txt:869-870`, `refs/zimmermann_glibc244/glibc244.txt:1206-1215`. A positive base `0x1.b4234939ab74ap+997` and exponent `0x1.59ccddd614389p+62` gave negative infinity in place of positive infinity. |

For the last row the base exceeds \(2^{997}\) and the exponent exceeds 2, so the positive exact result exceeds \(2^{1994}\). The failure is the sign. For the first row the argument lies between 32 and 64, so the exact hyperbolic sine is normal and finite, using \(2<\exp(1)<3\). Upward tabulation implies a witnessed error above \(1.93\cdot10^{19}\) ulps, far

beyond any of the four budgets. This does not transfer the regression to glibc 2.39, to a call of `cosh`, or to device complex sine. Bessel functions do not appear in the listed device accuracy requirements. The LLVM libc power result does not identify the power implementation invoked by the certificate. The relevant tests are equality of version, dispatch

path, function, argument, rounding mode and downstream requirement.

**Card functions.** The assumed normal relative budgets are \(3.1u\) for `exp`, `log`, `log1p`, `cosh` and \(5.1u\) for the listed trigonometric functions, powers and `hypot`. The card monitor uses an absolute \(1+2^{-20}\) for `log2` (`refs/buckmaster_audit/ASSUMPTIONS.md:22-24`). The replay compares against line-specific tolerances, which can differ. The

reported minima for `log1p` and `tan` are \(4u\) and \(8u\). The summary records 222 units, 23,130,175,184,996 values at relevant sites and zero out-of-budget values (`refs/buckmaster_audit/CUDA.md:109-156`). The reference uses reduced exponential and trigonometric series and inverse residuals. The audit describes 18 Lean results about the test and specifies

where source correspondence, the machine, an exceptional power branch and control flow still require separate arguments (`refs/buckmaster_audit/CUDA.md:42-65`, `refs/buckmaster_audit/CUDA.md:75-90`).

The difficult exception occurs at `refs/buckmaster_ns/certificate/nsorbit/holds/covers.py:209-211`. After an initial refusal, two rules changed and ten units were repeated. Large imaginary arguments allowed \(2(40100+699616+96)=1479624\) non-finite complex results without comparison. For 96 of each function the true result would fit. Polar pieces use

arguments with imaginary modulus below 5.5, whereas the exemption requires a value above 700. The remaining pieces do not use those outputs in the relevant way. An additional 6,867,119 non-finite values fall under the general rule (`refs/buckmaster_audit/CUDA.md:69-73`, `refs/buckmaster_audit/CUDA.md:158-174`). Counting the exceptional outputs as verified

small errors would be wrong.

**SVML on AVX512.** NumPy vector powers, `arccos`, `arctan2`, `cosh` and `log2` lack a documented or source-proved error bound for this dispatch. The audit's two trials compared against 200-bit Arb. The first reconstructed 27 sites and repeated them, perturbing selected arguments by up to four last places each way. The second sampled 110,616,576 inputs per

function. The largest reported errors, in units of \(u\) rather than ulps, are as follows (`refs/buckmaster_audit/Audit/Common/Assumptions.md:143-144`, `refs/buckmaster_audit/Audit/Common/Sources.md:81-87`).

| Function | Reconstructed | Random | Concrete consumer |
|---|---:|---:|---|
| Array powers | 1.16 | 1.19 | `refs/buckmaster_ns/certificate/nsorbit/weights/tail.py:57` |
| Arc cosine | 1.06 | 1.55 | `refs/buckmaster_ns/certificate/nsorbit/defect/projected.py:137` |
| Two-argument angle | 1.02 | 1.54 | `refs/buckmaster_ns/certificate/nsorbit/defect/projected.py:80-83` |
| Hyperbolic cosine | 1.51 | 1.51 | `refs/buckmaster_ns/certificate/nsorbit/bounds/second_model_suprema.py:155` |
| Binary logarithm | 0.94 | 1.02 | `refs/buckmaster_ns/certificate/nsorbit/bounds/cell_polynomials.py:460-462` |

These maxima fit the nominal \(3u\) for the first three and \(5u\) for the last two. The audit marks six places with no page requirement, and reconstructed arguments may differ in their last bits. A neighbourhood test supplies no proof that every original argument lies in the neighbourhood. Powers of minus one have a separate parity argument

(`refs/buckmaster_ns/certificate/nsorbit/data/read.py:358-360`). The wider processor study describes 135 sites, a further 31 power lines and a dependence of one replay on the matrix library mode. Four processor cases remain untested in that study, namely the NumPy complex modulus and vector norm, Python's `math.hypot` and the PyTorch complex modulus. For the

scalar half power at `refs/buckmaster_ns/certificate/nsorbit/cells/suprema.py:142-148` there is also a source argument conditional on the binary matching the source (`refs/buckmaster_audit/CUDA.md:180-191`, `refs/buckmaster_audit/Audit/Common/Sources.md:86`).

### The remaining machine and library premises

The following register groups the detailed assumptions by what would have to be re-established on a new implementation. An exact integer product leaves most of the register intact.

| Boundary | Required behaviour and limits of evidence |
|---|---|
| Arithmetic and compilation | Single rounding in the named direction for basic operations, gradual underflow, specified infinities, exact modular words, shifts and high products. The mathematical representation forgets the sign of zero. Optimised kernels request `-fmad=false` in `refs/buckmaster_ns/certificate/nsorbit/arith/build.py:18-23`. Precompiled libraries may fuse internally. The worker rejects `NVCC_` names and clears named precision overrides (`refs/buckmaster_ns/certificate/nsorbit/driver/environment.py:18-21`, `refs/buckmaster_ns/certificate/nsorbit/driver/worker.py:128-145`). This leaves compiler profile inputs such as `PTXAS_FLAGS`, `CUDAFE_FLAGS` and `INCLUDES`. The environment was not fully recorded. Re-translation and precision selection have separate arguments (`refs/buckmaster_audit/Audit/Common/Assumptions.md:17-29`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:189-191`). |
| Parallel execution | Thread grouping, shared-memory barriers, atomic updates, stream order, kernel argument size and memory fidelity rely on execution contracts. The error-correction checks observe status and counters (`refs/buckmaster_ns/certificate/nsorbit/driver/arithmetic.py:19-24`, `refs/buckmaster_ns/certificate/nsorbit/driver/worker.py:256-261`). Correct copies, allocator lifetimes, alignment, current stream, asynchronous error propagation, views and collectives are further premises. Identical concurrent writes rely on a compiled-code argument. A weak read concurrent with atomic updates relies on the guide and tolerable partial reads (`refs/buckmaster_audit/Audit/Common/Assumptions.md:35-42`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:148-161`). |
| Existing integer path | The Triton kernel needs signed-byte products, 32-bit accumulation, correct descriptors, indices and streams. The step is \(128\lfloor131056/128\rfloor=130944\). Any such partial sum has modulus at most \(130944\cdot2^{14}=2145386496<2^{31}\). See `refs/buckmaster_ns/certificate/nsorbit/arith/residue_product.py:23-28`, `refs/buckmaster_ns/certificate/nsorbit/arith/residue_product.py:300-306`, `refs/buckmaster_ns/certificate/nsorbit/arith/residue_product.py:428-440` and `refs/buckmaster_audit/Audit/Common/Assumptions.md:149`. The integer inequality does not certify the lowering or dispatch. |
| Tensor operations | Entrywise rounding, sometimes reciprocal then product for division, NaN propagation, index rearrangements, extrema, reduction trees, means, powers, complex formulas and contraction order depend on specifications and versioned source. The twelve exceptional nonzero tiny complex moduli were tried individually. Some special-factor products outside the nine stages rest on source alone, for example multiplication by \(i\) at `refs/buckmaster_ns/certificate/nsorbit/cells/columns.py:343-346` (`refs/buckmaster_audit/Audit/Common/Assumptions.md:79-94`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:137-147`, `refs/buckmaster_audit/CUDA.md:176-178`). |
| Range detection | Dispatch coverage, operation names, underflow flags and exclusions matter. Matrix checks inspect factor minima. An event-free report gives no general guarantee against infinity, NaN, small cancelled sums or small individual complex parts. NumPy matrix operations have no assumed reporting guarantee. The audit describes five monitored stages. The final zero-event check names six summaries including `plane_patches`. That check alone does not demonstrate instrumentation. The Gram calculation is inside a monitor exemption (`refs/buckmaster_audit/Audit/Common/Assumptions.md:58-73`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:145`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:155`, `refs/buckmaster_ns/certificate/nsorbit/arith/range_monitor_torch.py:375-395`, `refs/buckmaster_ns/certificate/nsorbit/final.py:241-243`, `refs/buckmaster_ns/certificate/nsorbit/holds/enclosures.py:677-681`). |
| Host arithmetic and balls | Exact integers, fractions, polynomials and rational matrices, decimal formatting, nearest conversion, long-double precision, deterministic powers across processes and `frexp` need distinct justifications. Arb containment, universally valid comparisons, rigorous inverse or solve modes and sufficiently small radii are distinct properties. The radius analysis includes source counts and trials. Approximate solves lack that guarantee. Local probes check 3000 conversions and the extended format (`refs/buckmaster_audit/Audit/Common/Assumptions.md:95-97`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:121-124`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:139-140`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:146-147`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:152`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:162-165`, `refs/buckmaster_ns/certificate/nsorbit/arith/float_checks.py:96-117`). |
| Runtime conventions | The remaining interfaces include complex addition and lazy signs, binary32 conversion, repeated indices, sorted searches, integer remainders, pinned memory, error and result delivery from pools, operator registration, outer products, syntax-tree traversal, indexed reductions, bit layout, `fmax`, mapped zero pages, special values, contiguous storage, `nextafter`, integer square roots and finiteness tests. Cross-process order and byte preservation matter separately. The sampling inequalities and error-free transformations are mathematical arguments, subject to their range hypotheses (`refs/buckmaster_audit/Audit/Common/Assumptions.md:166-181`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:183-192`). |

### Integrity of composition

The six parts of `refs/buckmaster_audit/Audit/Common/Assumptions.md:182` have different evidential status.

1. **Matrix identity.** The equality key retains sixteen hexadecimal digits (`refs/buckmaster_ns/certificate/nsorbit/cells/band_closing.py:14-16`). The port comparison uses keys (`refs/buckmaster_ns/certificate/nsorbit/assembly/index_checks.py:1095-1103`). Direct equality of the canonical matrices, including shape and type, would remove the inference from

   key equality.

2. **Data identity.** Per-process file registration and the final digest comparisons cover recorded reads (`refs/buckmaster_ns/certificate/nsorbit/data/read.py:91-93`, `refs/buckmaster_ns/certificate/nsorbit/final.py:293-301`, `refs/buckmaster_ns/certificate/nsorbit/final.py:818-824`). Child reads and reads after the audit point still need coverage. The

   worker package comparison at `refs/buckmaster_ns/certificate/nsorbit/driver/worker.py:365-366` is a point-in-time check. Immutable inputs and complete child read manifests would make this premise testable.

3. **Reconstructed lists.** Floating-point comparisons select pieces using \(\operatorname{hypot}\) at `refs/buckmaster_ns/certificate/nsorbit/checks/data_conditions.py:408-422`. Two close values can lie on opposite sides of a strict cutoff. A common list or exact comparison of reconstructed lists is stronger than two independent accuracy bounds.

4. **Partition and options.** A range uses its first block for setup, and the tree parser takes two digits (`refs/buckmaster_ns/certificate/nsorbit/count/leaf_stage.py:71-82`, `refs/buckmaster_ns/certificate/nsorbit/count/tree_stage.py:243-247`). A three-digit block 100 would parse as 10 in that field. The audit reports blocks 0 through 78, increasing cuts,

   unique cell lists and 47 ranges respecting the options boundary. A general check would require a bijection between the requested leaves and their actual block, options and part assignments.

5. **Fault reports.** Here the audit gives a source argument. Separate words avoid a Python read-modify-write racing a kernel update. See `refs/buckmaster_ns/certificate/nsorbit/arith/residue_product.py:388-394`, `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:168-172`, `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:617-620` and

   `refs/buckmaster_ns/certificate/nsorbit/elimination/stored_forms.py:136-141`. The argument still uses ordering and atomicity (`refs/buckmaster_audit/ASSUMPTIONS.md:37-41`).

6. **Exponent buffer.** A 65536-entry array is sliced according to the actual row count (`refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:148`, `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:165-170`). Tile selection has no explicit cap there (`refs/buckmaster_ns/certificate/nsorbit/elimination/numeric.py:94-100`,

   `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:899-914`, `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:931-939`). The later test at `refs/buckmaster_ns/certificate/nsorbit/checks/clauses.py:906-914` iterates over tree blocks. The last system relies on a data-specific bound, at most 13056 real or 39936 complex rows per pass

   (`refs/buckmaster_audit/LIMITS.md:23`). Cap the tile and check the actual slice length before launch in any generalisation.

There are also data restrictions outside this list (`refs/buckmaster_audit/LIMITS.md:39-58`). A rounded support radius can exclude a corner in both the computation and its checker. With \(L_0=20\), \(D=2^{53}\) and \(t=(27D+1)/(31D)\), the exact radius \(20t/(1-t)=135+155/(4D-1)\) rounds to 135, since the increment is less than \(2^{-46}\), half the spacing

there. Repeating the same strict test cannot repair that discrepancy. The documented run instead has a radius of 165 with a nearest-corner separation of 0.0758. Such examples establish the need to check hypotheses on changed data. They do not exhibit a failed inequality on the data under review.

The remaining data dependencies in `refs/buckmaster_audit/LIMITS.md:46-58` also require separate checks. A change of data can affect each of the following.

| Required restriction | Why it matters |
|---|---|
| Binary64 weights, a bounded number of parts per front, bounded row weights and bubble coefficients | Lower precision can consume the reserve. Too many parts can exhaust the rounding allowance. Large multipliers can amplify underflow. |
| Last mesh break before one at least \(1/2\), finite \(4\theta_2\), bounded cut-off degree and lower bound on half-width divided by scale | The lost-term estimate, the negative tail charge, the number of nodes and the validity of the cell estimate each use one of these restrictions. |
| At most \(2^{31}-16\) rows for short products, controlled coefficients or small product shapes, \(nm\le10^6\) for the projected bound | These control integer argument widths, overflow detection and the pair count. |
| \(\max(2L+1,J_{\max}+1)m<2^{53}\), \((nm)^2<2^{53}\), finite \(2(L+1)\Omega_1\) | The first two permit exact integer representation in binary64. The last prevents loss of a tail term. |

The audit also lists arguments that join local results by hand. The energy form needs the numerical premises of its cell lemma simultaneously, the exterior argument uses flip symmetry, row lengths need an identification with actual program rows, and spatial regularity needs an argument about the field reader. See `refs/buckmaster_audit/LIMITS.md:73-80`.

These are distinct from the machine assumptions. The detailed catalogue uses fixed labels. Its register passes through the cited assumption groups (`refs/buckmaster_audit/Audit/Common/Assumptions.md:175-176`, `refs/buckmaster_audit/Audit/Common/Assumptions.md:189-192`). The product issue is documented separately in the matrix row and sources above.

## A replacement theorem for all real dot products

The aim is to compute either a certified enclosure or a checked candidate for each real component. Discard any requirement on the order of floating summation. Instead, specify the complete integer expression to be evaluated. The word assumption we retain is precisely the modular operations and bit manipulations in

`refs/buckmaster_audit/Audit/Common/Assumptions.md:19`. It still matters that the executable implements those operations.

### Signed slices and two independent capacities

**Theorem.** Take integers \(n\ge0,\ k\ge1,\ B\ge2\). Set \(Q=B^k\). Consider one row and one column with normalised entries \(x_i,y_i\in[-1,1]\), \(0\le i<n\). Let \(w\) be any of 32, 64, 128. Let \(W\) be such a word width or the total width of a multiword accumulator. Impose

\[
 n(B-1)^2 < H=2^{w-1},\qquad n(Q-1)^2 < L=2^{W-1}.
\]

The first condition concerns a *single* slice pair, the second the reconstructed numerator. Define

\[
 z(t)=\operatorname{sgn}(t)\min(\lfloor Q|t|\rfloor,Q-1),
 \qquad \bar t=z(t)/Q .
\]

Use magnitude digits with a common sign for each entry. Write \(z(x_i)=\sum_{a<k} B^a d_{ia}\), \(z(y_i)=\sum_{b<k} B^b e_{ib}\). Let \([r]_M=((r+M)\bmod 2M)-M\) denote the centred representative. All divisions used to define the input integers can be performed by integer division on their rational numerators and denominators. Compute

\[
 C_{ab}=\left[\sum_{i<n} d_{ia}e_{ib}\right]_H,\qquad
 P=\left[\sum_{a,b<k} B^{a+b} C_{ab}\right]_L .
\]

Use all \(k^2\) pairs including both orders at distinct indices. Each bracket permits reduction after **every** addition and multiplication. Then

\[
 P=\sum_{i<n}z(x_i)z(y_i),\qquad
 \left|\sum_{i<n}x_i y_i-P/Q^2\right|
 \le E(n,k,B)=\frac{n(2B^k-1)}{B^{2k}} .
\]

The absolute bound is sharp for this endpoint convention. For exact interior grid inputs the error is zero. For physical row and column scales \(s,t>0\) multiply the centre and radius by \(st\). Matrix multiplication follows entrywise. The same row and column scales work simultaneously across all their entries. Complex products can use the two real lists

above with their actual lengths and scales.

**Proof of splitting.** Starting from \(m_0=|z(x_i)|<B^k\), put \(m_{a+1}=\lfloor m_a/B\rfloor\), \(r_a=m_a-Bm_{a+1}\). Then \(0\le r_a<B\), \(m_a<B^{k-a}\) for \(0\le a\le k\), and \(m_k=0\). Telescoping gives \(m_0=\sum_{a<k} B^a r_a\). Restore the original sign. The same argument supplies the column digits. Thus splitting introduces no error in either

integer. Any digits bounded by \(B-1\) decode to magnitude at most \((B-1)\sum_{a<k}B^a=Q-1\).

**Proof of lifting.** Reduction modulo \(2H\) preserves sums and products since changing a factor or summand by a multiple of the modulus changes the output by a multiple. Each exact dot of digits has magnitude at most \(n(B-1)^2\). For \(-H\le z<H\), \(z+H\) already lies in \([0,2H)\), so the centred representative of its original residue is \(z\). This

proves each \(C_{ab}\) exact. Distributing the full product of the two digit expansions and interchanging finite sums gives the formula for \(P\) before final reduction. Its magnitude is at most \(n(Q-1)^2\), so the second lift is exact as well. Equality in either capacity condition would, when attained with the positive sign, decode to the negative

endpoint. For instance \(B=2,k=1,n=2^{31}\) and all digits one gives that collision at width 32. A bound for one pair does not apply after several equal powers have been combined.

**Proof of error.** Each input remainder has magnitude at most \(1/Q\), including at \(\pm1\). In

\[
 xy-\bar x\bar y=(x-\bar x)y+\bar x(y-\bar y)
\]

use \(|y|\le1\) and \(|\bar x|\le1-1/Q\). Summing the two contributions gives \(n(1/Q+(1-1/Q)/Q)\). All entries equal to one attain this bound. Exact grid data with \(|x_i|,|y_i|<1\) have zero remainders. If more precision is needed without recomputing everything, the summable a posteriori bound \(\sum_i(|x_i-\bar x_i||y_i|+|\bar x_i||y_i-\bar y_i|)\)

remains valid. For input intervals about \(x_i,y_i\) of radii \(r_i,s_i\), add \(\sum_i(|x_i|s_i+|y_i|r_i+r_i s_i)\) by expanding each perturbation. This last radius handles independent uncertainty in the data even when grid error vanishes.

### How to realise the arithmetic

With \(B=2^{15}\), \(k=4\), \(n=128\), the slice bound is below \(2^{37}\) and the final bound is strictly below \(2^{127}\). A 64-bit word and a 128-bit word suffice. This example gives exact products of normalised 60-bit grid entries. At larger lengths or exponent spreads, partition the inner dimension into chunks satisfying the first cap, lift each chunk

separately and add in the wider ring with the second cap for the full length. If even one digit pair is too large, reduce \(B\) or widen the first word.

There is a uniform finite binary64 construction. Divide symbolically by \(2^{1024}\). All magnitudes are then below one and multiples of \(2^{-2098}\), since the least input quantum is \(2^{-1074}\). For \(n\le 2^{24}\), \(B=2^{30}\), \(k=70\), \(w=128\), the first bound is below \(2^{84}\), the second below \(2^{4224}\). Take \(W=4256=133\cdot32\). The

final physical dot is the signed numerator times \(2^{-2152}\). No floating scale need be formed. The computation costs 4900 slice pairs per real dot in this conservative construction. This proves feasibility in finite word arithmetic without a speed claim.

For the wide ring use little-endian limbs of radix \(R=2^{32}\), storing negative values modulo \(R^m\). A multiply-add into the current limb uses \(v=c+ab+h\) with the current limb \(c\), two input limbs \(a,b\) and carry \(h\) all in \([0,R-1]\). Thus \(0\le v\le R^2-1\). The low word is the new limb and the high word is again an admissible carry. For a

single multiplier limb at place \(i\), the identity \(v=(v\bmod R)+R\lfloor v/R\rfloor\) telescopes from place \(i\) upwards. The discarded last carry is a multiple of \(R^m\). Iterating over multiplier limbs proves modular schoolbook multiply-add. Sign extension of each **lifted** slice value before widening is essential. Zero extension of the width-\(w\)

residue of \(-1\) would add \(2^w\) to that term. Powers can be formed by repeated modular multiplication. For dyadic input, shifts, masks and sign changes suffice for splitting. All integer words must have well-defined wrapping semantics. Saturation, floating conversion inside a product and language-level undefined signed overflow are excluded.

Even a mixed-row algorithm is permissible if its polynomial identity is valid in the specified residue ring. Substituting additions, subtractions and multiplications into a polynomial identity over the integers commutes with reduction. In particular the seven-product block identity remains exact there. There is no division by a non-unit and no floating

evaluation of the identity. This is the precise sense in which this Ozaki-style method removes the need to exclude Strassen. It still requires the right operands, the correct ring operations and a correct implementation of the chosen identity.

### From an absolute bound to the audited predicate

An absolute enclosure alone does not imply the required error relative to \(S\). With \(Q=4,\ x=y=1/8\) both truncations vanish, so the true error is \(1/64=S\). The sharp uniform \(E\) allows this. A change of arithmetic needs an interface proof. The following two approaches supply it under different conditions.

* For a new interval calculation carry the enclosure through **every** consumer, including the tests for non-negativity. On a Gram diagonal the exact sum of squares permits intersection with the non-negative half-line. Re-run the downstream checks with the new enclosures.

* For the current finite-factor contract, reconstruct both \(T\) and \(S\) exactly, the latter by using absolute factors in the same construction. This can even check an existing candidate without recomputing a rounded arithmetic history. Write \(T=p/d,\ S=s/d,\ C=c/d\) on a common positive denominator, and let \(\delta\) be one if loss is permitted and zero

  otherwise. For a finite representable \(C\), test

\[
 20\cdot2^{1075}|c-p|
 \ \le\ (20J+1)2^{1022}s +20\delta J d .
\]

This is exactly the finite error condition after multiplication by \(20d\,2^{1075}\). Separately require \(s=0\Rightarrow c=0\), \(c\ge0\) on the specified diagonals, and any further sign premise of the caller. Reject non-finite inputs or results on this path. Keep the recorded length caps, layout, conjugation, contraction order and empty sums. These checks

give the finite clauses of `CheckPassed`, hence `Checked` since \((1+u)^J\ge1\). To use truncated slices instead, it suffices to budget \(|C-\widehat T|+stE\) against the tolerance with an independently certified **lower** bound on \(S\). Sign and zero still need separate tests.

For exact \(T\), rounding it once to nearest is one possible source of \(C\). When \(J\ge1\) and the nonzero exact result and its rounded value are in the normal range, \(|C-T|\le u|T|\le uS\). For a result below the normal range the absolute error is at most \(\eta/2\), sufficient on loss lines. For zero use zero. On the remaining cases the explicit test

decides acceptance for that candidate. Exact binary64 conversion can be implemented by comparing the two adjacent dyadics with the integer numerator after a shift, choosing the nearer and breaking ties by even parity. The earlier underflow example explains why an interface that can reject a call is necessary.

This is a prospective replacement. The existing integer route chooses coprime moduli and tables, enforces separate bit limits and tracks row remainders (`refs/buckmaster_ns/certificate/nsorbit/arith/residue_product.py:23-82`, `refs/buckmaster_ns/certificate/nsorbit/arith/residue_product.py:368-407`). It is a different implementation. No substitution has been

made in the certificate or in its audit.

### Scope of the formal proof

`ArithModelOzakiClosure.lean` is a standalone Std source for Lean 4.34.1, delivered as `uncompiled_source`. It proves the algebra for one entry. The audit uses a different environment (`refs/buckmaster_audit/lean-toolchain:1`). In the module `Within x r` means \(-r\le x\le r\). The word operations are specified on integers with explicit modular reductions.

| Statement | Mathematical content |
|---|---|
| `wordSumEq`, `recover`, `blockExact` | Reduction after every product and addition, centred lifting, capacity established from the digit bounds. |
| `decodeBound`, `ozakiExact` | Magnitude of a signed radix expansion and distributive equality of all \(k^2\) reconstructed terms with the exact grid dot. |
| `wordGrid`, `wideExact` | Modular reduction inside both slice sums, then exact recovery under the second capacity. |
| `ozakiBound` | Denominator-cleared sharp uniform inequality for all input numerators and representations satisfying the remainder conditions. |

In detail write \(x_i=X_i/(QD),\ y_i=Y_i/(QD)\) with \(D\) a positive common multiple of the rational denominators. The two residual hypotheses are \(|X_i-Dz(x_i)|,|Y_i-Dz(y_i)|\le D\), proved by the clipping construction. Only the column bound \(|Y_i|\le QD\) is needed once these hold. The conclusion is

\[
 \left|\sum_i X_iY_i-D^2P\right|
 \le n\{D(QD)+((Q-1)D)D\}.
\]

Dividing by \((QD)^2\) gives exactly \(E(n,k,B)\). Rewriting by `wideExact` gives the same statement for the fully modular sum. The proof accepts digits and remainder certificates. The construction of those certificates, the limb implementation, binary encoding, the finite-contract comparison and connection to the external program are separate mathematical

arguments above. The module imports no external audit definitions and makes no assertion of binary correspondence.

## Stage 13 and the sign of the last pivot

### What the sample establishes

The independent implementation reports 0 of 64 proved. Its breakdown is 30 structural and base point conditions (29 held in a trial), 33 for elimination and counting, and one for the justification of relations. The last check had yet to be integrated. The elimination had run only on constructed data. Some matrices sampled from certificate data defeated a

required bound. The report explicitly leaves the cause open (`refs/buckmaster_julia/STATUS.md:243-259`, `refs/buckmaster_julia/status/stages.toml:159-175`). The distinction matters. A failure to bound a matrix can occur before any global pivot is taken. The snapshot supplies neither the implementation nor the certificate data

(`refs/buckmaster_julia/README.md:3-11`, `refs/buckmaster_julia/README.md:55-59`). It gives no failing entries, rounding trace or rejected inequality. Consequently even the assertion that rounding caused the difficulty is unidentifiable here. The following test distinguishes possible causes given a front, meaning the matrix of variables currently being

eliminated and their surviving neighbours.

### Where to instrument the certificate program

| Operation | Evidence and diagnostic |
|---|---|
| Eliminate positive cell variables | `refs/buckmaster_ns/certificate/nsorbit/cells/elimination.py:137-153` shows the sign pattern in ordinary arithmetic. The ball branch at `refs/buckmaster_ns/certificate/nsorbit/cells/elimination.py:163-198` checks a preconditioned inverse residual below \(2^{-20}\) and subtracts a Gram term inflated by \(1/(1-e)\). Keep the residual and the diagonal allowance separately. |
| Eliminate negative row variables | `refs/buckmaster_ns/certificate/nsorbit/cells/elimination.py:210-248` changes sign, checks a residual below the code literal `1e-6`, adds a Gram term discounted by \(1-e\), then lowers the diagonal. For a square preconditioner \(L\) and positive block \(D\), \(\|LDL^*-I\|_2\le e<1\) implies \((1-e)L^*L\preceq D^{-1}\preceq L^*L/(1-e)\) by inversion and \(1-e\le 1/(1+e)\). This explains the opposite directions of the allowances. |
| Factor a dense front | `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:81-125` constructs indefinite candidates. `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:1202-1226` scales, subtracts a pivot shift and limits negative pivots. `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:1274-1301` checks the surplus against the shift and lowers the surviving block. `refs/buckmaster_ns/certificate/nsorbit/elimination/factor.py:1304-1327` already uses modular tiles and reconstruction. This path already has safeguards beyond a single rounded product. |
| Count and reconcile | `refs/buckmaster_ns/certificate/nsorbit/elimination/block.py:380-405` reconciles fronts and leaves. `refs/buckmaster_ns/certificate/nsorbit/assembly/final_system.py:589-617` doubles complex contributions in both counts, refuses an undercount or discrepant supplied index, and fails an excess when the index agrees. `refs/buckmaster_ns/certificate/nsorbit/count/count.py:50-67` requires equality with the independently checked free dimension, zero free-column charge and the other checks. Its aggregate retry limit differs from the per-front strict shift check. |
| Charge the finite rank terms | `refs/buckmaster_ns/certificate/nsorbit/count/count.py:152-184` checks two groups of \(k\) diagonal entries, their keys and their negative coefficient budgets, including the pin weight. `refs/buckmaster_ns/certificate/nsorbit/checks/clauses.py:203-213` and `refs/buckmaster_ns/certificate/nsorbit/checks/clauses.py:336-338` use coercivity, pin and transfer estimates downstream. The global free dimension cannot simply be replaced by the number of stored generators. |

### Exact Schur and inertia criterion

Write \(\operatorname{In}\) for the triple of positive, negative and zero counts. Over the rationals let

\[
 M=\begin{pmatrix}A&B\\B^T&C\end{pmatrix},\qquad
 T=\begin{pmatrix}I&-A^{-1}B\\0&I\end{pmatrix},\qquad S=C-B^TA^{-1}B,
\]

with \(M\) symmetric and \(A\) invertible. Multiplication gives \(T^TMT=A\oplus S\). Since \(T\) is bijective it preserves maximal positive and negative subspace dimensions and nullity. Hence \(\operatorname{In}M=\operatorname{In}A+\operatorname{In}S\), including zero pivots in the final block. A singular proposed pivot requires regrouping or a separate

nullspace argument. For complex Hermitian matrices use adjoints. Realification of each complex eigendirection gives two real directions of the same sign.

If \(A\prec0\) has order \(r\), then \(n_-(M)=r\) exactly when \(S\succeq0\). Strict positivity of \(S\) requires in addition zero nullity. For example, if \(C=Q-\gamma W\), \(W\succ0\), \(\gamma>0\), and \(Bx=0\) encodes the side conditions, then on that kernel \(x^TQx\ge\gamma x^TWx\). This is one precise way an index bound can pay for a coercive estimate.

It also works with a certified lower form \(M_0\preceq M\) satisfying \(n_-(M_0)\le r\), since any negative subspace for \(M\) is negative for \(M_0\). The alignment is essential. For \(\operatorname{diag}(-1,1)\) the single condition that the second coordinate vanish leaves a negative line. A dimension count alone cannot select the right constraints.

**Obtaining the enclosure from uncertain blocks.** Take a rational inverse \(K=A_0^{-1}\) at the centre and perturbations \(A=A_0+F,\ B=B_0+G,\ C=C_0+J\) bounded entrywise in absolute value by \(U,V,Z\). All pivot and trailing blocks are symmetric. Put \(P_0=KB_0\) and \(T_0=\left(\begin{smallmatrix}I&-P_0\\0&I\end{smallmatrix}\right)\). Multiplying out

\(T_0^T M T_0\) before enclosing gives the same pivot \(A\), cross block \(G-FP_0\) and trailing block

\[
 S_0+J-G^TP_0-P_0^TG+P_0^TFP_0,\qquad S_0=C_0-B_0^TKB_0 .
\]

Eliminating this new cross block gives the original \(S\) exactly. In particular the remaining inverse term is quadratic in the cross residual. If \(\||K|U\|_\infty<1\) in the maximum row-sum norm, the geometric series gives

\[
 |A^{-1}|\le N=(I-|K|U)^{-1}|K|,
 \quad |S-S_0|\le Z+V^T|P_0|+|P_0|^TV+|P_0|^TU|P_0|+D^TND,\quad D=V+U|P_0|.
\]

Indeed \(|(KF)^j K|\le (|K|U)^j|K|\) by induction. The same bound keeps every \(A_0+tF\) invertible for \(0\le t\le1\), hence preserves its inertia by continuity. The bars on matrices denote entrywise moduli. Symmetrise the final radius by taking the smaller of transposed bounds. The displayed sufficient condition may be conservative. The next test is exact

for the resulting box. Doing the congruence symbolically first can preserve cancellations that interval evaluation of two separate large terms loses.

**Sharp rational test for a Schur enclosure.** Suppose a verified calculation encloses the *complement itself* in the real symmetric box

\[
 S_0+E,\quad E=E^T,\quad |E_{ij}|\le R_{ij},
\]

where \(R\) is symmetric, entrywise nonnegative, and both tables are rational. For a rational target \(\eta\), every member strictly dominates \(\eta I\) if and only if

\[
 S_0-\eta I-D_s R D_s\succ0
 \quad\text{for every }D_s=\operatorname{diag}(s),\quad s_i\in\{-1,1\}.
\]

Necessity follows by taking these actual vertices. For sufficiency choose \(s_i\) to have the sign of \(x_i\), arbitrarily at zero. Then \(x^T E x\ge-|x|^TR|x|=-x^TD_sRD_s x\). The same proof gives the weak inequality. Negating every sign changes nothing. Thus in dimension \(m\ge1\), at most \(2^{m-1}\) tests of rational leading principal minors decide

strict positivity by Sylvester's criterion. For weak positivity test all principal minors. This is exact for the box. Loss of correlations can make the box larger than the attainable set. Applying the vertex rule before forming the complement would be unsound in general. For \(A=-1\), \(B\in[-1,1]\), \(C=0\), both endpoints give \(S=1\), whereas the centre

gives zero.

A cheaper sufficient test uses a rational invertible change of variables \(P\). Enclose \(P^T(S-\eta I)P\) by a centre \(G\) and radii \(U\), taking \(U=|P|^T R |P|\) if necessary. Check

\[
 G_{ii}-U_{ii}>\sum_{j\ne i}(|G_{ij}|+U_{ij})
\]

for every row. The inequality \(2|x_i x_j|\le x_i^2+x_j^2\) proves positivity. A candidate inverse triangular factor is useful even if it was found approximately, provided its entries are fixed as rationals and the bounds are recomputed. Rejection here can trigger the sharp test on a small unresolved block.

**Sharp scalar cancellation threshold.** For a pivot \(s=c-q\) with two independently uncertain terms \(c\pm u\), \(q\pm v\), the attainable interval is exactly \([s-u-v,s+u+v]\). Strict positivity survives precisely when \(s>u+v\), and either nonzero sign survives precisely when \(|s|>u+v\). The endpoints use opposite errors. With relative error budgets

\(u=\epsilon|c|, v=\epsilon|q|\), the relative condition number for nonzero \(s\) is \((|c|+|q|)/|s|\). This threshold concerns uncertainty in the operands. It does not assign independent errors to correlated expressions.

### An exact failure and recovery using representable inputs

Set \(d=2^{-56}\), \(b=1+3\cdot2^{-28}\), \(c=1+3\cdot2^{-27}+2^{-52}\) and

\[
 M=(-1)\oplus H,\qquad H=\begin{pmatrix}1&b\\b&c\end{pmatrix}.
\]

All entries are binary64 numbers. In the binade starting at 1 the spacing is \(16d\). Above the grid point \(1+3\cdot2^{-27}\), the exact square \(b^2\) lies \(9d\) higher. Rounding to nearest therefore gives \(c\). A separately rounded product followed by subtraction returns zero. The true pivot is \(7d\). A fused evaluation of \(c-b^2\) with one final

rounding gives \(7d\) exactly. Directed bounds on the separate product give a pivot enclosure \([0,16d]\), which cannot certify strict positivity. In the cancellation criterion the product error alone reaches the margin.

Now allow \(c'=c+e\) with \(|e|\le d\). Pin the first coordinate of \(M\) to zero. The exact factorisation on the remaining coordinates is

\[
 H(e)=\begin{pmatrix}1&0\\b&1\end{pmatrix}
       \operatorname{diag}(1,7d+e)
       \begin{pmatrix}1&b\\0&1\end{pmatrix}.
\]

The inverse right factor is the rational shear with upper entry \(-b\). After congruence the second pivot lies in \([6d,8d]\), so interval Cholesky can enclose its square root in \([2\cdot2^{-28},3\cdot2^{-28}]\) just by squaring endpoints. Inertia is \((2,1,0)\). On the pinned plane the least eigenvalue is at least \(6d/(1+c+d)\), since the determinant is

at least \(6d\) and the largest eigenvalue is at most the trace. At \(e=-7d\) a null direction appears. At \(e=-8d\) there is an extra negative direction, and no precision increase can prove positivity uniformly over a box containing that member.

For a real failing sample, retain its variable map, source intervals and dependencies, lowered diagonal, pivot order, requested shift and first rejected comparison. Replay the same bound with exact rational centres, then propagate the source intervals through a verified congruence. A passing replay isolates avoidable numerical loss only if it proves the

original target on the same admissible inputs. A failing box calls for tighter enclosures or a feasible counterexample. A negative vector for a lowered surrogate alone need not refute the underlying form. This witness establishes a mechanism and a repair on explicit data. The cause and resolution of the reported sample failures remain open.

## What the numerical statements buy

The last 54 tests combine the stored bounds in 200-bit balls. There are also checks of the closing constants and 92 side conditions (`refs/buckmaster_audit/RESULTS.md:51-65`). To see the order of implication, let \(W\) be the approximate profile, \(v\) its correction, \(B\beta\) the auxiliary force, \(T\) the linear similarity operator and

\(C_Wv=W\cdot\nabla v+v\cdot\nabla W\). All identities here are tested against solenoidal fields. With \(D=TW+W\cdot\nabla W+B\beta^a\), solving

\[
 (T+C_W)v+B\beta+v\cdot\nabla v=-D
\]

leaves precisely \(-B(\beta^a+\beta)\) in the original profile equation. Thus a small defect and an energy bound still leave the finite-dimensional cancellation to prove. The code tests frame invertibility and component inclusions in `refs/buckmaster_ns/certificate/nsorbit/final.py:609-647` and the strict nontriviality margin in

`refs/buckmaster_ns/certificate/nsorbit/final.py:656-657`. Separate arguments transfer the count to the weighted estimate and the estimates to an orbit (`refs/buckmaster_audit/RESULTS.md:67-72`). Existence of the orbit is in turn distinct from the construction with compactly supported or periodic initial data (`refs/buckmaster_ns/lean/README.md:23-63`).

**No forced-flow inference.** The comparison manuscripts are themselves about unforced flow (`UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md:13-17`). A finite rank test there cannot by itself certify the margin here. For example, the determinant-one shears with upper off-diagonal \(10007m\) all reduce to the identity modulo 10007, while an input \((-10007m,1)\)

maps to \((0,1)\). Their least singular values tend to zero as \(m\to\infty\). Likewise a threshold for inverting a finite register only measures what is lost by its observation map. The companion proof constructs velocity and force histories agreeing under any fixed finite set of linear spatial probes, yet differing on the unforced equation. It

distinguishes the projected residual, the free directions of the form and the unstable projection for the return map. An implication between those problems would need additional hypotheses that identify the operators, discarded directions, forces, norms and limiting process.

The exact replacement and the inertia test isolate two places where software-dependent reasoning can be reduced. They leave intact the remaining hardware, library, data and analytic obligations. Neither supplies a verdict on an unreleased sample or on a replay that has not been carried out.
