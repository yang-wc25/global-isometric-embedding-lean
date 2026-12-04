# Independent review of window 9

The mathematical source is `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The inspected Lean source snapshot is `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`. This review covers TeX 3292–3718 and the inputs at 2218–2307, 2382–2504, 2519–2614 and 3195–3288. The finite-state, scalar and moment lemmas listed below were compiled independently. The analytic chain remains open in Lean.

## First unclosed dependency

The first upstream proof needed in the order of this chapter is 3333–3351. Installation must produce one global smooth reference for the **given** metric, the chosen input amplitude, the fixed height, and the common finite coefficient class. Lines 2291–2299 state the metric bound, and 2351–2355 identify its coefficients. Explicitly, if \(\phi(y)=x_c+sy\), the native metric is \(s^{-2}\phi^*g\), whose matrix is \(g(x_c+sy)\). Native and physical Gram tensors transform by the same rule. The subtraction of the baseline value at each chart center contributes a chart-dependent translation. Apply the global Gram update to the physical maps first, then pull it back and divide by the scale factors. This identifies the differentials without gluing the chart-centered reference values. A definition and chart transport identity resolve the local notation \(g_*\) at 2298. Constructing this reference remains an Installation obligation. The input should quantify the block-zero threshold on the whole allowed class *before* realizing its member and its physical scales. The first threshold cannot be obtained by asking for ever smaller defects on independently built references with ever larger response constants.

The next unclosed dependency is 3361–3375. Lines 2597–2613 state exactly the two estimates at arbitrary fixed output grade, and lines 3252–3276 conclude them for one global position. Taking \(k=M_{r+1}\), \(b=b_s\) gives the velocity grade \(k+2\), the placement bound, and the full tensor residual in the required norms for the *same* \(V\). Q04 accepts arbitrary smooth tensor forcing with the indicated tables, which allows the choice \(h S_b D\). The loss-bearing choices in 3195–3249 are made before the final smallness bound on \(h\). The Q04 consumer needs all of these quantifiers in one proved theorem. Combining two independent existence results for the two bounds loses this conclusion.

To discharge that application, fix the grade, elect its parameters, and prove the high coefficient tables from signed smoothing and the refined bounds at 2443–2477. The finite-step constants and smallness threshold must cover every admissible state at these tables. Later blocks can use the attained fixed reference. The high jets at the as-yet unknown *end* of a block cannot enter the next threshold. Lines 2481–2504 address overlap when the physical scale is selected late. These are specific producer and consumer obligations. The manuscript contains the corresponding estimates. The identified gaps concern Lean certificates. This audit found no numerical inconsistency in the block argument.

## Checks on the actual iteration

| TeX | Independent check | Formal obligation |
|---|---|---|
| 3378–3455 | Use the normal projector and the polar factor of its restriction to the fixed frame. The mean-value formula divides out \(\mu\) before spatial differentiation. The signed kernel construction corrects a dilated positive bump by functions dual to the finitely many moments. The correction has arbitrarily small \(L^1\) cost for each fixed order. | Retain the absolute reference jets through order three, the multiplier derivatives and the same kernel's uniform \(L^1\) bound. Choose the smoothing width below a fixed chart buffer. Large order-dependent norms of kernel derivatives are allowed. |
| 3474–3497 | The worst preceding-block ratio is \((64/129)(1+1/4096)\). The resulting lower bounds on the relative width margin and the large-grade exponent are \(863/264192>0.0032\) and \(83099375/16512>5000\). Also \(10000/2048=625/128>4.88\). Since \(a\le 2^{-15}\), \(K_r=\lfloor1/(4096a)\rfloor\), so \(AK_r\le4097/16777216<0.00025\). | The rational leaf supplies four comparisons. The independently checked real lemma also propagates them through the floor and ceiling for admissible inputs. The recurrence, initialization and both possible predecessor blocks still have to supply those inputs. |
| 3520–3576 | Bilinearity gives exactly the negative term \(-2G(d(W-S_bW),dV)\). In the two Taylor remainders the unweighted bounds are \(b^{M-i}u^{-M}\) and \(b^{M+2-i}u^{-M}\). Use the direct bound at \(i=M\) in the first. Two additional derivatives of the velocity cost \(v^{-2}\) for the high position table. | Transport all three tensors in the same charts, including derivatives of partition functions. No sign or derivative-order discrepancy found. |
| 3589–3634 | For \(i\ge1\), \((u_j/v_\ell)^i\le u_j/v_\ell\) within a block. The resulting sum costs at most \(C_r u_j\sum h_\ell^{2/5-3A}\). Uniformly bounding the *unnormalized* \(H_j\) first permits promotion without paying \(h_j^{-1}\) on the incoming high jets. | \(C_{\rm start}\) may depend on this block's starting jets and \(\mu^{-1}\). The same constant must work on all admissible finite continuations of that fixed start. |
| 3636–3669 | Summing the quotas gives \(\rho/4\). Fixing the next threshold before prolongation and using \(h_{j_0+l}=h_{j_0}^{q^l}\) give one finite exit bound for all legal continuations of the fixed start. For each fixed \(k\), only finitely many earlier blocks are exceptions to \(K_r\ge k\). | Attach each next block to the actual successful endpoint. A movement majorant for each physical increment can use \(t_j=C_{r(j)}h_j^{1/3}\) and sum by blocks. Physical conversion adds a finite order-dependent factor since \(s,\mu\) are fixed. |

## A candidate bridge for the kernel bound

The source's Gram correction at 3424–3440 proves the scalar kernel construction on paper. There is also a direct way to extend the export's fixed-order kernel existence result to the same quantitative statement. Choose its signed kernel $K_0$ with support in the ball of radius $1/2$. Choose a nonnegative smooth unit-mass bump $b_t$ of radius $0<t<1/4$, then set $K=b_t+K_0-b_t*K_0$, where $*$ denotes Euclidean convolution. By Fubini and the multi-index binomial formula, each moment through order $M+2$ of $b_t*K_0$ equals the corresponding moment of $b_t$. Only the constant moment of $K_0$ survives in the expansion. Thus $K$ has unit mass, all required cancellations, and support in the ball of radius $3/4$. The mean-value bound gives $|K_0-b_t*K_0|\le t\sup_x\|DK_0(x)\|$ pointwise, and the difference vanishes outside the unit ball. Multiplying this bound by the unit ball's volume and choosing $t$ small gives $\|K\|_1\le1+2^{-M}$. This stays within the same smoothing lemma and supplies a candidate proof from the exported kernel. Its Lean implementation and the chartwise smoothing estimates remain open.

## Limit and quantifiers

In one chart around each point, transfer the physical derivative majorant through a relatively compact overlap into the extended chart in the series theorem. Shrink once independently of the order, then use an order-dependent bound on that overlap. This establishes smoothness and pointwise derivative convergence of the actual partial sums. Use \(\delta_j=\mu\sqrt{h_j}\) and the transported normalized original defect in `smooth_repair_series_metric_limit`. Its full residual identity yields the prescribed metric on that same sum. No chartwise choice of a limiting immersion is required. Positive definiteness applied to a kernel vector gives derivative injectivity.

The lower chord bound in 3688–3702 uses the preexisting **injective** height on the compact complement of a diagonal neighborhood as well as immersion near the diagonal. For pairs in one component a uniform bound on the differential of the height discrepancy bounds their discrepancy by its norm times intrinsic distance. For pairs in distinct components the corresponding bound uses *twice* the uniform value error, with a strict margin. A one-component source needs no cross-component minimum. Take the empty-domain branch before any positive margin or nonempty atlas is selected. On the resulting single Euclidean map, continuity, global injectivity, and compact-to-Hausdorff embedding finish the topological assertion. These checks use no orientation or parallelization. The dimension remains the starting target; a proof of the absolute outer threshold is a separate dependency of the endpoint.

## Independent Lean check

The following commands were run from the project root on Lean 4.35.0, revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The source checksum was `ef55adca9672b6b78f6920dd423876b9e17dbac3260ffb2867577da6eca0688a`.

```sh
lean --version
sha256sum CriticalEmbedding/Convergence/Checks/BlockControl.lean
lean -DwarningAsError=true CriticalEmbedding/Convergence/Checks/BlockControl.lean
```

```text
'CriticalEmbedding.Convergence.Checks.finiteFirstExit' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.Convergence.Checks.rationalMargins' depends on axioms: [propext, Classical.choice, Quot.sound]
exit 0
```

`Continuing` records finite predecessors connected by `step`, each post-start test failing. `advance` extends every such predecessor. `forced` says that one further legal step after any such length-\(N\) prefix succeeds. The conclusion supplies a realized successful step after \(n\) failures for some \(n\le N\), allowing success on the first operation. It does not presume an infinite state sequence. For the intended application, `step` must include the smooth displacement, true update, scales and simultaneous bounds, and the state must retain the data needed to concatenate histories. The estimates on all continuations are precisely the unpaid premises of this control lemma.

The blueprint orders the true-map transfer and low movement budget before finite exit. The proposed chart-limit adapter retains one chart neighborhood per point and a summable per-operation majorant. Its normalized metric substitution and the use of the given metric's positivity field agree with the pinned source signatures. The Std declarations prove the finite control implication and four constant comparisons. The source-level proof and axiom audit of the global embedding theorem remain pending.

### Real block scale margins

The independent check of `blockScaleMargins` used `lean -j1 -DwarningAsError=true CriticalEmbedding/Convergence/Checks/ScaleMargins.lean` on SHA-256 `3176eb659becc858b969e177d547dac2ac6987d3b5b47c698be8c194f344985d`. It exited 0 and reported only `propext`, `Classical.choice` and `Quot.sound`. From the given upper bound on $B$, $0<a\le2^{-15}$ and $0\le2\beta\le a/4096$, this proves all four claimed real inequalities with the actual integer grades. Deriving those bounds from the elected block parameters and proving their limiting behavior remain separate. The [independent transcript](Checks/scale-margins-independent.log) records the full import path and checksum.

### Block budget and moments

An independent check ran `lean -j1 -DwarningAsError=true CriticalEmbedding/Convergence/Checks/BlockBudget.lean` on source SHA-256 `5a5f881372050cc06137486cea9643155589e4c6abf06ca78a8905c571d704ff`, with the locked packages' compiled library directories in `LEAN_PATH`. It exited 0. The four `#print axioms` results for `finite_prefix_quota`, `summable_of_block_quotas`, `signed_correction_norm` and `corrected_moments` each listed only `propext`, `Classical.choice` and `Quot.sound`. The [independent transcript](Checks/block-budget-independent.log) gives the exact invocation and results.

The quota proof applies to all finite prefix lengths. The summable grouping theorem assumes finite blocks, unique coverage, nonnegative costs, and a summable upper quota, as provided once the actual blocks and their estimates are constructed. The two kernel identities require the positive degrees, the normalized dilation, and the actual dual functions on that finite moment set. For instantiation, define the integral moments on the vector space of functions with common compact support and the required integrability. Map the same constructed smooth function into $L^1$ to use its norm estimate. Higher polynomial moments need not exist for general $L^1$ elements on all of Euclidean space.

## Independent audit of the quantitative kernel update

The three new scalar-kernel sources were independently rebuilt in a fresh
output root; the final module used both newly generated predecessor objects.
All commands returned 0 under `-j1 -DwarningAsError=true`. The eight new public
theorem queries list only `propext`, `Classical.choice`, `Quot.sound`.
`Checks/uniform-kernel-independent.log` records the actual source hashes and
outputs. The same witness K satisfies every conjunct for all natural d,M,
including zero; every integral exchange has compact-support integrability.

The old Gram and convolution routes above are alternative candidates. The
quantitative scalar existence obligation is now discharged by translated
Lagrange nodes and the actual weighted kernel. The remaining L01 operator
estimate requires the manifold chart, cutoff and tensor-transport proofs;
it is not a consequence of scalar existence alone. No theorem producing the
actual global correction sequence or proving Theorem 1 has been introduced.
