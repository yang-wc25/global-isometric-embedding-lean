# Independent audit of the prescribed adjoint and kernel extension

The contracts for both concrete tests were fixed in `METRIC_OPERATORS_PACKET_PLAN.md` (SHA-256 `24e8b26fe6eb2c112ae6cdb80599c9e45358546f647332a044f8b3e589c3074a`). Their public statements have no hypotheses. Each example obtains the tested facts from the actual producer applied to explicit data.

| Operator | Producer source SHA-256 | Imported object SHA-256 | Successful source receipt |
|---|---|---|---|
| UT28 prescribed adjoint and floor | `4dac8743af7a9c2255874ef74a8586781745cc4293885534129a8aed25e7be79` | `716d5743641fd6e449b15c511ed627dceb83981fe5dd1703adce8df5209746d7` | `prescribed-metric-floor-source-02.json` |
| UT29 prescribed kernel extension | `4e596f4a01d7fa123b241e7279ae7c514ab854af49ab52693d3f7a662084f26c` | `230dce621493b919d580600e3703ad9273eb6d17a7846b2d6d8e896d66023a5f` | `metric-kernel-extension-02.json` |

## The same line with two prescribed metrics

Over a point with one mark, both the domain and residual target of the row are the actual trivial real line. The source metric is $4xy$ and the target metric is $9xy$. Each positive bilinear form defines its own continuous metric on the given topology. The held map has zero-dimensional target, hence every scalar belongs to its actual kernel. The residual row is the identity and its restriction is onto. These properties are proved on the typed bundle maps.

In the pairing from UT28 put the actual kernel vector $w=1$. The resulting identity $4D(y)=9y$ characterizes the same $D$ for every input and yields $D(y)=9y/4$. The neighborhood floor for this operator supplies a positive witness $\kappa$. Its inequality at the unique material point, unique mark and $y=1$ gives $3\kappa\le9/2$. The test keeps the producer's witness, its positivity, its upper bound and its inequality for all scalars. This detects both the two metric factors and the direction of the adjoint.

## The same projection and ambient extension on a Euclidean plane

Use the Euclidean model indexed by `Fin 2` as the ambient plane. Over a zero-dimensional Euclidean base, the actual held row reads the second coordinate. Its kernel carries the atlas produced by Foundations and re-expressed in the Euclidean kernel model. The smooth kernel map reads the first coordinate on this actual subtype. Constancy on the singleton base proves regularity of the metric, the held family and the kernel family, including their actual Hom-bundle atlases.

The prescribed bilinear form is $g(v,w)=\langle v,w\rangle+(v_0+v_1)(w_0+w_1)$. Symmetry follows from real inner-product symmetry and commutativity of multiplication. The form dominates the square of the original Euclidean norm on the diagonal, giving positivity and a bounded unit sublevel in that norm. Thus its matrix has diagonal entries 2 and off-diagonal entries 1 with the ordinary underlying topology.

Use specifically the codomain restriction of the original bundle metric projection, $P$. For $p=P v$, its second coordinate is zero by kernel membership. UT29 provides $g(v-p,e_0)=0$ for this $P$, so $2(v_0-p_0)+v_1=0$. The ambient extension is the actual operator $A=T\circ P$, whence $A(v)=v_0+v_1/2$ and $A(e_1)=1/2$. The public result also retains UT29's ambient Hom smoothness and equality of its restricted continuous linear map with $T$. Its restricted surjectivity is the one obtained from the kernel witness $t e_0$ and UT29's stated implication.

These tests concern two explicit metric operators. Applying them to the manuscript still requires its physical input rows and the reference epimorphism; the global embedding theorem remains open.

## Independent Lean results

The reader was compiled with the pinned Lean 4.35, one thread and warnings treated as errors under the shared build lock. Both producer sources, both imported objects and the reader were hashed before and after execution. All five identities agree on the successful run. The imported reader object was written in the independent review build.

| Attempt | Strict exit | Observation |
|---|---:|---|
| 01 | 1 | The scalar test required explicit square-root computations and fixed point universes. A typed continuous linear map was needed to add the real inner product to the rank-one bilinear form. The source also triggered strict instance/simplification style warnings. |
| 02 | 1 | All four declarations printed the three usual dependencies. An unused simplification argument still failed the strict source run. |
| 03 | 0 | The exact four expected public names and all native dependencies were verified in 7.317677 seconds. |

Each native query returned `propext`, `Classical.choice` and `Quot.sound` on successful run 03. The queried production names are `CriticalEmbedding.NewBatch05.exists_prescribed_metric_kernel_adjoint_floor` and `CriticalEmbedding.NewBatch05.smooth_metric_kernel_extension`. The queried consumers are `CriticalEmbedding.NewBatch05.ChecksMetricOperators.same_fiber_two_metric_adjoint_floor` and `CriticalEmbedding.NewBatch05.ChecksMetricOperators.nondiagonal_metric_kernel_extension`.

| Frozen item | SHA-256 |
|---|---|
| Reader source | `f99c2f2e168cb5d8ba511625e32b69544153b9760fca1e96736915c6d47e476f` |
| Native output | `0d1b7d2545abe92768b5194de82d8e2902804a69cb000cc6cb94beb5a9163b0a` |
| Independent receipt | `3b7927a0cfc4b6f00b6aabd3aa5b559f760d94e68a43985416e8c19399bd8e94` |
| Independent reader object | `d365cf66a60715fa80f9ebd7aa46cfd63f36049ce8d87cf33732ef40126e98af` |

The complete raw outputs and receipts for attempts 01–03 are under `verification/checks-metric-operators-independent-NN.{log,json}`. Each exact input is preserved under `verification/attempt-sources/ChecksMetricOperators-NN.lean`.
