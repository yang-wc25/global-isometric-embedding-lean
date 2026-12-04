# Fixed-energy compression: reusable declarations

Window 5, phase 1. The initial target snapshot is `349ac48fa159f454cdab696d10c332cbfcc2e09e`. The subsequent main `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` tracks a Lake manifest. Phase 1 remained in force. The TeX commit is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1479–1563. The following evidence concerns exact upstream revisions. The full election and topology signatures are documented in Markdown. The separate Phase1 Lean file implements the pointwise fiber formulas.

## Fiber algebra and bundle calculus

Each Mathlib path below is a module name under `Mathlib.`. The pinned checkout reports `56a005855ea17e0b0958f73ec801ae140b0a1679` and its root LICENSE is Apache-2.0. These are declaration names read in source. [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)

| Module and source line | Declaration | Use and hypotheses |
|---|---|---|
| `Algebra.Module.Submodule.Ker`, 59 | `LinearMap.ker` | Gives the actual submodule of vectors mapping to zero. Apply it to the held map over each mark, then to the elected compression on that kernel. A smooth bundle of kernels still requires construction. |
| `Algebra.Module.Submodule.LinearMap`, 142, 146 | `LinearMap.domRestrict`, `LinearMap.domRestrict_apply` | Restrict the masked linear functional on the stress fiber to the held kernel at that mark. This also restricts the enlarged polynomial to the same kernel at each angle. |
| `Algebra.Module.LinearMap.End`, 314, 323 | `LinearMap.smulRight`, `LinearMap.smulRight_apply` | For a real linear functional `t` and vector `v`, gives the map taking `Q` to `t Q • v`. Sum it over the named indices to obtain the compression. |
| `Algebra.Module.Submodule.Range`, 90, and `LinearAlgebra.FiniteDimensional.Lemmas`, 173 | `LinearMap.range_eq_top`, `LinearMap.finrank_range_add_finrank_ker` | For a surjective map on a finite-dimensional real source, identify its range with the entire target and compute the dimension of its actual kernel. |
| `Analysis.InnerProductSpace.PiL2`, 317, 781 | `EuclideanSpace.single`, `EuclideanSpace.basisFun` | Take the four orthonormal input energy directions. Sum their squared output norms for the Frobenius energy. The norm instance on a continuous linear map is the operator norm. |
| `Analysis.InnerProductSpace.SingularValues`, 95, 197 | `LinearMap.singularValues`, `LinearMap.singularValues_pos_iff_lt_finrank_range` | On finite-dimensional real inner product spaces, `0 < A.singularValues j ↔ j < Module.finrank ℝ A.range`. The indices for rank-three and full-target floors are respectively 2 and `h - 1` for `0 < h`. Uniform continuity across varying fibers is a separate obligation. |
| `Analysis.SpecialFunctions.Trigonometric.Angle`, 32, 253, 265 | `Real.Angle`, `Real.Angle.sin`, `Real.Angle.cos` | Angles are modulo 2π. Build each character using the given integer row acting on the original p-torus. Preserve the linear energy-coordinate change at both evaluation and differentiation. |
| `Topology.Algebra.Module.FiniteDimension`, 307 | `LinearMap.toContinuousLinearMap` | Identifies algebraic and continuous linear maps under the finite-dimensional/Hausdorff topological-vector-space hypotheses at the real fibers. Smooth dependence on the base is extra. |
| `Geometry.Manifold.VectorBundle.Hom`, 77, 332 | `contMDiffAt_hom_bundle`, `ContMDiff.clm_bundle_apply` | Smooth bundle Hom in coordinates and evaluation of a smooth Hom field on a smooth vector field over the same base map. Establish the smooth vector bundle, total-space and model-with-corners instances first. These include the boundary of the pulse interval. |

## Existing Yang and SphereEversion sources

| Source and pin | Exact declaration or location | Reuse boundary |
|---|---|---|
| `yang-wc25/global-embedding-lean` at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` | `GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness`, theorem `GlobalEmbedding.Paper.manifold_finite_operator_smooth_iff` | On a charted base, for fixed normed spaces V and W with V finite dimensional, smoothness at a point of a field from M into continuous linear maps V → W is equivalent to smoothness there of every vector evaluation. Apply within bundle charts and check transition laws. |
| Same export | `GlobalEmbedding.Targets.FiniteParameterAvoidance`, theorem `GlobalEmbedding.Paper.finite_parameter_avoidance` | On an open Euclidean parameter domain and second-countable boundaryless source with model dimension a, a selected zero incidence with joint derivative rank at least k > a projects to a set of Lebesgue measure zero. Possible chart-level tool for line 1546, with interior and boundary handled as separate strata on Y at line 1548. The conclusion gives measure, while lines 1515–1522 require countable smooth image covers and deletion with local coefficients. |
| Same export | `GlobalEmbedding.Paper.InducedMetric`, `GlobalEmbedding.Paper.inducedMetric`, `GlobalEmbedding.Paper.inducedMetric_apply`; `MainTheorem.lean`, `GlobalEmbedding.small_image_isometric_embedding` | The public Foundations target already uses the induced bilinear form. The old endpoint takes an explicit `IsParallelizable` proof, assumes n ≥ 3, and outputs dimension n(n+1)/2 + 1. There is no endpoint adapter from this result to the present target. |
| `leanprover-community/sphere-eversion` at `33ab3d626854a0f0f04ed5772e3102d652e96475` | `SphereEversion.ToMathlib.Geometry.Manifold.VectorBundle.Misc`, `FiberBundle.chartedSpace_chartAt_fst` and `FiberBundle.chartedSpace_chartAt_snd`. The export already carries those names in `GlobalEmbedding.External.SphereEversion.ToMathlib.Geometry.Manifold.VectorBundle.Misc`. | Chart projection and fiber-coordinate identities for existing bundles. Exact upstream module blob `26a8887bf5a4005db35e65fef796aaaf84130718`. Adding the upstream module as well would duplicate declarations. Its manifest pins the same Mathlib SHA. Upstream LICENSE blob `8dada3edaf50dbc082c9a125058f25def75e625a` and adapted source header identify Apache-2.0. |
| `yang-wc25/global-embedding` at `e81c8183cb1d6c7ccd6ef7643fa292ec31afe991` | Archive README blob `1634d0939522d94fb2f597ce2117d0c799dfb090` distinguishes accepted and candidate modules. `lean/lean-toolchain` is Lean 4.35.0. | No Stress module adopted from the archive. No root LICENSE at this pin (GitHub contents 404). A matching filename or archive verification number does not certify a declaration for this application. |
| `ivwumupy/JanetCartan` at `bfbed1e1b5b191c0932f05b597406dc6e9374db1` | `JanetCartan.Geometry.IsometricEmbedding.Main`, `JanetCartan.exists_local_isometric_embedding` (line 40), `JanetCartan.exists_local_isometric_embedding_on` (line 60). | At a specified point and dimension ≥ 5, the result gives an open neighborhood, a smooth embedding on that neighborhood, and preservation of the given metric there. The second declaration allows a metric given on an open subset. TeX line 27 cites this result for comparison. No Stress input follows from the local endpoint. |
| Same local repository | `JanetCartan.LinearAlgebra.DetectorGram`, `JanetCartan.DetectorGram.exists_uniform_weightedGram_lower_bound` (line 134). | On a compact parameter set, finitely many continuous real linear forms on a **fixed** finite-dimensional real inner product space that detect every nonzero vector, with continuous strictly positive weights, have a common positive Gram bound. For actual masked rows place the mask in the linear form, with unit weights. Moving fibers first require orthonormal bundle charts on finitely many compact pieces and verified detection. This gives a possible C05 adapter, with no new fixed-energy election. |

The public Yang export has no root `LICENSE` in its pinned tree. `THIRD_PARTY/README.md` and the corresponding license files specifically cover adapted sources. A blanket license for copying original Yang modules was not identified. The proposed uses reference imported declarations. [Yang export](https://github.com/yang-wc25/global-embedding-lean/tree/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b) · [SphereEversion manifest](https://github.com/leanprover-community/sphere-eversion/blob/33ab3d626854a0f0f04ed5772e3102d652e96475/lake-manifest.json)

The JanetCartan Git tree contains no LICENSE, COPYING or NOTICE file by those names. Its Lean toolchain is 4.35.0 and manifest pins the same Mathlib SHA. GitHub listed no push, pull-request or workflow-dispatch run at this commit in the queries used here. No local build of that project was run by this worker. [Local theorem](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/Geometry/IsometricEmbedding/Main.lean) · [Detector Gram lemma](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/LinearAlgebra/DetectorGram.lean)

## Checks and their scope

| Check | Observed result |
|---|---|
| Runtime `lean --version` and `lake --version`, invoked at the shared extracted `lean-4.35.0-linux/bin/` | Both exit 0. Lean 4.35.0 x86_64, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Lake 5.0.0-src+eb6cafb. |
| Pinned source checkouts, `git rev-parse HEAD` | Both exit 0 and match the Mathlib and Yang export pins in the table. |
| Pinned Mathlib Actions run 38419929125 | `ci / Build` job 115374261961 succeeded. [Mathlib CI](https://github.com/leanprover-community/mathlib4/actions/runs/38419929125/job/115374261961) |
| Pinned SphereEversion Actions run 39580360127 | Job 119156161906 step 5, `Build project`, succeeded. Step 8, `Check declarations`, failed, so the job conclusion is failure. [Step evidence](https://github.com/leanprover-community/sphere-eversion/actions/runs/39580360127/job/119156161906) |
| Pinned Yang export historical CI | The window lead read job 125277361726 in run 41445467545. The old project build succeeded, and its old endpoint reported `propext`, `Classical.choice`, `Quot.sound`. [Export CI](https://github.com/yang-wc25/global-embedding-lean/actions/runs/41445467545/job/125277361726) |
| Stress declaration lookups | The available 14 Mathlib lookups compiled from stdin (exit 0). A broader lookup with singular values and two Yang imports stopped at the missing `Mathlib/Analysis/InnerProductSpace/SingularValues.olean` (exit 1). They remain source-verified candidate imports. Independent compilation of the 14-check file with `-j 1` under concurrent load timed out at 45 seconds. |
| Stress conclusions | The high-level signatures are in Markdown. No S01–S04 existence theorem or new global endpoint is certified by the upstream checks. |

### Source identity for local checks

The worker invoked the extracted Lean binary at `/workspace/scratch/17c4b3643eda/toolchain/lean-4.35.0-linux/bin/lean`. Its `LEAN_PATH` listed the shared Lake `build/lib/lean` and the package `.lake/build/lib/lean` directories, read-only. The following results distinguish the original import probe, the reduced declaration inventory, and the fiber implementation.

| Input (Git blob) | Invocation and result |
|---|---|
| Initial broad probe `77d804dbc978bee4a1eefdd7e31ed0a46ec4bd44` | `lean --stdin`, exit 1. First missing object was `Mathlib.Analysis.InnerProductSpace.SingularValues`. |
| Fourteen Mathlib checks `6a6b67fcb3ae5998af5a0ce64ef3955612c984b3` | `lean --stdin`, exit 0. This byte stream matches the reduced file except for the terminal newline. |
| Reduced probe file `0609f7640b9ae3c3f5f68325ab1e90210f26ec87` | `lean -j 1 CriticalEmbedding/Stress/Phase1/DeclarationsProbe.lean`, timed out after 45 seconds on this invocation. |
| First fiber source at process launch `571b782d173be2faa11b0a60731a4f81a22cade1` | `lean CriticalEmbedding/Stress/Phase1/FiberInterface.lean`, explicitly interrupted under shared-host contention, exit 130 with empty compiler output. |
| Fiber candidate with the three local axiom queries `3d5f18f043b17903762e10abdd2882c350bb062c` | Serialized file check under Lean 4.35.0, `lean -j 1`, exit 0. The three local propositions `restrictedRow_apply`, `compression_apply`, and `mem_signedKernel_iff` each report `propext`, `Classical.choice`, `Quot.sound`. [Fiber receipt](Verification/FiberInterface.json) |
| Serialized reduced probe `0609f7640b9ae3c3f5f68325ab1e90210f26ec87` | `lean -j 1 CriticalEmbedding/Stress/Phase1/DeclarationsProbe.lean`, exit 0. All 14 checks returned their types. [Probe receipt](Verification/DeclarationsProbe.json) |

For S02–S04 the checked source search yielded no directly applicable declarations for deletion by countably many lower-dimensional smooth images with an orientation local system, the natural integral homological Thom comparison, the needed relative Hurewicz application, or the family section and smoothing with both strict floors. Each remains an explicit proof obligation. Source searches under the pinned Mathlib and Yang export cover the names and modules checked here and do not imply a global nonexistence result.

## Newly published Foundations candidates

One prepublication synchronization read all files at main
`7c99b985a69323ae05c52f1eee903bcb1fd18e6b`. Its Foundations files are unchanged
from `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`. The independent reviewer also
read the following three blobs directly from that fixed Git commit:
`Phase1/Interfaces.lean` (`521440384e63d2e3a293a0243aa90bd47596174c`),
`Phase1/TensorInterfaces.lean` (`5ec5f4138b381435e822964de9e32b009596fbf7`),
and `Phase1/README.md` (`08286db4381af7d670267521512866adb14d686f`), all under
`CriticalEmbedding/Foundations/`. They remain candidate project interfaces,
subject to coordinator review. No shared interface was imported into Stress.

| Exact declaration in `CriticalEmbedding.Phase1` | Stress adapter and outstanding input |
| --- | --- |
| `stress_kernel_finrank` | Instantiate its source as `GlobalEmbedding.Paper.SymmetricSquare (TangentSpace ... x)` and its map as the actual held map at the mark. Given tangent finrank `n`, named target finrank `q` and surjectivity of this same map, it proves actual kernel finrank `criticalDim n - q`. |
| `dimension_split` | For `2 ≤ n`, its first equality converts that kernel dimension to `2*n - 1` when `q = (n-1)*(n-2)/2`. This does not construct a smooth kernel bundle. |
| `symmetricSquareLinearMap_product`, `symmetric_contraction_natural` | Identify symmetric products and covariant contraction after the actual contravariant symmetric-square transport. These supply fiberwise transition identities for squared covectors, with no chosen global frame. |
| `second_countable_source` | Supplies second countability from compactness and a finite-dimensional Euclidean manifold model; the incidence and projective/torus chart spaces still need their own constructions. |
| `empty_witness` | Gives the same smooth zero map and exact metric equality on an empty source for each supplied metric. No nonemptiness assumption should enter Stress selection statements. |

`IsSmoothSymmetricTensor` in the tensor file describes a **covariant** Hom-bundle
field. It is not a substitute for the contravariant symmetric-square tangent
bundle, its smooth transitions, a bundle metric, or the smooth kernel and
orthogonal projection of the actual held map. Likewise `stress_kernel_finrank`
does not apply directly to the compression `C : W → E`, whose source is the
held kernel; use ordinary rank-nullity there. These candidates were read and
reviewed here, not independently rebuilt by this window. Their producer's
`BuildReceipt.md` and logs state the available compile evidence. The Stress
build receipts certify only the explicit scopes recorded in Verification.
