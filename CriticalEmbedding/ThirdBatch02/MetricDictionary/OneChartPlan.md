# C02 — single-chart physical primitive squares

Proposed declaration `CriticalEmbedding.ThirdBatch02.exists_primitive_squares_on_chart`. The sole header in `OneChartDeclaration.txt` is 1,378 UTF-8 bytes including its last newline, SHA256 `0783bbdb925f2e708e51b9682e1c2bcddda8f25f9d6ec561f3da078f284c910d`. Proposed proof and anonymous consumer paths are `CriticalEmbedding/ThirdBatch02/MetricDictionary/OneChart.lean` and `OneChartChecks.lean`. The proposal has no proof or native result.

For TeX 249–255, fix one physical chart, an independently given metric, a signed physical mask of compact support and constants `0 < lo ≤ hi`. Select finitely many globally smooth compactly supported physical phases before the tensor. For each eligible smooth symmetric tensor, return globally smooth compactly supported physical amplitudes, an exact identity on both actual tangent slots at every point, and the per-slot square bound consumed by the primitive correction of TeX 271–275. Only the mask support carries Loewner hypotheses. The theorem covers an empty mask, zero-dimensional tangent spaces and compact or noncompact Hausdorff sources, including disconnected and nonorientable manifolds.

## Types at the caller

`Reference.Draft.Metric n M` abbreviates `ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)`. Both `g.inner x` and `T x` are continuous bilinear forms on the physical tangent space. `Phase1.CovariantTwoTensorField n M` is the dependent family of these continuous bilinear forms. `Phase1.IsSmoothSymmetricTensor T` supplies `((T x).toLinearMap₁₂).IsSymm` and smoothness of the original total-space section. The scalars `lo * g.inner x v v` and `hi * g.inner x v v` are evaluated on that same tangent vector. No choice of tangent norm is needed to read the header. Under H1's local Riemannian bundle instance from g, the derivative bound gives the corresponding g-unit principal price.

## Dependency graph

1. **Physical mask to model mask.** Put `Q = e '' tsupport χ` and `η = e.target.indicator (χ ∘ e.symm)`. Compactness of Q follows from continuity of e on its source. B09 `chartSourceIndicator_support_and_germs` with `e.symm` places `tsupport η` in the closed Q. On e.target the actual inverse chart gives the smooth germ, and off Q there is a zero germ. Assemble these germs with `contDiff_iff_contDiffAt`. This step depends only on the given mask.
2. **Fixed positive model class.** On Q, `Installation.exists_native_metric_bounds` gives `a₀,B>0` with `a₀²‖v‖² ≤ g(inner on Dv,Dv) ≤ B²‖v‖²` for the actual inverse-chart differential D. Set `K = GlobalEmbedding.Offline.boundedPositiveTensorSet (E n) (lo*a₀²) (hi*B²)`. Its three defining predicates are symmetry, the lower quadratic estimate, and the upper bound for the curried operator norm `‖A‖ ≤ hi*B²`. The fixed dependency proves compactness and positive definiteness here.
3. **Freeze phases.** Apply BD `ThirdBatch02.exists_buffered_primitive_dictionary` with U=e.target, the model mask η, and K. Fix N and the model phases before quantifying T. For each returned model phase f take the literal physical scalar `e.source.indicator (f ∘ e)`; use B09 `chartSourceBuffer_of_compact` and `chartSourceIndicator_contMDiff_of_support_buffer` with its actual compact support. This gives smooth phases, compact support within e.source and their coordinate germs.
4. **The selected tensor belongs to the fixed class.** Put `A = Convergence.Smoothing.maximalTensorCoordinates e T`. Its smoothness on e.target follows from `maximalTensorCoordinates_contDiffOn he hT.2`. For z in tsupport η, e.symm z belongs to tsupport χ, so both inequalities in the header apply on Dv. They give `lo*a₀²‖v‖² ≤ A z v v ≤ hi*B²‖v‖²` and A is symmetric. Bilinear Cauchy–Schwarz on `(A z).toLinearMap₁₂` gives `|A z v w| ≤ hi*B²‖v‖‖w‖`, hence `ContinuousLinearMap.opNorm_le_bound₂` gives precisely the missing third membership predicate.
5. **Physical amplitudes.** Use the frozen BD witness for A and extend the returned amplitudes using the same B09 operations as in step 3. Their model supports lie within tsupport η, so on the physical side their supports lie within tsupport χ. On e.source the pointwise estimate reads `|a_j(x)| ≤ 2|χ(x)|`. Elsewhere both terms vanish.
6. **Exact physical bilinear identity.** On e.source identify the physical derivative of each phase with the composition of the actual model Fréchet derivative and `forwardChartFrame e x`. Use the local indicator germ, `mvfderiv_comp` and `mvfderiv_eq_fderiv`; the latter contains `NormedSpace.fromTangentSpace`, already included in the forward frame. Evaluate the BD equality on those two forward tangent vectors and use `maximalTensorReconstruct_coordinates_self`. Off the chart source the supported amplitudes and χ vanish, regardless of T.
7. **Actual H1 price.** Set the two tangent arguments equal. Each summand is `(a_j(x) Dφ_j(x)v)²`, so a single summand is bounded by their sum. Multiply the mask-support upper bound by the nonnegative χ²; off the mask the amplitude vanishes. No derivatives of T or division by a vector norm enter. The proposed anonymous consumer should specialize a tensor and apply the result at an arbitrary point and pair of tangent vectors; at a point off tsupport χ it should also read the vanishing principal price.

Edges are 1→2, (1,2)→3, (1,2)→4, (3,4)→5, (3,4,5)→6, (5,6)→7. Original Reference retains L43–44 finite-cover normalization and aggregation, Installation retains microsteps, and B09 retains the general zero-extension operation.

## Fixed sources and scope check

Project main `0ec1ecefd7404807b7746274ea07069ba04f5315`, tree `3299548d24582ca8b1c1acc024cde78d54507a86`. All eight project source files in `OneChartSources.json` are byte-equal to the coordinator's fixed-ref reads. Full source copies, repository-relative names, Git blobs and SHA256 values for these files and the dependency sources are in that manifest. The pinned dependency revisions are Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The local BD input `7739b5922dc89c4b092d263433f59bf37a9800e3` is the frozen attempt02 source, SHA256 `600dce8fad5af252102a716b2e61491650277172f46504ae8878b9e3c8ebfeb5`. This proposal's dependency on native acceptance of BD is explicit.

B09 registration 7446886625 covers chart indicators, compact buffers and placement. The update window in `c02_latest_issue_page9_for_chart.json` contains 42 full comments from 7463666936 through 7464608091. It includes the I2 chart transfer for an immersion normal form, unrelated to the masked tensor identity. No comment in that window registers this one-mask physical dictionary. The earlier L43–44 contract remains with its original owner. The root coordinator makes the final current-head and claim check before any registration.

## Frozen source context and validation

Claim: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464682843. This is C02-PD. The existing root DAG is extended by this leaf; the full L44 endpoint is retained by its original owner. The following source context resolves the sole declaration header without introducing another tensor type:

```lean
import CriticalEmbedding.ThirdBatch02.MetricDictionary.Buffered
import CriticalEmbedding.NewBatch09.Normal.CompactChartBuffer
import CriticalEmbedding.NewBatch09.Normal.PhysicalChartExtension
import CriticalEmbedding.Installation.NativeMetricBounds
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSmoothing
import GlobalEmbedding.Offline.CompactPositiveTensors

noncomputable section
open Set Filter Manifold IsManifold
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.ThirdBatch02
```

After this plan and its declaration have been published and read back in full, write the producer and an independent consumer in the two designated paths. Keep them in intake while the existing native batch has frozen its inputs. Acceptance requires the actual producer and consumer to compile, an exact full-signature consumer, actual `#print axioms` containing only the standard Lean axioms, and the designated combined Lake build. A source proposal or a successful imported ancestor is not acceptance of this leaf.
