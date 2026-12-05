# Extending the material kernel map at the actual angle

This source review covers lines 1546–1548 of `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`. The paper first elects a smooth epimorphism from the fixed material kernel to the rank-`n − 1` Euclidean bundle on `M`. The previously assigned S04a `ReferenceEpi` node owns that election. The declarations below can consume its eventual output. This review records the remaining interfaces and makes no implementation or verification claim for their composite.

## The map on the original marked base

Write `Y = M × I`, `Z = Y × Θ` and `p ((m,d),θ) = m`. The two fixed marks give `K m = ker H ((m,d₀),θ₀)`. The actual moving space is `U z = ker H z`. For a material epimorphism `R m : K m →L[ℝ] E m`, the intended maps are

$$
T_z(v)=R_{p(z)}(S_z v),\qquad A_z(w)=T_z(P_z w).
$$

Here `S z` is the forward equivalence chosen once by UT26 and `P z` takes values in the actual kernel at `z`. Thus both sides of `A z v = R (p z) (S z v)` for `v : U z` take values in the same physical fiber `E (p z)`. The angle and pulse in `P z` are the current ones. UT26 uses the two fixed marks only to define the material target `K`.

| Operation | Existing declaration and hypotheses |
|---|---|
| Read `S` and its inverse in the true Hom bundles | `NewBatch05.exists_original_material_kernel_hom_comparison` returns both Hom sections smooth in the existing Euclidean kernel atlases, together with the total-space diffeomorphism and its two fiber-action formulas. [UT26](OriginalMaterialKernelHom.lean#L96) |
| Pull the elected `R` along `p` | `Phase1.contMDiff_pullback_bundle_row` admits nontrivial source and target bundles. Its compiled statement includes finite dimension of **both** model fibers and smoothness of the source vector bundle. These conditions hold for the manuscript's finite-rank bundles once the material kernel atlas is installed. For an arbitrary target model, `NewBatch05.contMDiff_bundleHom_iff_totalSpace` and `contMDiff_into_pullback_iff` instead pass through the actual smooth material lift, with finite dimension only of the source. [Pullback Hom](../Foundations/Phase1/BundleMetricProjection.lean#L294), [included parameters](verification/pullback-kernel-dep-CriticalEmbedding.Foundations.Phase1.BundleMetricProjection.log#L70), [Hom evaluation](HomEvaluation.lean#L33), [pullback criterion](PullbackKernelAtlas.lean#L36) |
| Compose the physical rows | `Phase1.contMDiff_bundle_comp A C hA hC` gives the Hom section `x ↦ (C x).comp (A x)`. It accepts nontrivial bundles, a finite source model and a smooth source atlas. Onto on `U z` follows from `(hRonto (p z)).comp (S z).surjective`. [Composition](../Foundations/Phase1/BundleHomOperations.lean#L50) |

## The prescribed projection

`Phase1.materialKernelRetraction g p W H honto z` is the prescribed material metric projection with codomain restricted to `U z`. Its construction uses `materialStressMetric g p` on the actual pulled stress bundle. The source can be any marked base with a smooth material map `p`. Its smoothness first lands in the original `KernelAtlasModel` for the same kernel subtype. Applying `recoord_hom_target_contMDiff` with `kernelModelEuclidean _` reads precisely this Hom section in UT26's Euclidean target atlas. The identity `materialKernelRetraction_comp_subtype` gives `P z v = v` on `U z`. Hence the ambient extension restricts to the previously transported `T z`. The ambient residual `w − P z w` is orthogonal to `U z` in the prescribed metric by `bundleMetricProjection_orthogonal`. [Material metric](../Foundations/Phase1/MarkedStress.lean#L65), [actual projection, restriction and smoothness](../Foundations/Phase1/MarkedKernel.lean#L109), [orthogonality](../Foundations/Phase1/BundleMetricProjection.lean#L51), [change of target model](../Foundations/Phase1/ModelTransport.lean#L237)

There is also an existing route for an arbitrary prescribed smooth ambient bundle metric. Take `bundleMetricProjection g W H`, use `bundleMetricProjection_mem` and `contMDiff_bundleMetricProjection`, then apply `bundleKernelCodRestrict_contMDiff` and the same change of target model. Both constructions keep the underlying vector and kernel fixed. [Metric kernel projection](../Foundations/Phase1/BundleMetricProjection.lean#L40), [smoothness](../Foundations/Phase1/BundleMetricProjection.lean#L206), [codomain restriction](../Foundations/Phase1/KernelLift.lean#L77)

## The uniform floor and the metric used to measure it

`Stress.exists_uniform_bundle_kernel_adjoint_floor` takes two continuous Hom families `H` and `A` over `P × K` with compact `K`. At a center `p₀` it asks for surjectivity of `H` and of `A` restricted to `ker H` at every mark. Applying it with `P = Y` and `K = Θ` uses the original parameter order. At each `y₀` its positive constant works on a neighborhood of `y₀` for all angles. Compactness of `Y` gives a finite subcover. Taking the minimum of `1` and the finitely many positive constants gives one bound on `Z`, also when `Y` is empty. The resulting inequality is

$$
\kappa\,\|e\|_{E_{p(z)}}\;\leq\;\|(A_z\vert_{U_z})^*e\|_{U_z}
\quad(z\in Z,\ e\in E_{p(z)}).
$$

The operator in the published result is exactly `((A z).comp (H z).ker.subtypeL).adjoint`. Its pointwise input for `A` follows from the displayed kernel restriction and the surjectivity of `T z`. The estimate is obtained for this operator after transport. UT26 allows a general continuous linear equivalence and supplies no isometry or equality of singular values. `Stress.Phase1.compactPositiveFloor` separately accepts an already continuous real-valued function on a compact space. Using that lemma on a least singular value would require its continuity in the actual charts. [Bundle adjoint floor](../Stress/BundleKernelConorm.lean#L31), [bounded preimages](../Stress/BundleKernelEstimates.lean#L32), [scalar positivity](../Stress/Phase1/TopologyChecks.lean#L54), [pinned Mathlib finite subcover](../../.lake/packages/mathlib/Mathlib/Topology/Compactness/Compact.lean#L236)

The bundle adjoint theorem takes actual source and target `InnerProductSpace` instances and `IsContinuousRiemannianBundle` on both. It measures the kernel in the norm inherited from its ambient fiber. The original stress chart construction uses the symmetric-square quotient norm. Independently, `materialStressMetric` evaluates the bilinear form prescribed by `g`. Identifying these norms by definitional equality would discard a genuine hypothesis of the estimate. [Original stress norm](../Foundations/Phase1/StressMetric.lean#L30), [material metric evaluation](../Foundations/Phase1/MarkedStress.lean#L69), [adjoint theorem hypotheses](../Stress/BundleKernelConorm.lean#L14)

For application with the manuscript metric, the outstanding adapter must specify the norm and inner product induced by each of the two physical metrics and read the same `H` and `A` as continuous linear maps for those structures. Mathlib's `RiemannianBundle` construction supplies induced norm and inner-product structures with the original topology. When an older norm is already present, Mathlib explicitly documents that the induced norm may be a second, non-definitionally-equal instance. Explicit instances or a separate type carrying the physical norm can keep the two interpretations distinct. The earlier `euclideanKernel_inheritedRiemannian` can propagate compatibility already established for the ambient norm. A comparison route using `compactRiemannianMetric_comparison` requires two actual continuous metrics on the same bundle. [Mathlib construction](../../.lake/packages/mathlib/Mathlib/Topology/VectorBundle/Riemannian.lean#L383), [smooth metric instance](../../.lake/packages/mathlib/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L255), [kernel compatibility](KernelRiemannianStructure.lean#L86), [compact metric comparison](../Foundations/Phase1/MetricBounds.lean#L163)

The remaining manuscript-specific work is to connect the elected `R` to this same ambient extension and to verify the floor with the stated physical norms. The projection, Hom composition and compact-cover arguments already have upstream interfaces. The subsequent angular polynomial approximation is a separate step.
