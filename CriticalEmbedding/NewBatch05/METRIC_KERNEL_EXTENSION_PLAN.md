# Extend the actual kernel map by the prescribed metric projection

This is a pre-claim plan for one complementary adapter. No candidate Lean
source, compiled declaration or new coordination claim is asserted by this
document. The proposed source is `MetricKernelExtension.lean`, with the
single public declaration `smooth_metric_kernel_extension` in
`CriticalEmbedding.NewBatch05`.

## Mathematical position

The material Hom consumer of UT25--27 transports a given reference
epimorphism to the moving kernel. The next operation in TeX 1546--1548 is
to extend that same kernel map to the ambient stress fiber using the
independently prescribed metric. The original Foundations projection,
codomain-restriction smoothness theorem and model change already supply
the construction. This adapter would compose those existing results in
the same Euclidean kernel atlas used by UT26. It does not select a
reference epimorphism or reproduce the projection construction.

The proposed statement is independent of compactness, pulse parameters,
angle coordinates, stable cancellation and a global frame. Its target
bundle may be nontrivial. Its target model need not be finite dimensional.
For the manuscript, specialize the base to the original parameter order,
the ambient bundle to the actual material pullback, the metric to
`materialStressMetric`, and the kernel map to the previously transported
map. No projection or smoothness of the eventual ambient extension is
supplied as a hypothesis.

## Complete proposed interface

The type below uses the original real normed structures on the ambient
and held-output fibers. The supplied metric is an independent smooth
positive bilinear form. No equality between its norm and the original
ambient norm is assumed. The target fibers have only their given
topological real-module structures.

```lean
open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch05

open Phase1

variable {EB HB B F W G : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V D E : B → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, NormedSpace ℝ (V z)]
  [∀ z, NormedAddCommGroup (D z)] [∀ z, NormedSpace ℝ (D z)]
  [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
  [∀ z, Module ℝ (E z)] [∀ z, IsTopologicalAddGroup (E z)]
  [∀ z, ContinuousSMul ℝ (E z)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [TopologicalSpace (TotalSpace W D)] [FiberBundle W D] [VectorBundle ℝ W D]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ W D I]

local notation "Q" => EuclideanSpace ℝ
  (Fin (Module.finrank ℝ F - Module.finrank ℝ W))

theorem smooth_metric_kernel_extension
    (g : ContMDiffRiemannianMetric I ∞ F V)
    (H : (z : B) → V z →L[ℝ] D z)
    (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] W)) ∞
      (fun z => TotalSpace.mk' (F →L[ℝ] W) z (H z)))
    (ho : ∀ z, Function.Surjective (H z)) :
    let a := euclideanModelPrebundle
      (bundleKernelPrebundle F W I V D H hH ho)
    letI : TopologicalSpace (TotalSpace Q (fun z => (H z).ker)) := a.totalSpaceTopology
    letI : FiberBundle Q (fun z => (H z).ker) := a.toFiberBundle
    letI : VectorBundle ℝ Q (fun z => (H z).ker) := a.toVectorBundle
    let P (z : B) : V z →L[ℝ] (H z).ker :=
      (bundleMetricProjection g W H z).codRestrict (H z).ker
        (bundleMetricProjection_mem g W H z (ho z))
    ∀ T : (z : B) → (H z).ker →L[ℝ] E z,
      ContMDiff I (I.prod 𝓘(ℝ, Q →L[ℝ] G)) ∞
        (fun z => TotalSpace.mk' (Q →L[ℝ] G) z (T z)) →
      let A (z : B) : V z →L[ℝ] E z := (T z).comp (P z)
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
        (fun z => TotalSpace.mk' (F →L[ℝ] G) z (A z)) ∧
      (∀ z, (A z).comp (H z).ker.subtypeL = T z) ∧
      (∀ (z : B) (v : V z) (w : (H z).ker),
        g.inner z (v - (P z v : V z)) (w : V z) = 0) ∧
      ((∀ z, Function.Surjective (T z)) →
        ∀ z, Function.Surjective ((A z).toLinearMap.domRestrict (H z).ker))

end CriticalEmbedding.NewBatch05
```

The quantifier over `T` comes after the actual native kernel atlas and
the particular projection are fixed. The displayed definition of `A`
fixes its value on every ambient vector. The restriction equation is an
equality of continuous linear maps, so it identifies the full operator
on the actual kernel. The last conjunct passes precisely this operator
to the original Stress floor interface. The orthogonality equation
refers to the same `P` and the same independently given `g`.

## Exact dependency edges and intended proof

1. Let `a₀ := bundleKernelPrebundle F W I V D H hH ho`. Use the already
   existing `bundleMetricProjection g W H` with its `mem` theorem to
   define the literal codomain restriction `P`. Neither this projection
   nor any of its existing algebraic or smoothness properties is proved
   again. [Projection](../Foundations/Phase1/BundleMetricProjection.lean#L40)

2. Apply `contMDiff_bundleMetricProjection g W H hH ho`, then
   `bundleKernelCodRestrict_contMDiff I F W V D H hH ho F V` to obtain the
   smooth Hom section of this same `P` in the original `KernelAtlasModel`.
   [Projection regularity](../Foundations/Phase1/BundleMetricProjection.lean#L206),
   [actual codomain restriction](../Foundations/Phase1/KernelLift.lean#L77)

3. Apply `recoord_hom_target_contMDiff I a₀ (kernelModelEuclidean _) P`
   to that regularity statement. The conclusion uses the exact
   `euclideanModelPrebundle a₀` appearing in the contract. Source and
   target fiber values are unchanged. The two model topologies are
   installed explicitly while applying the original theorem.
   [Target recoordination](../Foundations/Phase1/ModelTransport.lean#L237),
   [Euclidean model](../Foundations/Phase1/ModelTransport.lean#L359)

4. Use `contMDiff_bundle_comp P T hP hT`. Its source model is `F`, its
   intermediate model is `Q`, and its target model is `G`. The given
   source smooth vector-bundle instance and finite dimension of `F`
   discharge its actual requirements. No smooth vector-bundle structure
   or finite dimension is requested for `G,E`.
   [Existing Hom composition](../Foundations/Phase1/BundleHomOperations.lean#L50)

5. For `w : (H z).ker`, `bundleMetricProjection_of_mem g W H z w w.property`
   gives `P z w = w` by subtype extensionality. Apply `T z` and continuous
   linear map extensionality for the exact restriction equation. The
   orthogonality conjunct is the original
   `bundleMetricProjection_orthogonal g W H z v w w.property`.
   A witness for surjectivity of `T z` is then a witness for the same
   restricted `A z`, using that operator equation.

The intended project imports are the existing
`Foundations.Phase1.BundleMetricProjection`, `KernelLift`, `ModelTransport`
and `BundleHomOperations`. Before implementation, inspect their actual
transitive imports and omit redundant direct imports when one supplies
the others. No dependency on a verification/Checks module is introduced.

## Edge cases, review and ownership checks still required

An empty base is allowed. The held target may have dimension zero, and
the actual kernel may have dimension zero. Positivity and surjectivity
are precisely the hypotheses already used by the original projection
and kernel atlas. A zero residual target is allowed. No orientation,
connectedness, triviality, additional chosen base point or positive-rank
assumption appears.

A useful independent consumer should supply a non-Euclidean positive
metric and a kernel map whose values on the prescribed metric-orthogonal
complement distinguish this extension from the Euclidean projection.
For example, in `ℝ²` with held row `H(x,y)=y` and metric matrix
`[[2,1],[1,2]]`, the metric projection is `(x+y/2,0)`. For the kernel
coordinate map, the extension is `A(x,y)=x+y/2`, and the nonzero value at
`(0,1)` detects accidental use of the old norm's orthogonal projection.
This example is a proposed check, not a Lean-verified declaration.

Fresh main and Issue ownership review, independent interface review,
actual dependency identities and a separate coordination registration
must precede source implementation. Existing material retraction,
projection, ReferenceEpi, ambient-row/floor consumers and the final
physical endpoint retain their current ownership. This plan creates no
new claim on them.
