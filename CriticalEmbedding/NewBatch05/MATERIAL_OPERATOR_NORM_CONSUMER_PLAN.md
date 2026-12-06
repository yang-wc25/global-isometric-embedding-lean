# The operator norm of a parameterized material Hom map in two prescribed metrics

This is the first proposed independent consumer for the twelfth reader scope. The proposed public name is `CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_opNorm_of_prescribed_metrics`. Its one producer dependency is UT35. This document supplies the complete candidate statement before registration. No consumer source, compilation or axiom result is part of this plan.

## Complete candidate header

The input `hL` is elaborated using the original material Hom topology. The two metric choices in the conclusion explicitly determine the operator norm used to read its unchanged fiber component.

```lean
import CriticalEmbedding.NewBatch05.OperatorNormContinuity

noncomputable section

open Bundle

namespace CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm

theorem continuous_material_opNorm_of_prescribed_metrics
    {Y M F G : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V E : M → Type*}
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]
    (gV : ContinuousRiemannianMetric F V) (gE : ContinuousRiemannianMetric G E)
    (b : Y → M) (L : (y : Y) → V (b y) →L[ℝ] E (b y))
    (hL : Continuous (fun y => TotalSpace.mk' (F →L[ℝ] G)
      (E := fun x => V x →L[ℝ] E x) (b y) (L y))) :
    letI : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
    letI : ∀ x, NormedAddCommGroup (V x) := fun x =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := V) x
    letI : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
      Bundle.instInnerProductSpaceReal (E := V) x
    letI : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
    letI : ∀ x, NormedAddCommGroup (E x) := fun x =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := E) x
    letI : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
      Bundle.instInnerProductSpaceReal (E := E) x
    Continuous (fun y => ‖L y‖)

end CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm
```

## Typeclass and topology audit

- The independent structures `gV` and `gE` are indexed by the same material point. Their `inner` fields are the physical bilinear forms under which vectors have norms `Real.sqrt (gV.inner x v v)` and `Real.sqrt (gE.inner x u u)`. The final norm is the induced operator norm for this pair. For instance the identity on a real line has norm (5/2) if the source and target bilinear forms are (4uv) and (25uv).
- Each material family comes with its original fiber topology, addition and real module. The official norm constructor uses `IsTopologicalAddGroup` and `ContinuousConstSMul` on each fiber. Only the target needs the stronger, jointly continuous scalar multiplication to state `hL` in the original Hom bundle. Mathlib supplies its constant-scalar consequence by `ContinuousSMul.continuousConstSMul`. The source can retain constant-scalar continuity alone. Reading a continuous metric's defining bilinear section uses the fixed real scalar target and the dual fibers already provided by Mathlib. [Pinned Riemannian construction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L350-L360) · [Hom total-space assumptions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Hom.lean#L167-L212) · [Scalar multiplication instance](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/MulAction.lean#L92)
- `toNormedAddCommGroupOfTopology` uses the given fiber topology and `ofCoreOfTopology` uses the original module. The associated inner products reduce to those exact `inner` fields. Consequently the old operator `L y` and its total-space map have the same types after the two metric structures are installed. Both original total-space topologies and their vector-bundle atlases stay in scope throughout the proof. The proof models `F,G` supply charts only. [Pinned norm and inner-product constructors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L424-L459) · [Existing two-metric handoff](PrescribedMetricFloor.lean#L57)
- The parameter `Y` is an arbitrary topological space. The single hypothesis `hL` already gives continuity of the base component `b` by projection. There is no separate continuity premise for `b`, norm on each old material fiber, smoothness, compactness, dimension, completeness or nonemptiness assumption. An empty parameter space, an empty material base admitting such a parameter map, and zero fibers are covered.

## Proof dependency and boundary

1. Introduce the six displayed local instances with exactly those definitions. Use the two witnesses `⟨⟨gV.inner, gV.continuous, fun _ _ _ => rfl⟩⟩` and `⟨⟨gE.inner, gE.continuous, fun _ _ _ => rfl⟩⟩` to install `IsContinuousRiemannianBundle F V` and `IsContinuousRiemannianBundle G E`. These witnesses are derived from the supplied metrics. The existing independent-metric proof uses the same constructors.
2. Apply `(continuous_hom_bundle_opNorm (B := M) (F := F) (G := G) (V := V) (E := E)).comp hL`. On the actual parameter map the fiber projection of `TotalSpace.mk'` reduces to `L y`. The resulting scalar is the norm displayed in the header. No norm-continuity proof in coordinates is repeated. [UT35](OperatorNormContinuity.lean#L39)
3. A separate proposed second consumer can supply `hL` from actual pullback-Hom smoothness. For the two-mark error, it must show that both samples live over the same material point, lift them to a single pullback of the material Hom bundle, subtract in that bundle, and read the same difference back on the material base. The first consumer can then read both the full operator and its difference in one prescribed metric pair. For the paper those metrics are fixed at the material point. An angle-dependent query metric in the more general ninth reader requires a crossed reading. Construction of an actual reference epimorphism, uniform constants, and an angular modulus remain separate obligations. [Two-endpoint atlas plan](PULLBACK_HOM_ATLAS_PLAN.md) · [Crossed query-metric reading](PHYSICAL_OPERATOR_NORM_REUSE.md)
