# Two marked operators measured in the same material fiber

This phase-one plan proposes the second consumer in `CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm`. Its sole new declaration would be `continuous_material_marked_opNorm_and_difference`. The first consumer is specified in `MATERIAL_OPERATOR_NORM_CONSUMER_PLAN.md`. Both would live in the same independent reader. The input here is the given full operator `A` in the actual Hom bundle of the two pulled bundles. This plan has no registration, Lean source, compiler run or axiom evidence for the consumer.

## Complete proposed consumer context and public header

The sector `K` of slow variables can be `M × I`; `Θ` can be the physical angular torus. The models below permit corners. There is no assumption on the dimension or compactness of these parameter spaces. The direct imports for the combined reader would be UT35, UT36, UT11 and the pinned smooth section arithmetic. The first two imports in this block identify the proposed native producer interfaces. At this planning checkpoint UT36 has a reviewed contract.

```lean
import CriticalEmbedding.NewBatch05.OperatorNormContinuity
import CriticalEmbedding.NewBatch05.PullbackHomAtlas
import CriticalEmbedding.NewBatch05.PullbackKernelAtlas
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open Bundle Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm

section Marked

variable {M K Θ EM HM EK HK ET HT : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  [TopologicalSpace K] [ChartedSpace HK K] {IK : ModelWithCorners ℝ EK HK}
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  [TopologicalSpace Θ] [ChartedSpace HT Θ] {IT : ModelWithCorners ℝ ET HT}
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V E : M → Type*}
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]

private abbrev markedMaterialProjection (b : ContMDiffMap IK IM K M ∞) :
    ContMDiffMap (IK.prod IT) IM (K × Θ) M ∞ :=
  ⟨fun z => b z.1, b.contMDiff.comp contMDiff_fst⟩

private local instance markedPullGroup {X : Type*} {D : M → Type*}
    [∀ x, AddCommGroup (D x)] (u : X → M) (s : X) : AddCommGroup ((u *ᵖ D) s) :=
  inferInstanceAs (AddCommGroup (D (u s)))

private local instance markedPullTargetAdd {X : Type*} (u : X → M) (s : X) :
    IsTopologicalAddGroup ((u *ᵖ E) s) :=
  inferInstanceAs (IsTopologicalAddGroup (E (u s)))

private local instance markedPullTargetSMul {X : Type*} (u : X → M) (s : X) :
    ContinuousSMul ℝ ((u *ᵖ E) s) :=
  inferInstanceAs (ContinuousSMul ℝ (E (u s)))

variable (b : ContMDiffMap IK IM K M ∞)

local notation "πM" => markedMaterialProjection (IT := IT) (Θ := Θ) b
local notation "VZ" => (πM : K × Θ → M) *ᵖ V
local notation "EZ" => (πM : K × Θ → M) *ᵖ E
local notation "FG" => F →L[ℝ] G

private local instance markedSrcFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := K × Θ) (F := F) (E := V) πM
private local instance markedSrcVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := K × Θ) (𝕜 := ℝ) (F := F) (E := V) πM
private local instance markedTgtFiber : FiberBundle G EZ :=
  FiberBundle.pullback (B' := K × Θ) (F := G) (E := E) πM
private local instance markedTgtVector : VectorBundle ℝ G EZ :=
  VectorBundle.pullback (B' := K × Θ) (𝕜 := ℝ) (F := G) (E := E) πM

theorem continuous_material_marked_opNorm_and_difference
    (A : (z : K × Θ) → V (b z.1) →L[ℝ] E (b z.1))
    (hA : ContMDiff (IK.prod IT) ((IK.prod IT).prod 𝓘(ℝ, FG)) ∞
      (fun z => TotalSpace.mk' FG (E := fun s => VZ s →L[ℝ] EZ s) z (A z)))
    (gV : ContinuousRiemannianMetric F V) (gE : ContinuousRiemannianMetric G E) :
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
    let c : K × Θ → ℝ := fun z => ‖A z‖
    let e : K × (Θ × Θ) → ℝ := fun t =>
      ‖A (t.1, t.2.2) - A (t.1, t.2.1)‖
    Continuous c ∧ Continuous e ∧ ∀ (k : K) (θ : Θ), e (k, (θ, θ)) = 0

end Marked

end CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm
```

## Proof dependencies and actual bundle maps

1. Set `Z := K × Θ` and use the native smooth projection `πM z = b z.1`. Take `k = id` in `contMDiff_pullback_bundleHom_iff_material_lift` and apply its forward implication to exactly `hA`. The material conjunct gives smoothness of `z ↦ TotalSpace.mk' FG (E := fun x => V x →L[ℝ] E x) (b z.1) (A z)`. The statement assumes neither this material map’s continuity nor the existence of a factorization of `A` through `b`. [Two-endpoint chart contract](PULLBACK_HOM_ATLAS_PLAN.md)
2. Set `D := K × (Θ × Θ)` and use the displayed model `ID := IK.prod (IT.prod IT)`. For `t = (k,(θ,τ))` take `iτ t = (k,τ)` and `iθ t = (k,θ)`. The two maps are smooth using products of the smooth coordinate projections. Their composites with `πM` both reduce to `β t = b t.1`. Make `β` a single bundled smooth map from `D` to `M`. Apply the smooth material map of step 1 to the two projections by composition. Both resulting maps land in the same original material Hom total space over `β`.
3. Write `H x := V x →L[ℝ] E x`. The sections `t ↦ ⟨t, A (iτ t)⟩` and `t ↦ ⟨t, A (iθ t)⟩` live in **one** bundle `(β : D → M) *ᵖ H` modeled on `FG`. For each apply `(contMDiff_into_pullback_iff (F := FG) (E := H) ID β _).mpr` to the identity on `D` and the corresponding smooth material map from step 2. Use the canonical pullback fiber and vector bundles with their fiber addition inherited from `H (β t)`. The requisite `Nonempty` instance for UT11 comes from the zero continuous linear map. No basis or isometry between different material points is chosen. [UT11](PullbackKernelAtlas.lean#L36)
4. Apply `ContMDiff.sub_section` with the fully specified pulled family and model, taking the sample at `τ` minus the query at `θ`. Apply the forward direction of the same UT11 criterion to this difference, and select its second conjunct. The result is a smooth map to the original Hom total space with fiber component `A (k,τ) - A (k,θ)`. Specifying the full family to `sub_section` prevents inference from replacing the canonical pullback topology by an unspecified product family. [Section subtraction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L95-L112)
5. Obtain `Continuous c` by C1 at `πM,A` and the continuous material map from step 1. Obtain `Continuous e` by C1 at `β`, the literal difference, and step 4’s continuous material map. Both calls receive precisely the displayed `gV,gE`; their resulting local norm definitions agree with those in this header by reduction. On the diagonal, simplify `sub_self` and `norm_zero` in that same Hom fiber. The signed difference is frozen before taking its norm. [Prescribed metric consumer contract](MATERIAL_OPERATOR_NORM_CONSUMER_PLAN.md)

The same operator `A` supplies the individual readings, both marked readings, and the diagonal identity. The equation makes sense globally without a trivialization of the reference normal bundle. The input also permits an empty parameter or angular space, a singleton angular space, zero-dimensional models and zero fibers. In the actual paper the fixed material metric at `b k` is used for both marks. An independent angle-dependent target metric on the marked base has different crossed readings. The theorem covers full operators on `V (b k)`, independently of how a physical operator arose from a moving kernel. Physical epimorphism election, a bound uniform on a compact set and a positive angular radius remain separate obligations. This proposal has no Lean or axiom verification at this checkpoint. [Physical metric distinction](PHYSICAL_OPERATOR_NORM_REUSE.md)
