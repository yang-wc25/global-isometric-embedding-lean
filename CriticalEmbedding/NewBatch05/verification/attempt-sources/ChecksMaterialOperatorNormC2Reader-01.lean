import CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm

noncomputable section

open Bundle

namespace CriticalEmbedding.NewBatch05.MaterialNormImport

example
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
    Continuous (fun y => ‖L y‖) :=
  CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_opNorm_of_prescribed_metrics gV gE b L hL

open Manifold
open scoped ContDiff Topology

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

example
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
    Continuous c ∧ Continuous e ∧ ∀ (k : K) (θ : Θ), e (k, (θ, θ)) = 0 :=
  CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_marked_opNorm_and_difference b A hA gV gE

end Marked

#print axioms CriticalEmbedding.NewBatch05.continuous_hom_bundle_opNorm
#print axioms CriticalEmbedding.NewBatch05.contMDiff_pullback_bundleHom_iff_material_lift
#print axioms CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_opNorm_of_prescribed_metrics
#print axioms CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_marked_opNorm_and_difference

end CriticalEmbedding.NewBatch05.MaterialNormImport
