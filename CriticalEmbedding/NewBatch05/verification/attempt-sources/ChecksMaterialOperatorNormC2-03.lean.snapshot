import CriticalEmbedding.NewBatch05.OperatorNormContinuity
import CriticalEmbedding.NewBatch05.PullbackHomAtlas
import CriticalEmbedding.NewBatch05.PullbackKernelAtlas
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open Bundle

namespace CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm

/-- A continuous family of material operators has continuous operator norm
in the prescribed source and target metrics. -/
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
    Continuous (fun y => ‖L y‖) := by
  let : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (V x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := V) x
  let : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := V) x
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (E x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := E) x
  let : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := E) x
  let : IsContinuousRiemannianBundle F V := ⟨⟨gV.inner, gV.continuous, fun _ _ _ => rfl⟩⟩
  let : IsContinuousRiemannianBundle G E := ⟨⟨gE.inner, gE.continuous, fun _ _ _ => rfl⟩⟩
  exact (continuous_hom_bundle_opNorm (B := M) (F := F) (G := G) (V := V) (E := E)).comp hL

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
    Continuous c ∧ Continuous e ∧ ∀ (k : K) (θ : Θ), e (k, (θ, θ)) = 0 := by
  let D := K × (Θ × Θ)
  let ID := IK.prod (IT.prod IT)
  let β : ContMDiffMap ID IM D M ∞ :=
    ⟨fun t => b t.1, b.contMDiff.comp contMDiff_fst⟩
  let H := fun m => V m →L[ℝ] E m
  let PH := (β : D → M) *ᵖ H
  let : FiberBundle FG PH := FiberBundle.pullback (B' := D) (F := FG) (E := H) β
  let : VectorBundle ℝ FG PH :=
    VectorBundle.pullback (B' := D) (𝕜 := ℝ) (F := FG) (E := H) β
  have hMat : ContMDiff (IK.prod IT) (IM.prod 𝓘(ℝ, FG)) ∞
      (fun z => TotalSpace.mk' FG (E := H) (b z.1) (A z)) :=
    ((contMDiff_pullback_bundleHom_iff_material_lift (F := F) (G := G) (V := V) (E := E)
      (IK.prod IT) πM id A).mp hA).2
  let iτ : D → K × Θ := fun t => (t.1, t.2.2)
  let iθ : D → K × Θ := fun t => (t.1, t.2.1)
  have hτ : ContMDiff ID (IK.prod IT) ∞ iτ :=
    contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
  have hθ : ContMDiff ID (IK.prod IT) ∞ iθ :=
    contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
  let sτ : (t : D) → PH t := fun t => A (iτ t)
  let sθ : (t : D) → PH t := fun t => A (iθ t)
  have hsτ : ContMDiff ID (ID.prod 𝓘(ℝ, FG)) ∞
      (fun t => TotalSpace.mk' FG (E := PH) t (sτ t)) :=
    (contMDiff_into_pullback_iff (F := FG) (E := H) ID β _).mpr
      ⟨contMDiff_id, hMat.comp hτ⟩
  have hsθ : ContMDiff ID (ID.prod 𝓘(ℝ, FG)) ∞
      (fun t => TotalSpace.mk' FG (E := PH) t (sθ t)) :=
    (contMDiff_into_pullback_iff (F := FG) (E := H) ID β _).mpr
      ⟨contMDiff_id, hMat.comp hθ⟩
  have hdiff := ContMDiff.sub_section (I := ID) (F := FG) (V := PH)
    (s := sτ) (t := sθ) hsτ hsθ
  have hdiffMat := ((contMDiff_into_pullback_iff (F := FG) (E := H) ID β
    (fun t => TotalSpace.mk' FG (E := PH) t ((sτ - sθ) t))).mp hdiff).2
  refine ⟨continuous_material_opNorm_of_prescribed_metrics gV gE πM A hMat.continuous,
    continuous_material_opNorm_of_prescribed_metrics gV gE β
      (fun t => A (iτ t) - A (iθ t)) hdiffMat.continuous, ?_⟩
  intro k θ
  let : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (V x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := V) x
  let : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := V) x
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (E x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := E) x
  let : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := E) x
  simp only [sub_self]
  exact ContinuousLinearMap.opNorm_zero (E := V (b k)) (F := E (b k)) (σ₁₂ := RingHom.id ℝ)

end Marked

#print axioms CriticalEmbedding.NewBatch05.continuous_hom_bundle_opNorm
#print axioms CriticalEmbedding.NewBatch05.contMDiff_pullback_bundleHom_iff_material_lift
#print axioms CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_opNorm_of_prescribed_metrics
#print axioms CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_marked_opNorm_and_difference

end CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm
