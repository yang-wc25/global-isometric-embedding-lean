import CriticalEmbedding.NewBatch05.OperatorNormContinuity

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

#print axioms CriticalEmbedding.NewBatch05.continuous_hom_bundle_opNorm
#print axioms CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_opNorm_of_prescribed_metrics

end CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm
