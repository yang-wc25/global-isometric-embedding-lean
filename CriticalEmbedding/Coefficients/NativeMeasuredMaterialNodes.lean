import CriticalEmbedding.Coefficients.NativeUnitKernelTransport
import CriticalEmbedding.Coefficients.NativeElectedPencilLifts
import CriticalEmbedding.SignedPencils.P04.StructuredCubicSubmersion
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.MaterialSquareRows
import CriticalEmbedding.Coefficients.NativeMovingGaussianMatrices
import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns
import CriticalEmbedding.Coefficients.NativeGaussianGroupRegularity

/-! Measured material nodes, stress chart changes, prescribed kernel directions,
named mixed stress rows, and normal mean sample readings extracted along a clean
dependency boundary from `NativeOriginalMaterialSpectralRoom`. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup ContinuousLinearMap.toNormedSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise TensorProduct Bundle Manifold

open Stress NativeStress KernelTransport Installation Continuation

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

section MeasuredMaterialNodes

variable {S Y : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (j : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) {c x : M} (hx : x∈(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c).source)

private theorem originalChartTensorEquiv_mixed' (Q : Old x) (u v : StrongDual ℝ Model) :
    mixedStressCovector j u v ((originalChartTensorEquiv j hx) Q) =
      originalPolarRow x (u.comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)
        (v.comp (chart_tangent_equiv hx).choose.toContinuousLinearMap) Q :=
  originalChartTensorEquiv_mixed j hx Q u v

private theorem originalChartTensorEquiv_position' (e : Basis (Fin n) ℝ Model)
    (Q : Old x) (v : StrongDual ℝ Model) (i : Fin n) :
    e.coord i (contractionKernelCovectorOperator j.toLinearMap v ((originalChartTensorEquiv j hx) Q)) =
      e.coord i ((chart_tangent_equiv hx).choose
        (originalStressTangent x Q (v.comp (chart_tangent_equiv hx).choose.toContinuousLinearMap))) :=
  originalChartTensorEquiv_position j hx e Q v i



/-- The two finite coordinate models label the same original tensor at the
overlap point. Continuity is taken between the two finite-dimensional
models. -/
def originalStressChartChange {S₂ : Type*} [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
    [FiniteDimensional ℝ S₂] (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M}
    (hx₂ : x∈(extChartAt IM c₂).source) : S≃L[ℝ] S₂ :=
  let e := originalChartTensorEquiv j hx
  let e₂ := originalChartTensorEquiv j₂ hx₂
  let f : S≃ₗ[ℝ] S₂ := {
    toFun := fun v => e₂ (e.symm v)
    invFun := fun w => e (e₂.symm w)
    left_inv := fun v => by simp only [e₂.symm_apply_apply,e.apply_symm_apply]
    right_inv := fun w => by simp only [e.symm_apply_apply,e₂.apply_symm_apply]
    map_add' := fun v w => by simp only [map_add]
    map_smul' := fun a v => by simp only [map_smul, RingHom.id_apply] }
  f.toContinuousLinearEquiv

theorem originalStressChartChange_original {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M}
    (hx₂ : x∈(extChartAt IM c₂).source) (Q : Old x) :
    originalStressChartChange j hx j₂ hx₂ ((originalChartTensorEquiv j hx) Q)=originalChartTensorEquiv j₂ hx₂ Q := by
  change originalChartTensorEquiv j₂ hx₂ ((originalChartTensorEquiv j hx).symm ((originalChartTensorEquiv j hx) Q))=_
  rw [(originalChartTensorEquiv j hx).symm_apply_apply]

/-- The full pairing of the prescribed stress metric in these particular
coordinates. Both arguments represent original tensors at this point. -/
def originalStressChartForm
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    S→L[ℝ] StrongDual ℝ S := by
  let a : S→ₗ[ℝ] Old x := (originalChartTensorEquiv j hx).symm.toLinearMap
  let e : S→L[ℝ] Old x := a.toContinuousLinearMap
  let B : Old x→L[ℝ] StrongDual ℝ (Old x) := stressMetricCLM g x
  let pre : StrongDual ℝ (Old x)→L[ℝ] StrongDual ℝ S :=
    LinearMap.toContinuousLinearMap
      { toFun := fun l => l.comp e
        map_add' := fun _ _ => by ext _; rfl
        map_smul' := fun _ _ => by ext _; rfl }
  exact pre.comp (B.comp e)

theorem originalStressChartForm_apply
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (v w : S) :
    originalStressChartForm j hx g v w=stressMetricForm g x ((originalChartTensorEquiv j hx).symm v) ((originalChartTensorEquiv j hx).symm w) := rfl

private theorem originalStressChartForm_positive
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (v : S) (hv : v≠0) : 0<originalStressChartForm j hx g v v := by
  rw [originalStressChartForm_apply]
  apply stressMetricForm_pos
  intro zero
  exact hv ((originalChartTensorEquiv j hx).symm.injective (zero.trans (map_zero (originalChartTensorEquiv j hx).symm).symm))

/-- Positivity of the prescribed metric and equality of the two finite
dimensions supply the metric equivalence used by the row projection. -/
def originalPrescribedStressMetric
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    S≃L[ℝ] StrongDual ℝ S := by
  let B := originalStressChartForm j hx g
  have kerB : B.toLinearMap.ker=⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    change v=0
    by_contra nz
    have vanish : B v=0 := hv
    have pos : 0<B v v := originalStressChartForm_positive j hx g v nz
    exact pos.ne' (congrArg (fun r : StrongDual ℝ S => r v) vanish)
  have hi : Injective B.toLinearMap := LinearMap.ker_eq_bot.mp kerB
  let dual : S ≃ₗᵢ[ℝ] StrongDual ℝ S := InnerProductSpace.toDual ℝ S
  have onto : Surjective B.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dual.toLinearEquiv.finrank_eq).mp hi
  exact (LinearEquiv.ofBijective B.toLinearMap ⟨hi,onto⟩).toContinuousLinearEquiv

theorem originalPrescribedStressMetric_apply
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (v w : S) :
    originalPrescribedStressMetric j hx g v w=stressMetricForm g x ((originalChartTensorEquiv j hx).symm v) ((originalChartTensorEquiv j hx).symm w) := rfl

/-- The full prescribed bilinear form agrees on the overlap for any two
original tensors, including mixed pairings. -/
theorem originalPrescribedStressMetric_change {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (v w : S) :
    originalPrescribedStressMetric j₂ hx₂ g (originalStressChartChange j hx j₂ hx₂ v)
        (originalStressChartChange j hx j₂ hx₂ w)=originalPrescribedStressMetric j hx g v w := by
  let t := originalChartTensorEquiv j₂ hx₂
  change stressMetricForm g x (t.symm (t ((originalChartTensorEquiv j hx).symm v))) (t.symm (t ((originalChartTensorEquiv j hx).symm w)))=_
  simpa only [t.symm_apply_apply] using (originalPrescribedStressMetric_apply j hx g v w).symm

/-- A supplied coordinate Riesz map represents the prescribed metric exactly
when it agrees on all mixed pairs of original tensors. -/
theorem originalPrescribedStressMetric_eq_iff
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (A : S≃L[ℝ] StrongDual ℝ S) :
    A=originalPrescribedStressMetric j hx g ↔
      ∀ Q V:Old x,A ((originalChartTensorEquiv j hx) Q) ((originalChartTensorEquiv j hx) V)=stressMetricForm g x Q V := by
  constructor
  · rintro rfl Q V
    simpa only [(originalChartTensorEquiv j hx).symm_apply_apply] using originalPrescribedStressMetric_apply j hx g ((originalChartTensorEquiv j hx) Q) ((originalChartTensorEquiv j hx) V)
  · intro compare
    apply DFunLike.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have h := compare ((originalChartTensorEquiv j hx).symm v) ((originalChartTensorEquiv j hx).symm w)
    simp only [(originalChartTensorEquiv j hx).apply_symm_apply] at h
    exact h.trans (originalPrescribedStressMetric_apply j hx g v w).symm

/-- A full original forcing uses the inverse tensor coordinate map. -/
def originalStressChartDemand (T : StrongDual ℝ (Old x)) : StrongDual ℝ S :=
  T.comp (originalChartTensorEquiv j hx).symm.toLinearMap.toContinuousLinearMap

theorem originalStressChartDemand_original (T : StrongDual ℝ (Old x)) (Q : Old x) :
    originalStressChartDemand j hx T ((originalChartTensorEquiv j hx) Q)=T Q := by
  change T ((originalChartTensorEquiv j hx).symm ((originalChartTensorEquiv j hx) Q))=T Q
  rw [(originalChartTensorEquiv j hx).symm_apply_apply]

/-- Reading an existing full coordinate demand on the original fiber gives
the unique original functional that returns this same coordinate demand. -/
theorem existsUnique_originalStressChartDemand (T₁ : StrongDual ℝ S) :
    ∃! T : StrongDual ℝ (Old x), originalStressChartDemand j hx T=T₁ := by
  let L := (originalChartTensorEquiv j hx).toLinearMap.toContinuousLinearMap
  let T := T₁.comp L
  refine ⟨T,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    change T₁ ((originalChartTensorEquiv j hx) ((originalChartTensorEquiv j hx).symm v))=T₁ v
    rw [(originalChartTensorEquiv j hx).apply_symm_apply]
  · intro A same
    apply ContinuousLinearMap.ext
    intro Q
    change A Q=T₁ ((originalChartTensorEquiv j hx) Q)
    exact (originalStressChartDemand_original j hx A Q).symm.trans
      (DFunLike.congr_fun same ((originalChartTensorEquiv j hx) Q))

/-- On an actual overlap the right inverse, kernel projector, transpose
coefficient and both summands of the forcing all use the prescribed
metric on the same original stress fiber. Rows are compared by applying
them to each original tensor once. -/
theorem originalPrescribedRow_change {S₂ Y₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [NormedAddCommGroup Y₂]
    [InnerProductSpace ℝ Y₂] [FiniteDimensional ℝ Y₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (F : S→L[ℝ] Y) (G : S₂→L[ℝ] Y₂) (output : Y≃L[ℝ] Y₂)
    (onto : Surjective F) (rows : ∀ Q:Old x,G (originalChartTensorEquiv j₂ hx₂ Q)=output (F ((originalChartTensorEquiv j hx) Q)))
    (T : StrongDual ℝ (Old x)) :
    let source := originalStressChartChange j hx j₂ hx₂
    let m₁ := originalPrescribedStressMetric j hx g
    let m₂ := originalPrescribedStressMetric j₂ hx₂ g
    let T₁ := originalStressChartDemand j hx T
    let T₂ := originalStressChartDemand j₂ hx₂ T
    (metricRowRightInverse m₂ G).comp output.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricRowRightInverse m₁ F) ∧
      (metricKernelProjection m₂ G).comp source.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricKernelProjection m₁ F) ∧
      (metricRowCoefficient m₂ G T₂).comp output.toContinuousLinearMap=metricRowCoefficient m₁ F T₁ ∧
      (fullRowDemand m₂ G T₂).comp source.toContinuousLinearMap=fullRowDemand m₁ F T₁ ∧
      (fullKernelDemand m₂ G T₂).comp source.toContinuousLinearMap=fullKernelDemand m₁ F T₁ := by
  intro source m₁ m₂ T₁ T₂
  have pos₁ (v:S) (nz:v≠0) : 0<m₁ v v := originalStressChartForm_positive j hx g v nz
  have pos₂ (v:S₂) (nz:v≠0) : 0<m₂ v v := originalStressChartForm_positive j₂ hx₂ g v nz
  have eqRow (v:S) : G (source v)=output (F v) := by
    obtain ⟨Q,rfl⟩ := (originalChartTensorEquiv j hx).surjective v
    rw [show source ((originalChartTensorEquiv j hx) Q)=_ from originalStressChartChange_original j hx j₂ hx₂ Q]
    exact rows Q
  have eqT (v:S) : T₂ (source v)=T₁ v := by
    obtain ⟨Q,rfl⟩ := (originalChartTensorEquiv j hx).surjective v
    rw [show source ((originalChartTensorEquiv j hx) Q)=_ from originalStressChartChange_original j hx j₂ hx₂ Q]
    exact (originalStressChartDemand_original j₂ hx₂ T Q).trans (originalStressChartDemand_original j hx T Q).symm
  have energy := originalPrescribedStressMetric_change j hx j₂ hx₂ g
  obtain ⟨inv,proj⟩ := fullMetricRow_transport m₁ m₂ pos₁ pos₂ F G onto source output energy eqRow
  exact ⟨inv,proj,fullDemandParts_transport m₁ m₂ pos₁ pos₂ F G onto source output energy eqRow T₁ T₂ eqT⟩


/-- The physical polar read in the chosen independent stress and tangent
coordinates. -/
def originalMixedChartDemand (A V : StrongDual ℝ (TangentSpace IM x)) : StrongDual ℝ S :=
  mixedStressCovector j (A.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap)
    (V.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap)

theorem originalMixedChartDemand_original (A V : StrongDual ℝ (TangentSpace IM x)) (Q : Old x) :
    originalMixedChartDemand j hx A V ((originalChartTensorEquiv j hx) Q)=originalPolarRow x A V Q := by
  have pull (u : StrongDual ℝ (TangentSpace IM x)) :
      (u.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap=u := by
    apply ContinuousLinearMap.ext
    intro v
    change u ((chart_tangent_equiv hx).choose.symm ((chart_tangent_equiv hx).choose v))=u v
    rw [(chart_tangent_equiv hx).choose.symm_apply_apply]
  have compare := originalChartTensorEquiv_mixed' j hx Q
    (A.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap) (V.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap)
  simp only [pull] at compare
  exact compare

theorem originalMixedChartDemand_change {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model)
    {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source) (A V : StrongDual ℝ (TangentSpace IM x)) (v : S) :
    originalMixedChartDemand j₂ hx₂ A V (originalStressChartChange j hx j₂ hx₂ v)=
      originalMixedChartDemand j hx A V v := by
  obtain ⟨Q,rfl⟩ := (originalChartTensorEquiv j hx).surjective v
  rw [originalStressChartChange_original]
  exact (originalMixedChartDemand_original j₂ hx₂ A V Q).trans
    (originalMixedChartDemand_original j hx A V Q).symm

/-- The detected physical right contributes the same transpose on both
charts, even when each chart keeps its own fixed positive Riesz map.
For the complete derivative the stress-coordinate correction is the
original mixed polar row evaluated on the transported stress increment. -/
theorem movingOriginalMixedRead_chart {Z X S₂ Y₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [FiniteDimensional ℝ Y₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (metric : S≃L[ℝ] StrongDual ℝ S) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (φ : Z→X) (F : X→S→L[ℝ] Y) (G : Z→S₂→L[ℝ] Y₂)
    (E : Z→S≃L[ℝ] S₂) (L : Z→Y≃L[ℝ] Y₂) (y : Z)
    (center : E y=originalStressChartChange j hx j₂ hx₂)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ (fun z => (E z).toContinuousLinearMap) y)
    (ld : DifferentiableAt ℝ (fun z => (L z).toContinuousLinearMap) y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v))
    (onto : Surjective (F (φ y))) (A V : StrongDual ℝ (TangentSpace IM x))
    (right : V.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap ∈
      (normedMixedStressPencil j (F (φ y)) (A.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap)).ker) :
    let t₂ := originalChartTensorEquiv j₂ hx₂
    let β := metricRowCoefficient metric (F (φ y)) (originalMixedChartDemand j hx A V)
    let γ := metricRowCoefficient metric₂ (G y) (originalMixedChartDemand j₂ hx₂ A V)
    γ.comp (L y).toContinuousLinearMap=β ∧
    ∀ (Q : Old x),(originalChartTensorEquiv j hx) Q∈(F (φ y)).ker → ∀ η,
      γ (fderiv ℝ G y η (t₂ Q))=β (fderiv ℝ F (φ y) (fderiv ℝ φ y η) ((originalChartTensorEquiv j hx) Q))-
        originalPolarRow x A V (t₂.symm (fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η ((originalChartTensorEquiv j hx) Q))) := by
  intro t₂ β γ
  let T := originalMixedChartDemand j hx A V
  let T₂ := originalMixedChartDemand j₂ hx₂ A V
  have ann : ∀ v∈(F (φ y)).ker,T v=0 :=
    (mem_normedMixedStressPencil_ker_iff j (F (φ y)) (A.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap)
      (V.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap)).mp right
  have same (v : S) : T₂ (E y v)=T v := by
    rw [center]
    exact originalMixedChartDemand_change j hx j₂ hx₂ A V v
  refine ⟨(annihilatingRowCoefficient_transport metric metric₂ pos pos₂ (F (φ y)) (G y) onto
    (E y) (L y) germ.self_of_nhds T T₂ same ann).1,?_⟩
  intro Q null η
  let Δ := fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η ((originalChartTensorEquiv j hx) Q)
  have old := movingAnnihilatingRead_chart metric metric₂ pos pos₂ φ F G E L y pd fd gd ed ld
    germ onto T T₂ same ann η ⟨(originalChartTensorEquiv j hx) Q,null⟩
  have point : E y ((originalChartTensorEquiv j hx) Q)=t₂ Q :=
    (congrArg (fun e : S≃L[ℝ] S₂ => e ((originalChartTensorEquiv j hx) Q)) center).trans (originalStressChartChange_original j hx j₂ hx₂ Q)
  have corr : T₂ Δ=originalPolarRow x A V (t₂.symm Δ) := by
    have h := originalMixedChartDemand_original j₂ hx₂ A V (t₂.symm Δ)
    rw [show (originalChartTensorEquiv j₂ hx₂) (t₂.symm Δ) = Δ from t₂.apply_symm_apply Δ] at h
    exact h
  change γ (fderiv ℝ G y η (E y ((originalChartTensorEquiv j hx) Q)))=
    β (fderiv ℝ F (φ y) (fderiv ℝ φ y η) ((originalChartTensorEquiv j hx) Q))-T₂ Δ at old
  simpa only [point,corr] using old

/-- Unit normalization in the prescribed metric on the original stress fiber. -/
def prescribedStressDirection
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (x : M) (Q : Old x) : Old x :=
  (Real.sqrt (stressMetricForm g x Q Q))⁻¹ • Q

theorem prescribedStressDirection_kernel_unit
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (Q : Old x) (nz : Q≠0) (rowOp : S→L[ℝ] Y) (null : (originalChartTensorEquiv j hx) Q∈rowOp.ker) :
    let a := Real.sqrt (stressMetricForm g x Q Q)
    let q := prescribedStressDirection g x Q
    0<a ∧ a • q=Q ∧ (originalChartTensorEquiv j hx) q∈rowOp.ker ∧ stressMetricForm g x q q=1 := by
  intro a q
  have pos : 0<stressMetricForm g x Q Q := by
    apply stressMetricForm_pos
    exact nz
  have ha : 0<a := Real.sqrt_pos.mpr pos
  have sq : a^2=stressMetricForm g x Q Q := Real.sq_sqrt pos.le
  have scale : q=a⁻¹ • Q := rfl
  refine ⟨ha,by rw [scale,smul_smul,mul_inv_cancel₀ ha.ne',one_smul],?_,?_⟩
  · rw [scale,map_smul]
    exact rowOp.ker.smul_mem _ null
  · rw [scale]
    change stressMetricCLM g x (a⁻¹ • Q) (a⁻¹ • Q)=1
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a⁻¹ * (a⁻¹ * stressMetricForm g x Q Q)=1
    rw [← sq]
    field_simp [ha.ne']

/-- The chosen finite-source event may be retained, including the same recovered
old stress and the two signed Haar cells, while testing a nonzero original tensor. -/
theorem on_full_original_kernel_of_unit
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (rowOp : S→L[ℝ] Y)
    (event : S→Prop)
    (onUnit : ∀ v∈rowOp.ker,stressMetricForm g x ((originalChartTensorEquiv j hx).symm v) ((originalChartTensorEquiv j hx).symm v)=1 → event v)
    (Q : Old x) (nz : Q≠0) (null : (originalChartTensorEquiv j hx) Q∈rowOp.ker) :
    let a := Real.sqrt (stressMetricForm g x Q Q)
    let v := (originalChartTensorEquiv j hx) (prescribedStressDirection g x Q)
    0<a ∧ a • v=(originalChartTensorEquiv j hx) Q ∧ event v := by
  intro a v
  obtain ⟨ha,scale,member,unit⟩ := prescribedStressDirection_kernel_unit j hx g Q nz rowOp null
  refine ⟨ha,((originalChartTensorEquiv j hx).map_smul a _).symm.trans (congrArg (originalChartTensorEquiv j hx) scale),onUnit v member ?_⟩
  simpa only [v,(originalChartTensorEquiv j hx).symm_apply_apply] using unit

/-- Pull the full derivative at this point back in both of its arguments. -/
def originalSampleJetAt (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (v : TangentSpace IM x) (Q : Old x) : Y :=
  rowJet ((chart_tangent_equiv hx).choose v) ((originalChartTensorEquiv j hx) Q)

/-- The two real tables on the original material tangent space. The second table
tests the supplied full derivative on each actual stress, at this material point. -/
def originalSampleTables (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a v : StrongDual ℝ Model) (Q : Fin 2→Old x) :
    Matrix (Fin n) (Fin 2) ℝ × Matrix (Fin n) (Fin 2) ℝ :=
  (fun i k => e.coord i ((chart_tangent_equiv hx).choose (originalStressTangent x (Q k) (((v : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)))),
   fun i k => metricRowCoefficient metric rowOp (mixedStressCovector j a v)
     (originalSampleJetAt j hx rowJet ((chart_tangent_equiv hx).choose.symm (e i)) (Q k)))

theorem full_table_original_sample (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a v : StrongDual ℝ Model) (left : Fin 2→S) :
    fullShapeJetTable j metric e (rowOp,rowJet) a v left=
      originalSampleTables j hx metric e rowOp rowJet a v (fun k => (originalChartTensorEquiv j hx).symm (left k)) := by
  apply Prod.ext
  · funext i k
    have h := originalChartTensorEquiv_position' j hx e ((originalChartTensorEquiv j hx).symm (left k)) v i
    rw [(originalChartTensorEquiv j hx).apply_symm_apply] at h
    exact h
  · funext i k
    change metricRowCoefficient metric rowOp (mixedStressCovector j a v) (rowJet (e i) (left k)) =
      metricRowCoefficient metric rowOp (mixedStressCovector j a v)
        (rowJet ((chart_tangent_equiv hx).choose ((chart_tangent_equiv hx).choose.symm (e i)))
          ((originalChartTensorEquiv j hx) ((originalChartTensorEquiv j hx).symm (left k))))
    rw [(chart_tangent_equiv hx).choose.apply_symm_apply,(originalChartTensorEquiv j hx).apply_symm_apply]

/-- Transport of the actual ordinary mixed equations to intrinsic cotangents
and tensors. The signed margin scales with the norm of the input tensor in
the prescribed metric. Both real first-order tables use the same full jet. -/
theorem source_sample_original_signed_rows
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a : StrongDual ℝ Model) (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S)
    (H : Matrix (Fin n) (Fin n) ℂ) (physical : NativePhysicalSampleAt j metric e rowOp rowJet a right left H)
    (Q : Old x) (nz : Q≠0) (sg r : ℝ)
    (signed : r<sg*mixedStressCovector j a a ((originalChartTensorEquiv j hx) (prescribedStressDirection g x Q))) :
    let angle := ((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)
    let rights := fun k => ((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)
    let actual := fun k => (originalChartTensorEquiv j hx).symm (left k)
    let tables := fun k => originalSampleTables j hx metric e rowOp rowJet a (right k) actual
    r*Real.sqrt (stressMetricForm g x Q Q)<sg*originalPolarRow x angle angle Q ∧
    (∀ k (P : Old x),(originalChartTensorEquiv j hx) P∈rowOp.ker → originalPolarRow x angle (rights k) P=0) ∧
    (∀ k,(originalChartTensorEquiv j hx) (actual k)∈rowOp.ker ∧
      ∀ v : StrongDual ℝ (TangentSpace IM x),originalPolarRow x angle v (actual k)=0) ∧
    nativePhysicalPair j metric e rowOp rowJet a right left=
      (openedRightTable (fun k => (tables k).1),openedRightTable (fun k => (tables k).2)) := by
  intro angle rights actual tables
  have pos : 0<stressMetricForm g x Q Q := by
    apply stressMetricForm_pos
    exact nz
  let length := Real.sqrt (stressMetricForm g x Q Q)
  have hlen : 0<length := Real.sqrt_pos.mpr pos
  have unitRep : length • prescribedStressDirection g x Q=Q := by
    change length • (length⁻¹ • Q)=Q
    rw [smul_smul,mul_inv_cancel₀ hlen.ne',one_smul]
  refine ⟨?_,?_,?_,?_⟩
  · have eval : length*mixedStressCovector j a a ((originalChartTensorEquiv j hx) (prescribedStressDirection g x Q))=
        originalPolarRow x angle angle Q := by
      calc
        _ = mixedStressCovector j a a ((originalChartTensorEquiv j hx) (length • prescribedStressDirection g x Q)) := by
          rw [map_smul,map_smul,smul_eq_mul]
        _ = _ := by
          rw [unitRep]
          exact originalChartTensorEquiv_mixed' j hx Q a a
    change r*length<sg*originalPolarRow x angle angle Q
    rw [← eval]
    calc
      _ < (sg*mixedStressCovector j a a ((originalChartTensorEquiv j hx) (prescribedStressDirection g x Q)))*length :=
        mul_lt_mul_of_pos_right signed hlen
      _ = _ := by ring
  · intro k P member
    have killed : right k∈(normedMixedStressPencil j rowOp a).ker := physical.1 k
    exact (originalChartTensorEquiv_mixed' j hx P a (right k)).symm.trans
      ((mem_normedMixedStressPencil_ker_iff j rowOp a (right k)).mp killed _ member)
  · intro k
    have hleft := physical.2.1 k
    refine ⟨by simpa only [actual,(originalChartTensorEquiv j hx).apply_symm_apply] using hleft.1,?_⟩
    intro v
    let w := v.comp (chart_tangent_equiv hx).choose.symm.toContinuousLinearMap
    have back : ((w : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)=v := by
      ext t
      change v ((chart_tangent_equiv hx).choose.symm ((chart_tangent_equiv hx).choose t))=v t
      rw [(chart_tangent_equiv hx).choose.symm_apply_apply]
    have mixed := originalChartTensorEquiv_mixed' j hx (actual k) a w
    rw [back] at mixed
    rw [←mixed]
    simpa only [actual,(originalChartTensorEquiv j hx).apply_symm_apply] using hleft.2 w
  · change (openedRightTable _,openedRightTable _)=_
    have each (k : Fin 2) : fullShapeJetTable j metric e (rowOp,rowJet) a (right k) left=tables k :=
      full_table_original_sample j hx metric e rowOp rowJet a (right k) left
    simp only [each]

/-- On a surjective full row, P04's metric coefficient is the unique
transpose solution for the indicated pair of original material covectors. -/
theorem original_sample_metric_row_eq
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S,v≠0→0<metric v v)
    (rowOp : S→L[ℝ] Y) (onto : Surjective rowOp) (a v : StrongDual ℝ Model)
    (null : mixedStressPencil j rowOp a v=0) (reader : StrongDual ℝ Y) :
    (∀ Q : Old x,reader (rowOp ((originalChartTensorEquiv j hx) Q))=originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((v : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) Q) ↔
    reader=metricRowCoefficient metric rowOp (mixedStressCovector j a v) := by
  have compare : (reader.comp rowOp=mixedStressCovector j a v) ↔
      reader=metricRowCoefficient metric rowOp (mixedStressCovector j a v) :=
    mixedStressCovector_coefficient_iff j rowOp onto metric positive a v null reader
  rw [← compare]
  constructor
  · intro h
    ext s
    obtain ⟨Q,rfl⟩ := (originalChartTensorEquiv j hx).surjective s
    exact (h Q).trans (originalChartTensorEquiv_mixed' j hx Q a v).symm
  · intro h Q
    exact (DFunLike.congr_fun h ((originalChartTensorEquiv j hx) Q)).trans (originalChartTensorEquiv_mixed' j hx Q a v)


/-- Both real matrices of an ordinary node expressed on original material
tangents and stresses, followed by the very same complex change of right pair. -/
def originalOpenedPair (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a : StrongDual ℝ Model) (right : Fin 2→StrongDual ℝ Model) (actual : Fin 2→Old x) :
    Matrix (Fin n) (Fin 2) ℂ × Matrix (Fin n) (Fin 2) ℂ :=
  let t := fun k => originalSampleTables j hx metric e rowOp rowJet a (right k) actual
  (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))

/-- A measured node on the normalized chart tensor gives the actual intrinsic
signed reading on the input tensor. The interpolation, two positive matrices,
irrational rate and opened correction all use the original sample's Hessian. -/
theorem measured_signed_node_on_original_cone
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (Q : Old x) (nz : Q≠0) (sg r : ℝ)
    (node : ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ left : Fin 2→S,
      ∃ H : Matrix (Fin n) (Fin n) ℂ,
        let tab := nativePhysicalPair j metric e rowOp rowJet a right left
        let rate := nativePhysicalRatio j metric e rowOp rowJet a right left H
        r<sg*mixedStressCovector j a a ((originalChartTensorEquiv j hx) (prescribedStressDirection g x Q)) ∧
        finrank ℝ (mixedStressPencil j rowOp a).ker=2 ∧ NativePhysicalSampleAt j metric e rowOp rowJet a right left H ∧
        (phaseImaginaryWeight H).PosDef ∧ (phaseRowGram tab.1 tab.2).PosDef ∧
        Irrational rate ∧ OpenedScalarCorrection e a H tab.1 tab.2) :
    ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ actual : Fin 2→Old x,∃ H : Matrix (Fin n) (Fin n) ℂ,
      let angle := ((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)
      let left := fun k => (originalChartTensorEquiv j hx) (actual k)
      let tab := originalOpenedPair j hx metric e rowOp rowJet a right actual
      let rate := nativePhysicalRatio j metric e rowOp rowJet a right left H
      r*Real.sqrt (stressMetricForm g x Q Q)<sg*originalPolarRow x angle angle Q ∧
      (∀ k (P : Old x),(originalChartTensorEquiv j hx) P∈rowOp.ker → originalPolarRow x angle (((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) P=0) ∧
      (∀ k,(originalChartTensorEquiv j hx) (actual k)∈rowOp.ker ∧
        ∀ v : StrongDual ℝ (TangentSpace IM x),originalPolarRow x angle v (actual k)=0) ∧
      finrank ℝ (mixedStressPencil j rowOp a).ker=2 ∧ NativePhysicalSampleAt j metric e rowOp rowJet a right left H ∧
      H.transpose=H ∧ H*tab.1=tab.2 ∧ (phaseImaginaryWeight H).PosDef ∧
      (phaseRowGram tab.1 tab.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection e a H tab.1 tab.2 := by
  obtain ⟨a,b₁,L,H,floor,rank,atNode,imag,gram,irr,correct⟩ := node
  let actual := fun k => (originalChartTensorEquiv j hx).symm (L k)
  have back : (fun k => (originalChartTensorEquiv j hx) (actual k))=L := funext (fun k => (originalChartTensorEquiv j hx).apply_symm_apply (L k))
  obtain ⟨intrinsic,rightKernel,leftKernel,tabEq⟩ :=
    source_sample_original_signed_rows j hx g metric e rowOp rowJet a b₁ L H atNode Q nz sg r floor
  change nativePhysicalPair j metric e rowOp rowJet a b₁ L=originalOpenedPair j hx metric e rowOp rowJet a b₁ actual at tabEq
  refine ⟨a,b₁,actual,H,?_⟩
  dsimp only
  rw [back,←tabEq]
  exact ⟨intrinsic,rightKernel,leftKernel,rank,atNode,atNode.2.2.1,atNode.2.2.2.1,imag,gram,irr,correct⟩


section PhysicalNamedOutput
variable {h : ℕ}
local notation "OutAt" => CriticalEmbedding.E h

/-- Coordinates of the full metric transpose solution in the actual ordered
Euclidean row space. -/
def namedMixedStressRow (metric : S≃L[ℝ] StrongDual ℝ S) (C₁ : S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) : Fin h→ℝ :=
  fun i => metricRowCoefficient metric C₁ (mixedStressCovector j a v)
    ((EuclideanSpace.basisFun (Fin h) ℝ) i)

theorem chartOutputCovector_coordinates (e : Fin h→ℝ) (i : Fin h) :
    chartOutputCovector e ((EuclideanSpace.basisFun (Fin h) ℝ) i)=e i := by
  simp [chartOutputCovector_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply]

theorem namedMixedStressRow_covector (metric : S≃L[ℝ] StrongDual ℝ S) (C₁ : S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) :
    chartOutputCovector (namedMixedStressRow j metric C₁ a v)=metricRowCoefficient metric C₁ (mixedStressCovector j a v) := by
  let basis := EuclideanSpace.basisFun (Fin h) ℝ
  apply ContinuousLinearMap.ext
  intro y
  have lin : (chartOutputCovector (namedMixedStressRow j metric C₁ a v)).toLinearMap=
      (metricRowCoefficient metric C₁ (mixedStressCovector j a v)).toLinearMap :=
    basis.toBasis.ext (fun i => chartOutputCovector_coordinates _ i)
  exact DFunLike.congr_fun lin y

/-- The all-tensor equation characterizes the entire tuple of named rows.
It is obtained from the two kernel tests and the actual onto shape, without
supplying a separate physical transpose solution. -/
theorem named_full_transpose_iff
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (C₁ : S→L[ℝ] OutAt) (onto : Surjective C₁) (a v : StrongDual ℝ Model)
    (null : mixedStressPencil j C₁ a v=0) (e : Fin h→ℝ) :
    (∀ Q : Old x,∑ i,e i*(C₁ ((originalChartTensorEquiv j hx) Q)) i=originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((v : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) Q) ↔
      e=namedMixedStressRow j metric C₁ a v := by
  have row := original_sample_metric_row_eq j hx metric positive C₁ onto a v null (chartOutputCovector e)
  simp only [chartOutputCovector_apply] at row
  rw [row]
  constructor
  · intro eq
    funext i
    have same := DFunLike.congr_fun eq ((EuclideanSpace.basisFun (Fin h) ℝ) i)
    simpa only [chartOutputCovector_coordinates,namedMixedStressRow] using same
  · rintro rfl
    exact namedMixedStressRow_covector j metric C₁ a v

/-- Real position and named velocity coefficients for every left tensor,
before either high-group or two-column complex assembly. -/
def namedOriginalJetTable {J : Type*} (coords : Basis (Fin n) ℝ Model)
    (rowJet : Model→L[ℝ] S→L[ℝ] OutAt) (v : StrongDual ℝ Model) (Q : J→Old x) (e : Fin h→ℝ) :
    Matrix (Fin n) J ℝ × Matrix (Fin n) J ℝ :=
  (fun i k => coords.coord i ((chart_tangent_equiv hx).choose (originalStressTangent x (Q k) (((v : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)))),
   fun i k => ∑ l,e l*(originalSampleJetAt j hx rowJet ((chart_tangent_equiv hx).choose.symm (coords i)) (Q k)) l)

theorem fullShapeJetTableFor_named {J : Type*} (metric : S≃L[ℝ] StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (D₁ : Model→L[ℝ] S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) (Q : J→Old x) :
    fullShapeJetTableFor j metric coords (C₁,D₁) a v (fun i => (originalChartTensorEquiv j hx) (Q i)) =
      namedOriginalJetTable j hx coords D₁ v Q (namedMixedStressRow j metric C₁ a v) := by
  apply Prod.ext
  · funext i k
    exact originalChartTensorEquiv_position' j hx coords (Q k) v i
  · funext i k
    let e := namedMixedStressRow j metric C₁ a v
    change metricRowCoefficient metric C₁ (mixedStressCovector j a v) (D₁ (coords i) ((originalChartTensorEquiv j hx) (Q k))) =
      ∑ l,e l*(D₁ ((chart_tangent_equiv hx).choose ((chart_tangent_equiv hx).choose.symm (coords i))) ((originalChartTensorEquiv j hx) (Q k))) l
    rw [(chart_tangent_equiv hx).choose.apply_symm_apply,←namedMixedStressRow_covector j metric C₁ a v,chartOutputCovector_apply]

/-- Both ordinary rows are bought from the current full shape, on every
original stress. The interpolation equation and the derivative table use the
same sampled node and the same full output, including off-kernel readings. -/
theorem actual_sample_named_transpose
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (onto : Surjective C₁)
    (D₁ : Model→L[ℝ] S→L[ℝ] OutAt) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (sample : NativePhysicalSampleAt j metric coords C₁ D₁ a right left H) :
    let actual := fun k => (originalChartTensorEquiv j hx).symm (left k)
    let e := fun k => namedMixedStressRow j metric C₁ a (right k)
    let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ k (P : Old x),∑ i,e k i*(C₁ ((originalChartTensorEquiv j hx) P)) i=
        originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) P) ∧
    (∀ k (f : Fin h→ℝ),(∀ P : Old x,∑ i,f i*(C₁ ((originalChartTensorEquiv j hx) P)) i=
        originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) P) → f=e k) ∧
    nativePhysicalPair j metric coords C₁ D₁ a right left=pair ∧
    H*pair.1=pair.2 := by
  intro actual e t pair
  have iffRow (k : Fin 2) := named_full_transpose_iff j hx metric positive C₁ onto a (right k) (sample.1 k)
  have sameLeft : (fun k => (originalChartTensorEquiv j hx) (actual k))=left := funext (fun k => (originalChartTensorEquiv j hx).apply_symm_apply (left k))
  have table (k : Fin 2) : fullShapeJetTable j metric coords (C₁,D₁) a (right k) left=t k := by
    have eq := fullShapeJetTableFor_named j hx metric coords C₁ D₁ a (right k) actual
    rw [sameLeft] at eq
    exact eq
  have pairEq : nativePhysicalPair j metric coords C₁ D₁ a right left=pair := by
    change (openedRightTable _,openedRightTable _)=_
    simp only [table,pair]
  refine ⟨fun k => (iffRow k (e k)).mpr rfl,fun k f => (iffRow k f).mp,pairEq,?_⟩
  rw [←pairEq]
  exact sample.2.2.2.1

/-- The two full-transpose equations and all 96 original material tensors
of one installed structured target. The actual target, charged Gram rank,
surjective normal block and three independent reading forms stay on the
input high group. -/
theorem installed_high_named_transpose
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (D₁ : Model→L[ℝ] S→L[ℝ] OutAt)
    (stress : Old x) (sg : ℝ) (success : InstalledCubicSuccess j metric coords C₁ D₁ ((originalChartTensorEquiv j hx) stress) sg) :
    ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ actual : Fin 96→Old x,
      let left := fun k => (originalChartTensorEquiv j hx) (actual k)
      let e := fun k => namedMixedStressRow j metric C₁ a (right k)
      let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
      let X₁ := columnsOfRealImag (t 0).1 (t 1).1
      let F₁ := columnsOfRealImag (t 0).2 (t 1).2
      let rawTables := fun k => fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) left
      (∀ k (P : Old x),∑ i,e k i*(C₁ ((originalChartTensorEquiv j hx) P)) i=originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) P) ∧
      (∀ k (r₁ : Fin h→ℝ),(∀ P : Old x,∑ i,r₁ i*(C₁ ((originalChartTensorEquiv j hx) P)) i=
        originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) P) → r₁=e k) ∧
      (∀ k,rawTables k=t k) ∧
      pairStructuredReading (fun k => (rawTables k).1,fun k => (rawTables k).2)=
        cubicStructuredReading (fun ν σ => (t ν).1.transpose*(t σ).2) ∧
      0<sg*originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) stress ∧ finrank ℝ (mixedStressPencil j C₁ a).ker=96 ∧
      Surjective C₁ ∧ (∀ k,mixedStressPencil j C₁ a (right k)=0) ∧
      (∀ k,left k∈C₁.ker ∧ ∀ v,mixedStressCovector j a v (left k)=0) ∧
      LinearIndependent ℝ right ∧ LinearIndependent ℝ actual ∧
      Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₁ a)).comp (mixedStressRieszPencil j C₁)) ∧
      9≤((phaseRowGram X₁ F₁).map Complex.re).rank ∧
      ∃ v : Fin 96→ℝ, LinearIndependent ℝ (fun k => physicalReadingForms X₁ F₁ k v) := by
  obtain ⟨a,right,source,full,rank,sign,rightNull,leftNull,rightInd,leftInd,normal,gram,read⟩ := success
  let actual := fun k => (originalChartTensorEquiv j hx).symm (source k)
  let e := fun k => namedMixedStressRow j metric C₁ a (right k)
  let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
  have left : (fun k => (originalChartTensorEquiv j hx) (actual k))=source := funext (fun k => (originalChartTensorEquiv j hx).apply_symm_apply (source k))
  have eq (k : Fin 2) : fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) source=t k := by
    have h₁ := fullShapeJetTableFor_named j hx metric coords C₁ D₁ a (right k) actual
    rwa [left] at h₁
  have name (k : Fin 2) := named_full_transpose_iff j hx metric positive C₁ full a (right k) (rightNull k)
  have actualInd : LinearIndependent ℝ actual :=
    leftInd.map' (originalChartTensorEquiv j hx).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (originalChartTensorEquiv j hx).symm.injective)
  refine ⟨a,right,actual,?_⟩
  intro left' e' t' X₁ F₁ rawTables
  have tt (k : Fin 2) : rawTables k=t' k := by
    change fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) (fun i => (originalChartTensorEquiv j hx) (actual i))=t k
    rw [left]
    exact eq k
  refine ⟨fun k => (name k (e k)).mpr rfl,fun k f => (name k f).mp,tt,?_,?_,rank,full,
    rightNull,?_,rightInd,actualInd,normal,?_,?_⟩
  · rw [pairStructuredReading_prod]
    simp only [tt]
  · rwa [←originalChartTensorEquiv_mixed' j hx stress a a]
  · intro k
    change (originalChartTensorEquiv j hx) ((originalChartTensorEquiv j hx).symm (source k))∈C₁.ker ∧
      ∀ v,mixedStressCovector j a v ((originalChartTensorEquiv j hx) ((originalChartTensorEquiv j hx).symm (source k)))=0
    simpa only [(originalChartTensorEquiv j hx).apply_symm_apply] using leftNull k
  · simpa only [X₁,F₁,eq] using gram
  · simpa only [X₁,F₁,eq] using read

/-- Every output covector is determined by its coefficients in the actual
named orthonormal basis. -/
theorem named_output_from_basis (r : StrongDual ℝ OutAt) :
    chartOutputCovector (fun i => r ((EuclideanSpace.basisFun (Fin h) ℝ) i))=r := by
  let basis := EuclideanSpace.basisFun (Fin h) ℝ
  have eq : (chartOutputCovector (fun i => r (basis i))).toLinearMap=r.toLinearMap :=
    basis.toBasis.ext (fun i => chartOutputCovector_coordinates _ i)
  exact ContinuousLinearMap.ext (fun y => DFunLike.congr_fun eq y)

/-- Named coordinates of the actual mean coefficient. The factor comes from
the real normal strain; forcing is any covector on the complete stress space. -/
def namedMeanRow (metric : S≃L[ℝ] StrongDual ℝ S) (row : S→L[ℝ] OutAt) (forcing : StrongDual ℝ S) :
    Fin h→ℝ :=
  fun i => ((-1/2 : ℝ) • metricRowCoefficient metric row forcing) ((EuclideanSpace.basisFun (Fin h) ℝ) i)

theorem original_named_mean_decomposition
    (metric : S≃L[ℝ] StrongDual ℝ S) (row : S→L[ℝ] OutAt) (forcing : StrongDual ℝ S) (A : Old x) :
    let Q := (originalChartTensorEquiv j hx) A
    let e := namedMeanRow metric row forcing
    forcing Q= -2*(∑ i,e i*(row Q) i)+forcing (metricKernelProjection metric row Q) := by
  intro Q e
  have rep := DFunLike.congr_fun (named_output_from_basis ((-1/2 : ℝ) • metricRowCoefficient metric row forcing))
    (row Q)
  change chartOutputCovector e (row Q)=((-1/2 : ℝ) • metricRowCoefficient metric row forcing) (row Q) at rep
  rw [chartOutputCovector_apply] at rep
  rw [rep]
  change forcing Q= -2*((-1/2 : ℝ)*forcing (metricRowRightInverse metric row (row Q)))+
    forcing (Q-metricRowRightInverse metric row (row Q))
  rw [map_sub]
  ring

/-- The full spatial jet of a calibrated kernel frame can be tested without
choosing a continuation of any of its vectors. Differentiating the weighted
kernel projection of the given chart supplies that continuation. -/
theorem original_named_projection_differential
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω) (positive : ∀ z∈Ω,∀ Q:S,Q≠0 → 0<met z Q Q)
    (onto : ∀ z∈Ω,Surjective (row z)) {y : Model} (inside : y∈Ω)
    (a v : StrongDual ℝ Model) (u : Model) (Q : S) (null : Q∈(row y).ker) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let read := namedMixedStressRow j (met y) (row y) a v
    (-originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((v : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) ((originalChartTensorEquiv j hx).symm (fderiv ℝ proj y u Q)))=
      ∑ l,read l*(fderiv ℝ row y u Q) l := by
  intro proj read
  have derivative := fderiv_metricKernelProjection_apply_of_mem opened met row smoothMet smoothRow
    positive onto inside u Q null
  have polar := originalChartTensorEquiv_mixed' j hx ((originalChartTensorEquiv j hx).symm (fderiv ℝ proj y u Q)) a v
  rw [(originalChartTensorEquiv j hx).apply_symm_apply] at polar
  calc
    _ = -mixedStressCovector j a v (fderiv ℝ proj y u Q) := congrArg (fun w : ℝ => -w) polar.symm
    _ = metricRowCoefficient (met y) (row y) (mixedStressCovector j a v) (fderiv ℝ row y u Q) := by
      rw [show fderiv ℝ proj y u Q= -metricRowRightInverse (met y) (row y) (fderiv ℝ row y u Q)
        from derivative,map_neg,neg_neg]
      rfl
    _ = _ := by
      rw [←namedMixedStressRow_covector j (met y) (row y) a v,chartOutputCovector_apply]

/-- Read the same sampled node in a smooth normal mean chart. Its forcing
keeps its kernel component on every stress. Both mixed readers annihilate
that component, and the derivative of the true weighted kernel projection
gives every entry of the opened velocity table at this material point. -/
theorem original_normal_mean_sample_readings
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω) (positive : ∀ z∈Ω,∀ Q:S,Q≠0 → 0<met z Q Q)
    (onto : ∀ z∈Ω,Surjective (row z)) {y : Model} (inside : y∈Ω) (forcing : StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt j (met y) coords (row y) (fderiv ℝ row y) a right left H) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let means := namedMeanRow (met y) (row y) forcing
    let actual := fun k => (originalChartTensorEquiv j hx).symm (left k)
    let e := fun k => namedMixedStressRow j (met y) (row y) a (right k)
    let t := fun k => namedOriginalJetTable j hx coords (fderiv ℝ row y) (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ A : Old x,let Q := (originalChartTensorEquiv j hx) A
      forcing Q= -2*(∑ i,means i*(row y Q) i)+forcing (proj y Q)) ∧
    (∀ k (A : Old x),originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) ((originalChartTensorEquiv j hx).symm (proj y ((originalChartTensorEquiv j hx) A)))=0) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old x,∑ i,f₁ i*(row y ((originalChartTensorEquiv j hx) A)) i=originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) A) ↔
        f₁=e k) ∧
    (∀ k i l,(t k).2 i l= -originalPolarRow x (((a : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap)) (((right k : StrongDual ℝ Model).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap))
      ((originalChartTensorEquiv j hx).symm (fderiv ℝ proj y (coords i) (left l)))) ∧
    nativePhysicalPair j (met y) coords (row y) (fderiv ℝ row y) a right left=pair ∧ H*pair.1=pair.2 := by
  intro proj means actual e t pair
  obtain ⟨_,_,pairEq,hess⟩ := actual_sample_named_transpose j hx (met y) (positive y inside)
    coords (row y) (onto y inside) (fderiv ℝ row y) a right left H physical
  refine ⟨original_named_mean_decomposition j hx (met y) (row y) forcing,?_,?_,?_,pairEq,hess⟩
  · intro k A
    let Q := proj y ((originalChartTensorEquiv j hx) A)
    have null : Q∈(row y).ker :=
      metricKernelProjection_mem (met y) (positive y inside) (row y) (onto y inside) ((originalChartTensorEquiv j hx) A)
    have killed := (mem_normedMixedStressPencil_ker_iff j (row y) a (right k)).mp (physical.1 k) Q null
    have polar := originalChartTensorEquiv_mixed' j hx ((originalChartTensorEquiv j hx).symm Q) a (right k)
    rw [(originalChartTensorEquiv j hx).apply_symm_apply] at polar
    exact polar.symm.trans killed
  · intro k f₁
    exact named_full_transpose_iff j hx (met y) (positive y inside) (row y) (onto y inside)
      a (right k) (physical.1 k) f₁
  · intro k i l
    change (∑ z,(e k z)*(fderiv ℝ row y ((chart_tangent_equiv hx).choose ((chart_tangent_equiv hx).choose.symm (coords i))) ((originalChartTensorEquiv j hx) ((originalChartTensorEquiv j hx).symm (left l)))) z)=_
    rw [(chart_tangent_equiv hx).choose.apply_symm_apply,(originalChartTensorEquiv j hx).apply_symm_apply]
    exact (original_named_projection_differential j hx Ω opened met row smoothMet smoothRow positive onto inside
      a (right k) (coords i) (left l) (physical.2.1 l).1).symm


end PhysicalNamedOutput
end MeasuredMaterialNodes

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
