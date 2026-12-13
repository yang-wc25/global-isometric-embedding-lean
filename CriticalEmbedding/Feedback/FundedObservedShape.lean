import CriticalEmbedding.Feedback.FundedShapeDerivative
import CriticalEmbedding.Feedback.FundedShapeSlots

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Filter Function Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Endpoint NewBatch09 Smoothing Installation Installation.FirstJetClass
open Installation.PolarGap Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology BigOperators NNReal InnerProductSpace

section FundedObservedShape
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 200000

variable {n J : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Hess" => (X →L[ℝ] X →L[ℝ] Y)

/-- The observation slot may also vary. Its derivative costs a single
tensor derivative at the same point and the two fixed coordinate norms. -/
theorem fundedShapeSlot_derivative {U : Set X} {g : X → Y} (μ : ℝ)
    (op : IsOpen U) (sg : ContDiffOn ℝ ∞ g U) (gi : ∀ y ∈ U, Injective (fderiv ℝ g y))
    {x : X} (hx : x ∈ U) (b : Fin n × Fin n) {K : ℝ}
    (price : ‖fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray g y) x‖ ≤ K) :
    ‖fderiv ℝ (fun y ↦ fundedShapeSlot μ g y b) x‖ ≤
      K * ‖nativeSlotBasis n b.1‖ * ‖nativeSlotBasis n b.2‖ := by
  let u := nativeSlotBasis n b.1
  let v := nativeSlotBasis n b.2
  let A := fun y ↦ μ⁻¹ • nativeSecondFormArray g y
  let B := fundedShapeProjection g
  let R := ShapeResponse.rawHessian g
  let post : (Y →L[ℝ] Y) →L[ℝ] Hess →L[ℝ] Hess :=
    (ContinuousLinearMap.compL ℝ X (X →L[ℝ] Y) (X →L[ℝ] Y)).comp
      (ContinuousLinearMap.compL ℝ X Y Y)
  have reg : ContDiffOn ℝ ∞ A U := by
    have d := sg.fderiv_of_isOpen op (m:=∞) (by simp)
    have r : ContDiffOn ℝ ∞ R U := d.fderiv_of_isOpen op (m:=∞) (by simp)
    have dp : ContDiffOn ℝ ∞ B U := fundedShapeProjection_smooth op sg gi
    have same : A = fun y ↦ μ⁻¹ • post (B y) (R y) := by
      funext y
      apply ContinuousLinearMap.ext
      intro w
      apply ContinuousLinearMap.ext
      intro z
      rfl
    rw [same]
    exact ((post.contDiff.comp_contDiffOn dp).clm_apply r).const_smul μ⁻¹
  let read : Hess →L[ℝ] StrongDual ℝ Y := (innerSL ℝ (E:=Y)).comp
    ((ContinuousLinearMap.apply ℝ Y v).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] Y) u))
  have same : (fun y ↦ fundedShapeSlot μ g y b) = read ∘ A := by
    funext y
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have da := (reg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  rw [same,(read.hasFDerivAt.comp x da.hasFDerivAt).fderiv]
  have nn : 0 ≤ K := (norm_nonneg _).trans price
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let D := fderiv ℝ A x
  change ‖inner ℝ (D h u v) w‖ ≤ _
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖D h u v‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ (K * ‖h‖ * ‖u‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (((D h u).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((D.le_opNorm₂ h u).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price
            (norm_nonneg _)) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _)
    _ = K * ‖u‖ * ‖v‖ * ‖h‖ * ‖w‖ := by ring

variable {κ idx M : Type*} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [Fintype idx] [DecidableEq κ] [T2Space M] [CompactSpace M]

/-- The reached correction supplies both immersions, both lower bounds
and the Hessian bound of the new reference. No auxiliary coordinate
bound or immersion estimate remains to be supplied by the caller. -/
theorem PhysicalCorrectionOrderAt.funded_observed_shape
    {ag : BufferedScalarAtlas idx n M} (blocks : PhysicalTransferBlocks ag)
    {metric : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM IY ∞ F)
    {μ L α guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {r order : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block metric F μ L α guard r order p)
    (a : idx) {U : Set X} (op : IsOpen U) (inside : U ⊆ (ag.nativeCharts c s a).target)
    (ha : 0 < α) (one : 1 ≤ J) {β P H : ℝ} :
    let site := reachedMixedPhysicalSite ag blocks c s hs metric F smooth μ hμ hμ₁ r sampling p windows
    let f := nativeReferenceMap ag c s F a
    let g := nativeReferenceMap ag c s site.reference a
    FundedShapeLow U (site.obs a) μ f g → FundedShapeComparison J U μ β f g P H →
    ∀ x ∈ U, x ∈ site.obs a →
      ‖μ⁻¹ • fderiv ℝ (fundedShapeProjection f) x‖ ≤ (2/α)*P ∧
      ‖μ⁻¹ • fderiv ℝ (fundedShapeProjection g) x‖ ≤ (2/α)*(P+H+1/96) ∧
      ‖μ⁻¹ • nativeSecondFormArray g x‖ ≤ P+H+1/96 ∧
      ‖fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray g y) x‖ ≤
        fundedShapeDerivativePrice α L P H ∧
      ∀ b : Fin n × Fin n, ‖fderiv ℝ (fun y ↦ fundedShapeSlot μ g y b) x‖ ≤
        fundedShapeDerivativePrice α L P H * ‖nativeSlotBasis n b.1‖ * ‖nativeSlotBasis n b.2‖ := by
  intro site f g low paid x hx hz
  obtain ⟨fi,gi,fo,go,top⟩ :=
    source.funded_shape_geometry blocks smooth hμ hμ₁ hs sampling windows a inside hz
  obtain ⟨df,dg⟩ := paid.projection low op fi gi hx hz ha fo go
  have curvature := paid.derivative low op fi gi hx hz ha one fo go top
  exact ⟨df,dg,paid.divided low op hx hz,curvature,
    fun b ↦ fundedShapeSlot_derivative μ op low.comparison gi hx b curvature⟩

#print axioms fundedShapeSlot_derivative
#print axioms PhysicalCorrectionOrderAt.funded_observed_shape
end FundedObservedShape
end CriticalEmbedding.Convergence
end
