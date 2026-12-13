import CriticalEmbedding.Convergence.PhysicalPrimaryTransportBridge
import CriticalEmbedding.Feedback.FundedShapeComparison
import CriticalEmbedding.Feedback.FundedNormalTangent
import CriticalEmbedding.Feedback.FundedSumNormal

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Filter Function Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Endpoint NewBatch09 Smoothing Installation Installation.FirstJetClass
open Installation.PolarGap Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology BigOperators NNReal InnerProductSpace

section FundedShapeProjection
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 200000

variable {n J : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

def fundedShapeProjection (f : X → Y) (y : X) : Y →L[ℝ] Y :=
  (firstJetNormal (fderiv ℝ f y)).starProjection

/-- The two genuine projectors are measured at the same point, with
the same slope. Their prices involve no negative power of that slope. -/
theorem FundedShapeComparison.projection
    {U Z : Set X} {μ β P H α : ℝ} {f g : X → Y}
    (paid : FundedShapeComparison J U μ β f g P H)
    (low : FundedShapeLow U Z μ f g) (op : IsOpen U)
    (fi : ∀ y ∈ U, Injective (fderiv ℝ f y))
    (gi : ∀ y ∈ U, Injective (fderiv ℝ g y))
    {x : X} (hx : x ∈ U) (hz : x ∈ Z) (ha : 0 < α)
    (old : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ f x v‖)
    (new : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ g x v‖) :
    ‖μ⁻¹ • fderiv ℝ (fundedShapeProjection f) x‖ ≤ (2/α)*P ∧
    ‖μ⁻¹ • fderiv ℝ (fundedShapeProjection g) x‖ ≤ (2/α)*(P+H+1/96) := by
  have base : ‖μ⁻¹ • nativeSecondFormArray f x‖ ≤ P := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      paid.2.2.1.2.2 0 (Nat.zero_le J) x hx
  have factor : 0 ≤ 2/α := by positivity
  exact ⟨(norm_divided_native_normal_projection_derivative_le f op low.original fi x hx α μ ha old).trans
    (mul_le_mul_of_nonneg_left base factor),
    (norm_divided_native_normal_projection_derivative_le g op low.comparison gi x hx α μ ha new).trans
    (mul_le_mul_of_nonneg_left (paid.divided low op hx hz) factor)⟩

variable {κ idx M : Type*} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [Fintype idx] [DecidableEq κ] [T2Space M] [CompactSpace M]

/-- The first-array data used on both sides of the projection estimate
are already present on the original correction order, with the chart
and iteration state fixed. -/
theorem PhysicalCorrectionOrderAt.funded_shape_geometry
    {ag : BufferedScalarAtlas idx n M} (blocks : PhysicalTransferBlocks ag)
    {metric : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM IY ∞ F)
    {μ L α guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {r order : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block metric F μ L α guard r order p)
    (a : idx) {U : Set X} (inside : U ⊆ (ag.nativeCharts c s a).target)
    {x : X} (hz : x ∈ ag.observationSet c s a) :
    let site := reachedMixedPhysicalSite ag blocks c s hs metric F smooth μ hμ hμ₁ r sampling p windows
    let f := nativeReferenceMap ag c s F a
    let g := nativeReferenceMap ag c s site.reference a
    (∀ y ∈ U, Injective (fderiv ℝ f y)) ∧
    (∀ y ∈ U, Injective (fderiv ℝ g y)) ∧
    (∀ v, α * ‖v‖ ≤ ‖fderiv ℝ f x v‖) ∧
    (∀ v, α * ‖v‖ ≤ ‖fderiv ℝ g x v‖) ∧ ‖ShapeResponse.rawHessian g x‖ ≤ L := by
  intro site f g
  let e := ag.nativeCharts c s a
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (ag.smoothChart a) (c a) s
  have old : ∀ y ∈ U, Injective (fderiv ℝ f y) := by
    intro y hy
    have hit : y ∈ e.target := inside hy
    have back : Injective (inverseChartTangent e y) := by
      have inv : Injective (mfderiv IM IM (e.symm : X → M) y) :=
        ((maximalChart_mdifferentiable he).symm.mfderiv_bijective (x:=y) hit).1
      exact inv.comp (tangentSpaceCastModel IM y).symm.injective
    let G := F ∘ (e.symm : X → M)
    have reg : ContDiffAt ℝ ∞ G y :=
      ((smooth (e.symm y)).comp y (contMDiffAt_symm_of_mem_maximalAtlas he hit)).contDiffAt
    have scaled : fderiv ℝ f y = (s:ℝ)⁻¹ • fderiv ℝ G y :=
      ((reg.differentiableAt (by simp)).hasFDerivAt.const_smul ((s:ℝ)⁻¹)).fderiv
    rw [scaled]
    intro v w eq
    change (s:ℝ)⁻¹ • fderiv ℝ G y v = (s:ℝ)⁻¹ • fderiv ℝ G y w at eq
    have same := (smul_right_inj (inv_ne_zero s.property.ne')).mp eq
    dsimp only [G] at same
    rw [fderiv_chart_repr_apply F e he hit ((smooth _).mdifferentiableAt (by simp)) v,
      fderiv_chart_repr_apply F e he hit ((smooth _).mdifferentiableAt (by simp)) w] at same
    exact back (source.1.2.1.referenceImmersion (e.symm y)
      ((tangentSpaceCastModel IY (F (e.symm y))).injective same))
  have new : ∀ y ∈ U, Injective (fderiv ℝ g y) :=
    fun y hy ↦ funded_divided_chart_injective site (source.native_source hs).2.1 a y (inside hy)
  have data := source.funded_native_tangent_data blocks smooth hμ hμ₁ hs sampling windows a x hz
  refine ⟨old,new,?_,data.1,data.2.1⟩
  let fc := nativePosition (F ∘ ((ag.chart a).symm : X → M)) (c a) s
  have centered : fc = fun y ↦ f y - (s:ℝ)⁻¹ • F ((ag.chart a).symm (c a)) := by
    funext y
    exact smul_sub (s:ℝ)⁻¹ _ _
  have df : fderiv ℝ fc x = fderiv ℝ f x := by rw [centered,fderiv_sub_const]
  rw [← df]
  exact (source.1.2.1.referenceFirst a x hz).2

#print axioms FundedShapeComparison.projection
#print axioms PhysicalCorrectionOrderAt.funded_shape_geometry
end FundedShapeProjection
end CriticalEmbedding.Convergence
end
