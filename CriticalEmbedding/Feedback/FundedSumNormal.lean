import CriticalEmbedding.Feedback.FundedNormalHistory

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing Installation.PolarGap
open scoped BigOperators ContDiff Topology InnerProductSpace

section FundedSumNormal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 170000

variable {κ idx M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Site" => MixedPhysicalSite κ idx n M

/-- Passing to the native chart and dividing by the positive physical scale
preserves injectivity on the whole chart target. -/
theorem funded_divided_chart_injective (site : Site)
    (imm : ∀ x : M, Injective (mfderiv IM IY site.reference x))
    (a : idx) (z : X) (hz : z ∈ (site.chart a).target) :
    Injective (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z) := by
  let e := site.chart a
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have back : Injective (inverseChartTangent e z) := by
    have inverse : Injective (mfderiv IM IM (e.symm : X → M) z) :=
      ((maximalChart_mdifferentiable he).symm.mfderiv_bijective (x:=z) hz).1
    exact inverse.comp (tangentSpaceCastModel IM z).symm.injective
  let F := site.reference ∘ (e.symm : X → M)
  have smooth : ContDiffAt ℝ ∞ F z :=
    ((site.smooth (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt
  have scaled : fderiv ℝ (site.G ∘ (e.symm : X → M)) z =
      (site.scale:ℝ)⁻¹ • fderiv ℝ F z :=
    ((smooth.differentiableAt (by simp)).hasFDerivAt.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  change Injective (fderiv ℝ (site.G ∘ (e.symm : X → M)) z)
  rw [scaled]
  intro v w h
  change (site.scale:ℝ)⁻¹ • fderiv ℝ F z v = (site.scale:ℝ)⁻¹ • fderiv ℝ F z w at h
  have same : fderiv ℝ F z v = fderiv ℝ F z w :=
    (smul_right_inj (inv_ne_zero site.scale.property.ne')).mp h
  dsimp only [F] at same
  rw [fderiv_chart_repr_apply site.reference e he hz
      ((site.smooth _).mdifferentiableAt (by simp)) v,
    fderiv_chart_repr_apply site.reference e he hz
      ((site.smooth _).mdifferentiableAt (by simp)) w] at same
  exact back (imm (e.symm z) ((tangentSpaceCastModel IY (site.reference (e.symm z))).injective same))

/-- The active branch is in the chart frame. On the inactive branch
the field vanishes at the same point. -/
theorem funded_reading_normal {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {P : QuarticMeanField n M} {U : Set X} {read : X → X → X → ℝ}
    (seen : NormalMeanReading F e σ P U read) {y : X} (hy : y ∈ U) :
    P.field (e.symm y) ∈ firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y) := by
  cases seen with
  | active N inside same _ =>
    have value : P.field (e.symm y) = N.position y := same hy
    rw [value]
    exact N.normal y (inside hy) ((InnerProductSpace.toDual ℝ _).symm (N.coefficient y))
  | inactive outside =>
    rw [image_eq_zero_of_notMem_tsupport (outside y hy)]
    exact Submodule.zero_mem _

variable [Fintype idx] [DecidableEq κ] [T2Space M] [CompactSpace M]
  {site : Site} {cnt : ℕ} {summands : Fin cnt → QuarticMeanField n M}
  {K : idx → X → X → X → ℝ}

/-- The same neighborhood works for all summands, including an empty
family. Restricting the common observation to the target retains z. -/
theorem FundedPlacementTest.sum_normal
    (test : FundedPlacementTest site summands K) (a : idx) (z : X) (hz : z ∈ site.obs a) :
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
      ∀ y ∈ O, (finiteNormalMean Finset.univ summands).field ((site.chart a).symm y) ∈
        (LinearMap.range (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) y).toLinearMap)ᗮ := by
  have target : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  obtain ⟨U,read,opened,here,seen⟩ := test.reading a z hz
  refine ⟨U ∩ (site.chart a).target,opened.inter (site.chart a).open_target,
    ⟨here,target⟩,Set.inter_subset_right,?_⟩
  intro y hy
  change (∑ i, (summands i).field) ((site.chart a).symm y) ∈ _
  rw [Finset.sum_apply]
  exact Submodule.sum_mem _ (fun i _ ↦ funded_reading_normal (seen i) hy.1)

/-- Neighborhood form used by NormalMeanChart.normal_strain_kills_row_kernel. -/
theorem FundedPlacementTest.sum_normal_eventually
    (test : FundedPlacementTest site summands K) (a : idx) (z : X) (hz : z ∈ site.obs a) :
    ∀ᶠ y in 𝓝 z, (finiteNormalMean Finset.univ summands).field ((site.chart a).symm y) ∈
      firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) y) := by
  obtain ⟨O,opened,here,_,normal⟩ := test.sum_normal a z hz
  filter_upwards [opened.mem_nhds here] with y hy
  exact normal y hy

/-- The actual smoothed reference and the same scale come from the
correction receipt on the reached state. -/
theorem PhysicalCorrectionOrderAt.funded_reached_chart_injective
    {ag : BufferedScalarAtlas idx n M} (blocks : PhysicalTransferBlocks ag)
    {g : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM IY ∞ F)
    {μ L α guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {r order : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block g F μ L α guard r order p) :
    let active := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
    ∀ a z, z ∈ (active.chart a).target →
      Injective (fderiv ℝ (active.G ∘ ((active.chart a).symm : X → M)) z) := by
  intro active
  exact funded_divided_chart_injective active (source.native_source hs).2.1

#print axioms PhysicalCorrectionOrderAt.funded_reached_chart_injective
#print axioms funded_divided_chart_injective
#print axioms funded_reading_normal
#print axioms FundedPlacementTest.sum_normal
#print axioms FundedPlacementTest.sum_normal_eventually
end FundedSumNormal
end CriticalEmbedding.Convergence
end
