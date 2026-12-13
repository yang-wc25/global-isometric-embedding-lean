import CriticalEmbedding.Feedback.FundedTailGeometry
import CriticalEmbedding.Feedback.FundedTailMetric
import CriticalEmbedding.Feedback.FundedNormalTangent

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailLower
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTailLowerFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTailLowerFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

open GlobalEmbedding.Continuation
local notation "MetricG" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- Test the Hessian on any right inverse of the row. The frame need
not be isometric and the right inverse may have been bought for a
different positive stress metric. -/
theorem fundedTailGeometry_kernel
    {F : M → Y} {e : OpenPartialHomeomorph M X} {μ B : ℝ}
    (N : NormalMeanChart S q F e μ) {z : X} (hz : z ∈ N.domain)
    (dim : q+n = criticalDim n)
    (imm : Injective (fderiv ℝ (F ∘ (e.symm : X → M)) z))
    (sm : ContDiffAt ℝ ∞ (F ∘ (e.symm : X → M)) z)
    (frame : ‖N.frame z‖ ≤ 1) (R : V →L[ℝ] S)
    (right : RightInverse R (N.row z)) (price : ‖R‖ ≤ B) :
    let P := fundedTailGeometry μ N.stress (F ∘ (e.symm : X → M)) N.metric z
    ∀ v : Y, P.1 v = 0 → ‖v‖ ≤ B * ‖P.2.1 v‖ := by
  intro P v zero
  obtain ⟨d,hd⟩ := (fundedTailGeometry_range N hz dim imm v).mp zero
  change N.frame z d = v at hd
  subst v
  have same : (P.2.1 (N.frame z d)).comp R = innerSL ℝ d := by
    apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply]
    exact (fundedTailGeometry_read N hz sm d (R w)).trans
      (congrArg (fun t : V ↦ inner ℝ d t) (right w))
  calc
    ‖N.frame z d‖ ≤ ‖d‖ :=
      ((N.frame z).le_opNorm d).trans (mul_le_of_le_one_left (norm_nonneg _) frame)
    _ = ‖innerSL ℝ d‖ := (innerSL_apply_norm ℝ d).symm
    _ = ‖(P.2.1 (N.frame z d)).comp R‖ := congrArg norm same.symm
    _ ≤ ‖P.2.1 (N.frame z d)‖ * B :=
      ((P.2.1 (N.frame z d)).opNorm_comp_le R).trans
        (mul_le_mul_of_nonneg_left price (norm_nonneg _))
    _ = B * ‖P.2.1 (N.frame z d)‖ := mul_comm _ _

/-- The two input lower bounds share one price. The metric used in
the system is the physical metric. The inverse price comes from the
original selected room, before this change of metric. -/
theorem FundedStableRoom.tail_lower
    {site : Site} {g : MetricG} {j : S ≃ₗ[ℝ] SymmetricSquare X} {B α : ℝ}
    {i : idx} {N : NormalMeanChart S q site.reference (site.chart i) site.σ}
    (room : FundedStableRoom site g j B i N)
    (dim : q+n = criticalDim n) (ha : 0 < α)
    (lower : ∀ z ∈ site.obs i, ∀ u, α * ‖u‖ ≤
      ‖fderiv ℝ (site.G ∘ ((site.chart i).symm : X → M)) z u‖) :
    let G := site.G ∘ ((site.chart i).symm : X → M)
    let C := fundedMetricChart site g i N
    let P := fundedTailGeometry site.slope N.stress G C.metric
    (∀ z ∈ N.support, ∀ u : X, ‖u‖ ≤ max α⁻¹ B * ‖(P z).1.flip u‖) ∧
    (∀ z ∈ N.support, ∀ v : Y, (P z).1 v = 0 → ‖v‖ ≤ max α⁻¹ B * ‖(P z).2.1 v‖) := by
  intro G C P
  have slope (z : X) (hz : z ∈ N.support) (u : X) :
      ‖u‖ ≤ α⁻¹ * ‖fderiv ℝ G z u‖ :=
    (le_inv_mul_iff₀ ha).mpr (lower z (room.1 hz) u)
  constructor
  · intro z hz u
    have eq : (P z).1.flip u = innerSL ℝ (fderiv ℝ G z u) :=
      fundedTailGeometry_tangent site.slope N.stress G C.metric z u
    rw [eq,innerSL_apply_norm]
    exact (slope z hz u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  intro z hz v zero
  have live := N.buffered hz
  have inj : Injective (fderiv ℝ G z) := by
    apply (injective_iff_map_eq_zero (fderiv ℝ G z)).2
    intro u hu
    have h := slope z hz u
    rw [hu,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have chart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have sm : ContDiffAt ℝ ∞ G z :=
    ((smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas chart (N.inside live))).contDiffAt
  let D := NormalMeanChart.fundedDivided site i C
  have right := metricRowRightInverse_rightInverse (N.metric z) (N.positive z live)
    (N.row z) (N.onto z live)
  obtain ⟨frame,price⟩ := room.2.1 z live
  exact fundedTailGeometry_kernel D live dim inj sm frame
    (metricRowRightInverse (N.metric z) (N.row z)) right
    (price.trans (le_max_right _ _)) v zero

/-- Read the slope lower bound from the same correction-order receipt
already used at the reached state. -/
theorem PhysicalCorrectionOrderAt.funded_tail_lower
    {ag : BufferedScalarAtlas idx n M} (blocks : PhysicalTransferBlocks ag)
    {g : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    {μ L α guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    {center : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {r order : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (source : PhysicalCorrectionOrderAt ag center s blocks.block g F μ L α guard r order p)
    (dim : q+n = criticalDim n) (ha : 0 < α) :
    let site := reachedMixedPhysicalSite ag blocks center s hs g F smooth μ hμ hμ₁ r sampling p windows
    ∀ (i : idx) (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
      {j : S ≃ₗ[ℝ] SymmetricSquare X} {B : ℝ},
    FundedStableRoom site g j B i N →
    let G := site.G ∘ ((site.chart i).symm : X → M)
    let C := fundedMetricChart site g i N
    let P := fundedTailGeometry site.slope N.stress G C.metric
    (∀ z ∈ N.support, ∀ u : X, ‖u‖ ≤ max α⁻¹ B * ‖(P z).1.flip u‖) ∧
    (∀ z ∈ N.support, ∀ v : Y, (P z).1 v = 0 → ‖v‖ ≤ max α⁻¹ B * ‖(P z).2.1 v‖) := by
  intro site i N j B room
  exact room.tail_lower dim ha (fun z hz ↦
    (source.funded_native_tangent_data blocks smooth hμ hμ₁ hs sampling windows i z hz).1)

#print axioms fundedTailGeometry_kernel
#print axioms FundedStableRoom.tail_lower
#print axioms PhysicalCorrectionOrderAt.funded_tail_lower

end FundedTailLower
end CriticalEmbedding.Convergence
end
