import CriticalEmbedding.Feedback.FundedTailInputsJet
import CriticalEmbedding.Feedback.FundedTailLower
import CriticalEmbedding.Feedback.FundedTailJets

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailRoom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTailRoomFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTailRoomFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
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

local notation "Pos" => {v : ℝ // 0 < v}

/-- The observation and inverse prices are those of the original room,
even if the domain was later restricted to install the physical metric.
Only support and stress equality are needed to transfer the lower bounds. -/
theorem exists_funded_tail_room_response (ag : BufferedScalarAtlas idx n M)
    (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ B L α : ℝ) (ha : 0 < α) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ site : Site, site.atlas = ag → site.slope = μ →
      q+n = criticalDim n →
      (∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x)) →
      ∀ (i : idx) (N D₀ : NormalMeanChart S q site.reference (site.chart i) site.σ),
      N.stress = j → FundedStableRoom site g j B i N →
      D₀.support = N.support → D₀.stress = N.stress →
      ∀ ell : Pos, (ell:ℝ) ≤ 1 →
      let G := site.G ∘ ((site.chart i).symm : X → M)
      (∀ z ∈ site.obs i, ∀ u, α * ‖u‖ ≤ ‖fderiv ℝ G z u‖) →
      ForcingJet d ell (site.chart i).target (site.obs i) (fderiv ℝ G) L →
      ForcingJet d ell (site.chart i).target (site.obs i) (fderiv ℝ (fderiv ℝ G)) L →
      ∃ O : Set X, IsOpen O ∧ D₀.support ⊆ O ∧ O ⊆ D₀.domain ∧
        ForcingJet d ell O D₀.support (fundedMetricOne site g i D₀) K := by
  obtain ⟨D,_,c,hc,input⟩ := exists_funded_tail_system_inputs (q:=q) ag g j μ L d
  obtain ⟨C,hC,buy⟩ := exists_fundedTailSystem_inverse_price (n:=n) (Y:=Y) (X:=X)
    (S:=S) d D (max α⁻¹ B) c hc
  let out := fundedTailResponseMap (Y:=Y) (X:=X) (integerFeedbackStressRead j)
  refine ⟨‖out‖ * C,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro site atlas slope dim imm i N D₀ stress room supp read ell unit G lower first second
  let A := fundedMetricChart site g i D₀
  let P := fundedTailGeometry site.slope D₀.stress G A.metric
  have chosen : D₀.stress = j := read.trans stress
  have covered : D₀.support ⊆ site.obs i := by rw [supp]; exact room.1
  obtain ⟨jet,pos⟩ := input site atlas slope i D₀ chosen covered ell unit first second
  obtain ⟨tan,core⟩ := room.tail_lower dim ha lower
  have t₀ : ∀ z ∈ D₀.support, ∀ u : X, ‖u‖ ≤ max α⁻¹ B * ‖(P z).1.flip u‖ := by
    rw [supp]
    exact tan
  have k₀ : ∀ z ∈ D₀.support, ∀ v : Y, (P z).1 v = 0 →
      ‖v‖ ≤ max α⁻¹ B * ‖(P z).2.1 v‖ := by
    rw [supp]
    intro z hz v hv
    change ‖v‖ ≤ max α⁻¹ B * ‖fundedTailHessian site.slope D₀.stress
      (fderiv ℝ (fderiv ℝ G) z) v‖
    rw [read]
    exact core z hz v hv
  obtain ⟨O,op,left,right,valid,sold⟩ := buy ell D₀.domain D₀.support P D₀.openDomain
    D₀.buffered jet t₀ k₀ pos
  refine ⟨O,op,left,right,ForcingJet.congr op left (ForcingJet.linear op left out sold) ?_⟩
  intro z hz
  have same : fundedMetricOne site g i D₀ z =
      fundedTailResponse (integerFeedbackStressRead D₀.stress) (P z) :=
    fundedMetricOne_tail_response site g i D₀ dim imm (right hz) (valid z hz)
  rw [chosen] at same
  exact same

#print axioms exists_funded_tail_room_response

/-- This price is fixed after installation and before selecting any
later state, support, observation point or active room. -/
def fundedTailRoomPrice (q : ℕ) (ag : BufferedScalarAtlas idx n M) (g : MetricG)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ B L α : ℝ) (ha : 0 < α) (d : ℕ) : ℝ :=
  (exists_funded_tail_room_response (q:=q) ag g j μ B (max L 1) α ha d).choose

theorem fundedTailRoomPrice_nonneg (q : ℕ) (ag : BufferedScalarAtlas idx n M) (g : MetricG)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ B L α : ℝ) (ha : 0 < α) (d : ℕ) :
    0 ≤ fundedTailRoomPrice q ag g j μ B L α ha d :=
  (exists_funded_tail_room_response (q:=q) ag g j μ B (max L 1) α ha d).choose_spec.1

theorem PhysicalCorrectionOrderAt.funded_tail_room
    {ag : BufferedScalarAtlas idx n M} (blocks : PhysicalTransferBlocks ag)
    {g : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    {μ L α guard : ℝ} (hm : 0 < μ) (hu : μ ≤ 1) (hg : 0 < guard)
    {center : idx → X} {s : Pos} (hs : (s:ℝ) ≤ 1)
    {r order : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (source : PhysicalCorrectionOrderAt ag center s blocks.block g F μ L α guard r order p)
    (dim : q+n = criticalDim n) (ha : 0 < α)
    (low : ‖p.low ag center s‖ ≤ guard) (d : ℕ)
    (entry : p.amplitude ≤ (fundedTailReferenceLimit ag center s hs F smooth
      (blocks.block r) guard hg d : ℝ)) :
    let site := reachedMixedPhysicalSite ag blocks center s hs g F smooth μ hm hu r sampling p windows
    let b := fundedTailWidth p (blocks.block r)
    ∀ (i : idx) (N D₀ : NormalMeanChart S q site.reference (site.chart i) site.σ)
      {j : S ≃ₗ[ℝ] SymmetricSquare X} {B : ℝ},
      N.stress = j → FundedStableRoom site g j B i N →
      D₀.support = N.support → D₀.stress = N.stress →
      ∃ O : Set X, IsOpen O ∧ D₀.support ⊆ O ∧ O ⊆ D₀.domain ∧
        ForcingJet d b O D₀.support (fundedMetricOne site g i D₀)
          (fundedTailRoomPrice q ag g j μ B L α ha d) := by
  intro site b i N D₀ j B stress room supp read
  have buy := (exists_funded_tail_room_response (q:=q) ag g j μ B (max L 1) α ha d).choose_spec.2
  have imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x) := (source.native_source hs).2.1
  have unit : (b:ℝ) ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le (blocks.block r).ε)
      p.width_le_one).trans (Real.rpow_le_one p.positive.le p.small.le (blocks.block r).ε_pos.le)
  obtain ⟨first,second⟩ := source.funded_tail_reference (blocks:=blocks) hs smooth
    hm hu hg sampling windows low d entry i
  exact buy site rfl rfl dim imm i N D₀ stress room supp read b unit
    (fun z hz ↦ (source.funded_native_tangent_data blocks smooth hm hu hs
      sampling windows i z hz).1) first second

#print axioms PhysicalCorrectionOrderAt.funded_tail_room
end FundedTailRoom
end CriticalEmbedding.Convergence
end
