import CriticalEmbedding.Feedback.FundedTailRoom
import CriticalEmbedding.Feedback.FundedTailPurchase
noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailPaidRoom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedPaidRoomFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedPaidRoomFormSpace (n : ℕ) :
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

theorem FundedTailPaid.room
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {g : Reference.Draft.Metric n M} {F : M → Y} {μ L α guard : ℝ} {hg : 0 < guard}
    {center : idx → X} {s u t : Pos} {r order d : ℕ} {price σ ε : ℝ}
    (paid : FundedTailPaid ag blocks r d center s F L hg u t price σ ε)
    (hs : (s:ℝ) ≤ 1) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hm : 0 < μ) (hu : μ ≤ 1)
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (source : PhysicalCorrectionOrderAt ag center s blocks.block g F μ L α guard r order p)
    (dim : q+n = criticalDim n) (ha : 0 < α)
    (low : ‖p.low ag center s‖ ≤ guard) (small : p.amplitude ≤ (u:ℝ)) :
    let site := reachedMixedPhysicalSite ag blocks center s hs g F smooth μ hm hu r sampling p windows
    let b := fundedTailWidth p (blocks.block r)
    ∀ (i : idx) (N D₀ : NormalMeanChart S q site.reference (site.chart i) site.σ)
      {j : S ≃ₗ[ℝ] SymmetricSquare X} {B : ℝ},
      N.stress = j → FundedStableRoom site g j B i N →
      D₀.support = N.support → D₀.stress = N.stress →
      ∃ O : Set X, IsOpen O ∧ D₀.support ⊆ O ∧ O ⊆ D₀.domain ∧
        ForcingJet d b O D₀.support (fundedMetricOne site g i D₀)
          (fundedTailRoomPrice q ag g j μ B L α ha d) := by
  have cap := small.trans paid.2
  unfold fundedTailCut at cap
  rw [dif_pos (show (s:ℝ) ≤ 1 ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ F ∧ 0 < (t:ℝ)
    from ⟨hs,smooth,t.2⟩)] at cap
  exact source.funded_tail_room blocks smooth hm hu hg hs sampling windows dim ha low d
    (cap.trans (min_le_left _ _))

#print axioms FundedTailPaid.room
end FundedTailPaidRoom
end CriticalEmbedding.Convergence
end
