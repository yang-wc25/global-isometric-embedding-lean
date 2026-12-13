import CriticalEmbedding.Feedback.FundedTailPaidRoom
import CriticalEmbedding.Feedback.FundedTailPaidJets
import CriticalEmbedding.Feedback.FundedTailOverlap
import CriticalEmbedding.Feedback.FundedTailEscape
import CriticalEmbedding.Feedback.FundedMetricEscape
import CriticalEmbedding.Feedback.FundedTailPurchase
import CriticalEmbedding.Feedback.FundedMetricPull

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailAggregate
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTailAggregateFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTailAggregateFormSpace (n : ℕ) :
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

local notation "Pos" => {x : ℝ // 0 < x}


def fundedTailAggregatePrice (q : ℕ) (ag : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ B L α : ℝ) (ha : 0 < α) (Q : ℕ) : ℝ :=
  fundedTailPullPrice ag Q (fundedTailRoomPrice q ag g j μ B L α ha Q)

def FundedTailKernels (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (r m Q : ℕ) (price : ℝ≥0)
    (cost : NativeGridSeedCosts) (chart : Room → idx)
    (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
    (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
    (g : Reference.Draft.Metric n M) (B τ : ℝ) : Prop :=
    ∃ D₀ : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ,
      (∀ l, (D₀ l).domain ⊆ (N l).domain ∧ (D₀ l).support = (N l).support ∧
        (D₀ l).stress = (N l).stress ∧ (D₀ l).row = (N l).row ∧ (D₀ l).frame = (N l).frame) ∧
      let W := fun l ↦ fundedMetricChart site g (chart l) (D₀ l)
      let owner := fun l ↦ site.chart (chart l)
      let K := fundedRoomResidual site part owner W
      let L := fun (T : RoomTensor) l a ↦ fundedMetricKernelPull site g a (chart l) (D₀ l) T
      ∃ means returned : Room → QuarticMeanField n M,
        let name := (Fintype.equivFin Room).symm
        let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
        let R := fundedNegativeGram P
        FundedOwnerFormula site part owner W site.demand means ∧
        FundedOwnerFormula site part owner W R returned ∧
        FundedInverseContact site part owner W j (fundedMetricFee q site.atlas g j B) cost means returned ∧
        FundedTailOperatorPaid site (fundedReturnOperator site chart part W) r Q price ∧
        (FundedTailKernelHit site part (K site.demand) (L site.demand)
          (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)
          ((cost.meanError 0:ℝ) * site.amplitude^(9/8:ℝ)) ∨
        (¬ FundedTotalVelocity site P r m τ cost ∧
          FundedTailKernelHit site part (K R) (L R)
            (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)
            ((cost.meanError 2:ℝ) * site.amplitude^(1/8:ℝ))))

theorem FundedTailPaid.kernels
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {g : Reference.Draft.Metric n M} {F : M → Y} {μ L α guard : ℝ} {hg : 0 < guard}
    {center : idx → X} {s u t : Pos} {r order d : ℕ} {B σ ε : ℝ} {ha : 0 < α}
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {quote : ℝ}
    (paid : FundedTailPaid ag blocks r d center s F L hg u t quote σ ε)
    (allow : fundedTailAggregatePrice q ag g j μ B L α ha d ≤ |quote|)
    (hs : (s:ℝ) ≤ 1) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hm : 0 < μ) (hu : μ ≤ 1)
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (source : PhysicalCorrectionOrderAt ag center s blocks.block g F μ L α guard r order p)
    (dim : q+n = criticalDim n)
    (std : PhysicalIterationStandard ag center s hs blocks.block g F ((s:ℝ)*μ) r p)
    (exp : (blocks.block r).ε = blockExponent r/2048)
    (low : ‖p.low ag center s‖ ≤ guard) (small : p.amplitude ≤ (u:ℝ))
    (hσ : 0 ≤ σ) (gain : σ ≤ physicalFeedbackMargin r)
    {price : ℝ≥0} (lim : ε ≤ (price:ℝ)) {m : ℕ}
    (enough : quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 ≤ d) :
    let site := reachedMixedPhysicalSite ag blocks center s hs g F smooth μ hm hu r sampling p windows
    ∀ (cost : NativeGridSeedCosts) (τ : ℝ) (chart : Room → idx)
      (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
      (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ),
      (∀ l, tsupport (part l) ⊆ (site.chart (chart l)).source) →
      (∀ l, (N l).support = site.chart (chart l) '' tsupport (part l)) →
      (∀ l, (N l).stress = j) →
      (∀ l, FundedStableRoom site g j B (chart l) (N l)) →
      FundedMetricEscape j site r m cost chart part N g B τ price →
      FundedTailKernels j site r m d price cost chart part N g B τ := by
  intro site cost τ chart part N src mapped stress stable escape
  refine escape.kernels_of_owner enough ?_
  intro l D₀ keep read a z hz live i hi iq
  obtain ⟨O,op,cover,_,jet⟩ := paid.room hs smooth hm hu sampling windows source dim ha low small
    (chart l) (N l) D₀ (stress l) (stable l) keep read
  have hit : site.chart (chart l) ((site.chart a).symm z) ∈ (N l).support := by
    rw [mapped l]
    exact ⟨_,live,rfl⟩
  have hb := (std.funded_tail_width (blocks:=blocks) exp).1
  obtain ⟨U,_,_,pull⟩ := fundedMetricOwnerPull_tail site g a (chart l) D₀ hb op cover jet z hz
    (src l live) (by rw [keep]; exact hit) ((stable l).1 hit)
  have strict := paid.jet std exp small hσ gain allow pull (Real.sqrt_nonneg _)
    le_rfl i hi iq z (Set.mem_singleton z)
  exact strict.le.trans lim

#print axioms FundedTailPaid.kernels

end FundedTailAggregate
end CriticalEmbedding.Convergence
end
