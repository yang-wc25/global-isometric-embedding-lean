import CriticalEmbedding.Feedback.FundedSlopeSelection
import CriticalEmbedding.Feedback.FundedTailJets
import CriticalEmbedding.Feedback.FundedInverseFailure
import CriticalEmbedding.Convergence.PhysicalComparisonFirstArray
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Convergence.PhysicalNormalMeanSourcePrices

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section PurchasedTail
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M idx κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] [Fintype idx] [DecidableEq κ]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Pos" => {v : ℝ // 0 < v}

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → X} {s : Pos} {g : Reference.Draft.Metric n M} {F : M → Y}
  {μ L α guard : ℝ} {r Q : ℕ} {u t : Pos}

def fundedTailCut (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (r Q : ℕ) (c : idx → X) (s : Pos) (F : M → Y) (L : ℝ)
    {guard : ℝ} (hg : 0 < guard) (t : ℝ) : Pos := by
  classical
  exact if data : (s:ℝ) ≤ 1 ∧ ContMDiff IM IY ∞ F ∧ 0 < t then
    let first := fundedTailReferenceLimit ag c s data.1 F data.2.1 (blocks.block r) guard hg Q
    let second := fundedTailJetLimit r (max L 1) ⟨t,data.2.2⟩
    ⟨min (first:ℝ) (second:ℝ),lt_min first.2 second.2⟩
  else ⟨1,zero_lt_one⟩

/-- One scalar pays the quoted cost and the actual smoothing threshold. -/
def fundedTailBill (ag : BufferedScalarAtlas idx n M) (L : ℝ) {guard : ℝ} (hg : 0 < guard)
    (center : PhysicalTransferBlocks ag → (M → Y) → Pos → ℝ → idx → X)
    (order : SpatialGridPriceBook → PhysicalTransferBlocks ag → ℕ → ℕ)
    (cost : Endpoint.FundedTailCharge ag) : Endpoint.FundedTailCharge ag :=
  fun plan blocks r t F s μ rooms chart fullPrice ↦
    |cost plan blocks r t F s μ rooms chart fullPrice| +
      (fundedTailCut ag blocks r (order plan blocks r) (center blocks F s μ) s F L hg t:ℝ)⁻¹

def FundedTailPaid (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (r Q : ℕ) (c : idx → X) (s : Pos) (F : M → Y) (L : ℝ) {guard : ℝ} (hg : 0 < guard)
    (u t : Pos) (price σ ε : ℝ) : Prop :=
  (u:ℝ) ^ σ * |price| < ε ∧
  (u:ℝ) ≤ (fundedTailCut ag blocks r Q c s F L hg t:ℝ)

theorem fundedTailPaid_of_price (hg : 0 < guard) {price σ ε : ℝ}
    (small : (u:ℝ) ≤ (t:ℝ)) (unit : (t:ℝ) ≤ 1)
    (exp : (t:ℝ) ≤ σ) (tol : (t:ℝ) ≤ ε)
    (paid : (u:ℝ)^(t:ℝ) * (|price| + (fundedTailCut ag blocks r Q c s F L hg t:ℝ)⁻¹) < (t:ℝ)) :
    FundedTailPaid ag blocks r Q c s F L hg u t price σ ε := by
  let cut := fundedTailCut ag blocks r Q c s F L hg t
  have cost := funded_positive_tail_payment u.2 le_rfl small unit exp tol paid
  have cap := funded_positive_tail_payment u.2 le_rfl small unit unit unit paid
  rw [Real.rpow_one] at cap
  have h : (u:ℝ) * (cut:ℝ)⁻¹ < 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg price)) u.2.le).trans_lt cap
  rw [← div_eq_mul_inv,div_lt_one cut.2] at h
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr cut.2.le))
    (Real.rpow_nonneg u.2.le σ)).trans_lt cost,h.le⟩

/-- The charge buys both actual arrays at all orders up to Q. The same
cap pays every positive derivative on both sampled bands. -/
theorem FundedTailPaid.actual {hg : 0 < guard} {price σ ε : ℝ}
    (paid : FundedTailPaid ag blocks r Q c s F L hg u t price σ ε)
    (hs : (s:ℝ) ≤ 1) (smooth : ContMDiff IM IY ∞ F) (hm : 0 < μ) (hu : μ ≤ 1)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    {N : ℕ} {p : State} (std : PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ) r p)
    (exp : (blocks.block r).ε = blockExponent r/2048)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block g F μ L α guard r N p)
    (low : ‖p.low ag c s‖ ≤ guard) (small : p.amplitude ≤ (u:ℝ)) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hm hu r P p windows
    let b := fundedTailWidth p (blocks.block r)
    ∀ i : idx,
      let G := site.G ∘ ((site.chart i).symm : X → M)
      let U := (site.chart i).target
      let Z := site.obs i
      ForcingJet Q b U Z (fderiv ℝ G) (max L 1) ∧
      ForcingJet Q b U Z (fderiv ℝ (fderiv ℝ G)) (max L 1) ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ Real.sqrt (p.amplitude^(blockExponent r)) →
      ∀ k : ℕ, 1 ≤ k → k ≤ Q → ∀ x ∈ Z,
        d^k * ‖iteratedFDeriv ℝ k (fderiv ℝ G) x‖ ≤ (t:ℝ) ∧
        d^k * ‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ G)) x‖ ≤ (t:ℝ) := by
  have cap := small.trans paid.2
  unfold fundedTailCut at cap
  rw [dif_pos (show (s:ℝ) ≤ 1 ∧ ContMDiff IM IY ∞ F ∧ 0 < (t:ℝ) from ⟨hs,smooth,t.2⟩)] at cap
  have second : p.amplitude ≤ (fundedTailJetLimit r (max L 1) t:ℝ) :=
    cap.trans (min_le_right _ _)
  have jets := PhysicalCorrectionOrderAt.funded_tail_reference (blocks:=blocks) (c:=c) (s:=s)
    hs smooth hm hu hg P windows source low Q (cap.trans (min_le_left _ _))
  intro site b i G U Z
  obtain ⟨first,nextJet⟩ := jets i
  refine ⟨first,nextJet,?_⟩
  intro d hd db k hk kn x hx
  exact ⟨std.funded_tail_small (blocks:=blocks) exp first t second hd db k hk kn x hx,
    std.funded_tail_small (blocks:=blocks) exp nextJet t second hd db k hk kn x hx⟩

#print axioms fundedTailPaid_of_price
#print axioms FundedTailPaid.actual
end PurchasedTail
end CriticalEmbedding.Convergence
end
