import CriticalEmbedding.Feedback.FirstAdvanceResidual
import CriticalEmbedding.Feedback.FirstDemandJets
import CriticalEmbedding.Feedback.RecordedPacketContinuation

/-!
# Execute the initial edge with a separate accuracy for the value

The installation supplies the ordinary unnormalized tensor table at
the elected grade. Only its value is tested at the finer accuracy used
to buy the packet. The four supplied prices, the assembled packet and
the first recorded displacement are all read on the same physical map.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance initialOrderFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance initialOrderFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]
  {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

/-- Exact value test in the units of the deposited history tensor.
The selected chart and installed map are identical in the two tests. -/
theorem measured_initial_demand_iff (smooth : ContMDiff IM IY ∞ Fstar)
    (σ : ℝ) (h : Pos) (allowance : ℝ) (i : idx) (z : CriticalEmbedding.E n)
    (hz : z ∈ ag.observationSet c s i) (hs : (s:ℝ) ≤ 1) :
    ‖chartTensorField (ag.nativeCharts c s i)
      (originalTransferDemand g Fstar σ (h:ℝ)).val z‖ ≤ allowance ↔
    ‖chartHistoryTensor g σ Fstar (ag.nativeCharts c s i) z‖ ≤ allowance*(h:ℝ) := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have ht : z ∈ (ag.nativeCharts c s i).target := (atlas.regular i).2.2 hz
  have scaled := normalizedTransferDemand_jet_eq g Fstar σ smooth (ag.nativeCharts c s i)
    (atlas.maximal i) z ht 0 1 h.2
  rw [pow_zero,one_mul,one_mul,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero] at scaled
  rw [scaled,div_le_iff₀ h.2]

/-- The initial table also pays the standard input on every Taylor
window. No independently assumed standard class is required. -/
theorem standard_first_of_installed_rows
    (smooth : ContMDiff IM IY ∞ Fstar) (σ : ℝ)
    (h : Pos) (small : (h:ℝ) < 1)
    {G : ℕ} (grade : (blocks.block 0).grade ≤ G)
    (rows : ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ (h:ℝ)) :
    PhysicalIterationStandard ag c s hs blocks.block g Fstar σ 0
      (PhysicalIterationState.first (h:ℝ) h.2 small) := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let start := PhysicalIterationState.first (n:=n) (M:=M) (h:ℝ) h.2 small
  constructor
  · change StandardPhysicalClass atlas (blocks.block 0) g Fstar (fun _ ↦ 0) σ (h:ℝ) start.width
    rw [show start.width = 1 from Real.rpow_zero (h:ℝ)]
    apply standardPhysicalClass_initial atlas (blocks.block 0) g Fstar smooth σ h.2
    intro i z hz k hk
    exact rows i z (ag.native_window_subset_cutoff c s hs i (subset_closure hz)) k (hk.trans grade)
  · change (0:ℝ) ≤ _
    exact mul_nonneg (blockExponent_pos 0).le (by norm_num)

/-- The component price used to build the packet need only cover its
second slot. The resulting edge already passes all the next-grade tests. -/
theorem first_execution_of_installed_rows
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (K L : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1))) (K r) (L r))
      (fun r ↦ quarticBlockVelocityPrice (K r)))
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (h : Pos) (small : (h:ℝ) < 1)
    (valid : ∀ r, 0 < budget r) (prepaid : budget 0 ≤ measuredExitCap ag blocks 0)
    (installed : (h:ℝ) ≤ installedQuarticAmplitude ag blocks
      (firstAdvanceBudget ag blocks budget guard hg) guard hg)
    (β : ℕ → ℝ) (positive : 0 ≤ β 0) (fine : 2*β 0 ≤ blockExponent 0/4096)
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block 0)
        (blocks.block 1).grade (ag.nativeCharts c s i) z)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    {G : ℕ} (high : (blocks.block 1).grade ≤ G)
    (rows : ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*μ) Fstar
        (ag.nativeCharts c s i)) z‖ ≤ (h:ℝ))
    (ε : Pos) (slot : (ε:ℝ) ≤ (L 0 1:ℝ))
    (value : ∀ i, ∀ z ∈ ag.observationSet c s i, ‖chartTensorField (ag.nativeCharts c s i)
      (originalTransferDemand g Fstar ((s:ℝ)*μ) (h:ℝ)).val z‖ ≤
        (firstDemandPrice ag (blocks.block 1).grade ε h:ℝ)) :
    let cap := finiteExitCap ag blocks (firstAdvanceBudget ag blocks budget guard hg) guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) (h:ℝ) h.2 small
    let sys := finiteExitSystem ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β cap guard
    let packets := ExecutedPacketFamily ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
    let records := ExecutedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) K L β
    ∃ (q : PhysicalIterationState (n:=n) (M:=M)) (W : Fin 4 → QuarticWeight n M),
      sys.raw 0 start q ∧
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0 (β 0) start (K 0) (L 0) W ∧
      PricedPacketFamily ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0 (β 0) start
        (QuarticPacketFamily.ofWeights W) ∧
      start.move q = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt start.amplitude) ∧
      passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) q ∧
      sys.Reached packets start 1 q ∧ sys.Reached records start 1 q := by
  intro cap start sys packets records
  let paid := firstAdvanceBudget ag blocks budget guard hg
  have initialGate : (h:ℝ) ≤ physicalUniformThreshold ag blocks.block cap guard hg 0 :=
    installed.trans (min_le_right _ _)
  have entry : (h:ℝ) ≤ cap 0 := initialGate.trans (min_le_left _ _)
  have grow : (blocks.block 0).grade ≤ (blocks.block 1).grade := by
    rw [(prices 0).1,(prices 1).1]
    exact physicalOutputGrade_mono 0
  have initial := standard_first_of_installed_rows (hs:=hs) (blocks:=blocks)
    smooth ((s:ℝ)*μ) h small (grow.trans high) rows
  have low : ‖start.low ag c s‖ < guard := by
    rw [show start.low ag c s = 0 from PhysicalIterationState.first_low ag c s _ _ _]
    exact ((dist_zero_left (0 : ag.JetSpace c s 0 3
      (CriticalEmbedding.E (criticalDim n)))).symm.trans (dist_self _)).trans_lt hg
  obtain ⟨parts,weight⟩ :=
    first_components_of_installed_demand (budget:=paid) (hg:=hg) (hs:=hs) (g:=g)
      cut prices smooth hμ hμ₁ h small entry (β 0) positive fine windows (blocks.block 1).grade
        le_rfl ε value (K 0) (L 0) slot
  have speed : quarticBlockVelocityPrice (K 0) ≤ (blocks.block 0).velocityPrice :=
    (prices 0).2.2.2.ge
  have comparison : quarticBlockComparisonPrice (blocks.block 1).grade (K 0) (L 0) ≤
      (blocks.block 0).comparisonPrice := by
    rw [(prices 1).1]
    exact (prices 0).2.2.1.ge
  have packet : PricedPacketFamily ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0 (β 0)
      start (QuarticPacketFamily.ofWeights parts.weights) :=
    PricedQuarticWeights.packet ag c s hs blocks.block g Fstar ((s:ℝ)*μ)
      (W:=parts.weights) weight speed comparison
  obtain ⟨q,step,move⟩ := exists_step_of_priced_quartic_weights ag c s hs blocks.block g Fstar
    ((s:ℝ)*μ) smooth (mul_pos s.2 hμ).ne' β cap guard K L 0 start positive fine
    grow speed comparison initial entry low (W:=parts.weights) weight
  have passed := first_advance_from_installed_rows (hρ:=hg) (analytic:=budget) (blocks:=blocks)
    (h:=(h:ℝ)) (hp:=h.2) (small:=small) prices smooth (mul_pos s.2 hμ).ne' cut valid prepaid
    positive fine observe step installed high rows
  have joined : packets 0 start q := ⟨_,packet,move⟩
  have actual : records 0 start q := ⟨_,weight,move⟩
  refine ⟨q,parts.weights,step,weight,packet,move,passed,?_,?_⟩
  · exact LocalCorrectionSystem.Reached.exit .initial step joined passed.1 passed.2.1
  · exact LocalCorrectionSystem.Reached.exit .initial step actual passed.1 passed.2.1

#print axioms measured_initial_demand_iff
#print axioms standard_first_of_installed_rows
#print axioms first_execution_of_installed_rows

end CriticalEmbedding.Convergence
end
