import CriticalEmbedding.Feedback.QuotedMeasuredInstallation
import CriticalEmbedding.Feedback.MeasuredGridExecution
import CriticalEmbedding.Feedback.MeasuredInstallationAccuracy

/-!
# One quoted installation for the genuine first movement

The block family is fixed before the requested caps.  At that family the
installed tensor is paid twice: at its initial norm and at the smaller
normalised first-demand norm.  Neither the graph nor its scale depends on
the eventual choice of a legal return slope sequence.  The first movement
in MeasuredGridExecution is fixed before any contraction of the tail.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Reference
open Convergence Installation Correction.Phase1 Convergence.Smoothing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096


attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance quotedGridFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance quotedGridFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "Pos" => {x : ℝ // 0 < x}

/-- The original embedded graph pays the first demand on the actual
chosen blocks, with the *same* slope and all chart centers. -/
theorem QuotedMeasuredInstallation.execute
    {ag : BufferedScalarAtlas idx n M} {g : Reference.Draft.Metric n M}
    {seven : 7 ≤ n} {mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
    {cb db : ℝ} {shapeOrder : ℕ}
    (production : QuotedMeasuredInstallation ag g seven mark cb db shapeOrder)
    (cut : ∀ i z, |ag.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db) :
    ∃ (limit : ℝ) (alive : 0 < limit), limit ≤ 1/2 ∧ WeightMetricAllowance g ag limit ∧
    ∃ reserve : ℝ, 0 < reserve ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (orders : ℕ → ℕ),
    ∃ blocks : PhysicalTransferBlocks ag,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, CorrectionSourceObservation ag (blocks.block r)
        (max (orders r) (blocks.block (r+1)).grade)) ∧
    ∀ (wanted : ℕ → Pos) (common : ℕ → ℝ) (pos : ∀ r, 0 < common r),
    ∀ (ε : Pos), (ε:ℝ) ≤ (fee 0 1:ℝ) →
    let request := fun i ↦ min (min (wanted i:ℝ) limit) (measuredExitCap ag blocks i)
    let req := fun i ↦ lt_min (lt_min (wanted i).2 alive) (measuredExitCap_pos ag blocks i)
    let paid := nativeFirstGridBudget ag blocks request common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
    let target := (firstDemandPrice ag (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ)
    ∃ (fine : ℕ → ℝ) (finePos : ∀ i, 0 < fine i), (∀ i, fine i ≤ paid i) ∧
      (∀ i, 0 < i → fine i = paid i) ∧ fine 0 ≤ request 0 ∧
      weightInitialAllowance fine limit = fine ∧
    let t := installedQuarticAmplitude ag blocks fine guard hg
    t ≤ h ∧ t ≤ target*h ∧
    let G := max (shapeOrder+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
    ∀ slopeBound > (0:ℝ), ∃ (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1), μ ≤ slopeBound ∧
    ∀ bound > (0:ℝ), ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (s : Pos),
      (s:ℝ) ≤ bound ∧ (s:ℝ) ≤ 1 ∧
      EmbeddedMetricStart (g:=g) (h₇:=seven) (blocks:=blocks)
        (analytic:=weightInitialAllowance fine limit) (hα:=weightInitialAllowance_pos finePos alive)
        (guard:=guard) (hg:=hg) mark cb db Fstar s μ ∧
    let σ := (s:ℝ)*μ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ t) ∧
    (∀ (c : idx → CriticalEmbedding.E n) (hs : (s:ℝ) ≤ 1),
      BlockEntrance (PhysicalIterationStandard ag c s hs blocks.block g Fstar σ)
        PhysicalIterationState.amplitude (PhysicalIterationState.low ag c s) 0
        (finiteExitCap ag blocks paid guard hg) guard 0 start ∧
      ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s i)
          (originalTransferDemand g Fstar σ h).val) z‖ ≤ min target (h^(33/32:ℝ))) ∧
    ∀ β : ℕ → ℝ, (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
      MeasuredGridExecution g ag blocks K fee guard hg request common β req pos Fstar s μ := by
  obtain ⟨limit,alive,half,allowance,install⟩ := production
  obtain ⟨_,_,chooseHeight⟩ := exists_measured_grid_execution g ag cut
  obtain ⟨reserve,gain,_,_,budget⟩ :=
    chooseHeight (criticalHeightReadout n seven) (half_pos hcb) (half_pos hdb)
  refine ⟨limit,alive,half,allowance,reserve,gain,?_⟩
  intro guard hg inside K fee orders
  obtain ⟨blocks,prices,source,run⟩ := budget guard hg inside K fee orders
  refine ⟨blocks,prices,source,?_⟩
  intro wanted common pos ε funded request req paid h spec target
  obtain ⟨fine,finePos,below,kept,head,small,firstBound,accurate⟩ :=
    measured_installation_accuracy ag blocks request common req pos guard hg ε
  have same : weightInitialAllowance fine limit = fine := by
    funext i
    have under : paid i ≤ request i :=
      (nativeFirstGridBudget_bounds ag blocks request common req pos guard hg i).2.1
    have enough : request i ≤ limit := (min_le_left _ _).trans (min_le_right _ _)
    exact min_eq_left ((below i).trans (under.trans enough))
  refine ⟨fine,finePos,below,kept,head,same,?_⟩
  intro t
  refine ⟨small,firstBound,?_⟩
  intro G slopeBound live
  obtain ⟨μ,⟨hμ,unit⟩,cap,outputs⟩ := install blocks guard hg fine finePos same slopeBound live
  refine ⟨μ,hμ,unit,cap,?_⟩
  intro bound boundPos
  obtain ⟨Fstar,s,narrow,short,installed,jets⟩ := outputs bound boundPos
  refine ⟨Fstar,s,narrow,short,installed,?_⟩
  intro σ start
  have g₀ : (blocks.block 0).grade ≤ G :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have g₁ : (blocks.block 1).grade ≤ G :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have reads (c : idx → CriticalEmbedding.E n) (hs : (s:ℝ) ≤ 1) :=
    accurate G g₀ g Fstar installed.1 c s hs μ (jets c)
  refine ⟨jets,fun c hs ↦ ⟨(reads c hs).1,(reads c hs).2.2.2⟩,?_⟩
  intro β nonneg size
  exact run request common β req pos (min_le_right _ _) nonneg size G g₁ ε funded
    Fstar installed.1 s μ hμ unit
    (fun c ↦ ⟨short,(reads c short).2.1⟩)
    (fun c ↦ (reads c short).2.2.1) installed.2.2.1

#print axioms QuotedMeasuredInstallation.execute

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
