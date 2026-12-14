import CriticalEmbedding.Feedback.FirstInstallationAccuracy
import CriticalEmbedding.Feedback.MeasuredInitialExecution
import CriticalEmbedding.Endpoint.NativeFirstGridBudget
import CriticalEmbedding.Endpoint.ImmersedWeightEndpoint

/-!
# Choosing the original installation tolerance before the graph

The outer amplitude belongs to the grid used by the first execution.
The fine request changes only the zeroth slot, and is used only to
obtain the physical graph. Its raw table pays the actual entrance,
the full high-order history and every normalized initial demand row.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance installationAccuracyFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance installationAccuracyFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

/-- The metric threshold is chosen before the blocks or requests.
Only the zeroth request is reduced to meet it and the actual exit cap. -/
theorem measured_first_allowance (g : Reference.Draft.Metric n M)
    (ag : BufferedScalarAtlas idx n M) :
    ∃ metricCap : ℝ, 0 < metricCap ∧ WeightMetricAllowance g ag metricCap ∧
    ∀ (blocks : PhysicalTransferBlocks ag) (request : ℕ → ℝ), (∀ i, 0 < request i) →
      ∃ input : ℕ → ℝ, (∀ i, 0 < input i) ∧ (∀ i, input i ≤ request i) ∧
        (∀ i, 0 < i → input i = request i) ∧ input 0 ≤ metricCap ∧
        input 0 ≤ measuredExitCap ag blocks 0 := by
  obtain ⟨metricCap,pos,_,metric,_⟩ := exists_prepaid_weight_geometry g ag
  refine ⟨metricCap,pos,metric,?_⟩
  intro blocks request live
  let input := fun i : ℕ ↦ if i = 0 then
    min (request i) (min metricCap (measuredExitCap ag blocks 0)) else request i
  have kept (i : ℕ) (hi : 0 < i) : input i = request i := if_neg hi.ne'
  have head : input 0 = min (request 0) (min metricCap (measuredExitCap ag blocks 0)) := if_pos rfl
  refine ⟨input,?_,?_,kept,head.le.trans ((min_le_right _ _).trans (min_le_left _ _)),
    head.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  · intro i
    cases i with
    | zero => exact (lt_min (live 0) (lt_min pos (measuredExitCap_pos ag blocks 0))).trans_le head.ge
    | succ j => exact (live (j+1)).trans_le (kept (j+1) (Nat.succ_pos _)).ge
  · intro i
    cases i with
    | zero => exact head.le.trans (min_le_left _ _)
    | succ j => exact (kept (j+1) (Nat.succ_pos _)).le

/-- One fine purchase pays all the original rows up to the order
actually returned. In particular no derivatives of the position are
used as substitutes for derivatives of the metric residual. -/
theorem measured_installation_accuracy (ag : BufferedScalarAtlas idx n M)
    (blocks : PhysicalTransferBlocks ag) (input common : ℕ → ℝ)
    (req : ∀ r, 0 < input r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) (ε : Pos) :
    let paid := nativeFirstGridBudget ag blocks input common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks input common req pos guard hg
    let target := (firstDemandPrice ag (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ)
    ∃ fine : ℕ → ℝ, (∀ r, 0 < fine r) ∧ (∀ r, fine r ≤ paid r) ∧
      (∀ r, 0 < r → fine r = paid r) ∧ fine 0 ≤ input 0 ∧
    let t := installedQuarticAmplitude ag blocks fine guard hg
    t ≤ h ∧ t ≤ target*h ∧
    ∀ (G : ℕ), (blocks.block 0).grade ≤ G →
    ∀ (g : Reference.Draft.Metric n M) (Fstar : M → CriticalEmbedding.E (criticalDim n)),
      ContMDiff IM IY ∞ Fstar →
    ∀ (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1) (μ : ℝ),
    let σ := (s:ℝ)*μ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    (∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ t) →
      BlockEntrance (PhysicalIterationStandard ag c s hs blocks.block g Fstar σ)
        PhysicalIterationState.amplitude (PhysicalIterationState.low ag c s) 0
        (finiteExitCap ag blocks paid guard hg) guard 0 start ∧
      (∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ h) ∧
      (∀ i, ∀ z ∈ ag.observationSet c s i,
        ‖chartHistoryTensor g σ Fstar (ag.nativeCharts c s i) z‖ ≤ target*h) ∧
      ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s i)
          (originalTransferDemand g Fstar σ h).val) z‖ ≤ min target (h^(33/32:ℝ)) := by
  intro paid h spec target
  have live (r : ℕ) : 0 < paid r :=
    (nativeFirstGridBudget_bounds ag blocks input common req pos guard hg r).1
  let demand := firstDemandPrice ag (blocks.block 1).grade ε ⟨h,spec.1⟩
  let price : Pos := ⟨min target (h^(33/32:ℝ)),
    lt_min demand.property (Real.rpow_pos_of_pos spec.1 _)⟩
  obtain ⟨fine,positive,below,kept,small,normalized⟩ :=
    first_installation_request ag blocks paid live guard hg price
  have head := (below 0).trans (nativeFirstGridBudget_bounds ag blocks input common req pos guard hg 0).2.1
  refine ⟨fine,positive,below,kept,head,?_⟩
  intro t
  have fineValue : t ≤ target*h :=
    (div_le_iff₀ spec.1).mp (normalized.trans (min_le_left _ _))
  refine ⟨small,fineValue,?_⟩
  intro G grade g Fstar smooth c s hs μ σ start jets
  have entrance := first_entrance_at_outer_accuracy (blocks:=blocks) (g:=g) (c:=c)
    (μ:=μ) hs smooth live hg small (fun i z hz k hk ↦ jets i z hz k (hk.trans grade))
  refine ⟨entrance.1,fun i z hz k hk ↦ (jets i z hz k hk).trans small,?_,?_⟩
  · intro i z hz
    have zero := jets i z hz 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at zero
    exact zero.trans fineValue
  · intro i z hz k hk
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    have measured := normalizedTransferDemand_jet_eq g Fstar σ smooth (atlas.chart i)
      (atlas.maximal i) z ((atlas.regular i).2.2 hz) k 1 spec.1
    rw [one_pow,one_mul,one_mul] at measured
    exact measured.le.trans ((div_le_div_of_nonneg_right (jets i z hz k hk) spec.1.le).trans normalized)

#print axioms measured_first_allowance
#print axioms measured_installation_accuracy
end CriticalEmbedding.Endpoint
end
