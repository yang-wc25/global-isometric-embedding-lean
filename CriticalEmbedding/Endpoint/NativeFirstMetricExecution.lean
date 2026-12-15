import CriticalEmbedding.Feedback.FirstDemandExecution
import CriticalEmbedding.Feedback.FirstInstallationAccuracy
import CriticalEmbedding.Endpoint.NativeFirstGridBudget

/-!
# Execute the first edge from the original high metric readings

The first amplitude and both physical caps are fixed before the installed
map. A smaller installation request pays the convolution and the next
grade at that same amplitude. The high metric readings are the actual
chart history tensor on this installed map; position readings do not
replace them. The resulting four weights, physical edge and exit tests
all use the original block family and its four individual tariffs.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1
  Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance firstMetricFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup
    (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance firstMetricFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ
    (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- Normalize the actual high tensor on the same chart, without
discarding any of the orders purchased by the finite installation. -/
theorem native_metric_jets_at_outer_amplitude
    {A : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
    {s : Pos} (hs : (s:ℝ) ≤ 1) {g : Reference.Draft.Metric n M}
    {F : M → CriticalEmbedding.E (criticalDim n)} (smooth : ContMDiff IM IY ∞ F)
    {μ h t : ℝ} (positive : 0 < h) {G : ℕ}
    (measured : ∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*μ) F
        (A.nativeCharts c s i)) y‖ ≤ t) :
    ∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartTensorField (A.nativeCharts c s i)
        (originalTransferDemand g F ((s:ℝ)*μ) h).val) y‖ ≤ t/h := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  intro i y hy k hk
  have exactJet := normalizedTransferDemand_jet_eq g F ((s:ℝ)*μ) smooth
    (atlas.chart i) (atlas.maximal i) y ((atlas.regular i).2.2 hy) k 1 positive
  rw [one_pow,one_mul,one_mul] at exactJet
  exact exactJet.le.trans (div_le_div_of_nonneg_right (measured i y hy k hk) positive.le)

/-- Both tests are priced at the already fixed physical amplitude. -/
def nativeFirstMetricPrice (A : BufferedScalarAtlas idx n M) (N : ℕ) (ε h : Pos) : Pos :=
  ⟨min (firstDemandPrice A N ε h:ℝ) ((h:ℝ)^(33/32:ℝ)),
    lt_min (firstDemandPrice A N ε h).2 (Real.rpow_pos_of_pos h.2 _)⟩

/-- Execute using the high samples of the particular finer installation
already selected by the reference purchase. Its accuracy is not chosen
again, and the resulting record keeps the same four weights. -/
theorem native_first_metric_execution_of_samples
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard)
    (g : Reference.Draft.Metric n M) (cut : ∀ i y, |A.cutoff i y| ≤ 1)
    {comparison velocity : ℕ → ℝ≥0} (prices : QuarticBlockPrices B comparison velocity)
    (β : ℕ → ℝ) (nonneg : 0 ≤ β 0) (narrow : 2*β 0 ≤ blockExponent 0/4096)
    (geometry : MixedPriceGeometry A) (G : ℕ)
    (current : (B.block 0).grade ≤ G) (next : (B.block 1).grade ≤ G)
    (ε : Pos) (K fee : ℕ → Fin 4 → ℝ≥0)
    (second : (ε:ℝ) ≤ (fee 0 1:ℝ))
    (comparisonPaid : 4*(ε:ℝ) ≤ ((B.block 0).comparisonPrice:ℝ)) (t : ℝ) :
    let paid := nativeFirstGridBudget A B request common guard hg
    let h := installedQuarticAmplitude A B paid guard hg
    let spec := nativeFirstGridBudget_entrance A B request common req pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    let cap := finiteExitCap A B paid guard hg
    t ≤ h → t/h ≤ (nativeFirstMetricPrice A (B.block 1).grade ε ⟨h,spec.1⟩:ℝ) →
      ∀ (F : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ F)
        (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1)
        (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1),
      (∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*μ) F
          (A.nativeCharts c s i)) y‖ ≤ t) →
      ∃ q : State,
        PhysicalFiniteStep A c s hs B.block g F ((s:ℝ)*μ) β cap guard 0 start q ∧
        ExecutedQuarticWeights A c s hs B.block g F ((s:ℝ)*μ) K fee β 0 start q ∧
        q.position = 0 ∧ q.amplitude = h^(65/32:ℝ) ∧
        physicalIterationResidual A c s hs B.block g F ((s:ℝ)*μ) 0 q ≤ 1 ∧
        physicalIterationPlacement A c s hs B.block 0 q ≤ 1 ∧
        q.amplitude ≤ cap 1 ∧
        PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) 1 q := by
  intro paid h spec start cap closer ratio F smooth c s hs μ hμ unit measured
  have paidPos (r : ℕ) : 0 < paid r :=
    (nativeFirstGridBudget_bounds A B request common req pos guard hg r).1
  let amount : Pos := ⟨h,spec.1⟩
  have normalized := native_metric_jets_at_outer_amplitude
    (A:=A) (c:=c) (g:=g) (μ:=μ) hs smooth spec.1 measured
  have input := first_entrance_at_outer_accuracy (atlas:=A) (blocks:=B) (g:=g)
    (c:=c) (s:=s) (μ:=μ) (initial:=paid) hs smooth paidPos hg closer
      (fun i y hy k hk => measured i y hy k (hk.trans current))
  let windows : FeedbackMaterialWindows A (ℕ ⊕ ℕ) :=
    ⟨geometry,fun _ _ _ ↦ 0,fun _ _ ↦ 1⟩
  obtain ⟨q,step,actual,zero,amp,passed,standard,_,_⟩ :=
    first_execution_of_installed_demand (ag:=A) (blocks:=B)
      (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=F) (μ:=μ) (guard:=guard) (hg:=hg)
      (budget:=fun r ↦ min (request r) (common r))
      cut prices smooth hμ unit amount spec.2.1 (fun r ↦ lt_min (req r) (pos r)) rfl
      β nonneg narrow windows G next ε
      (fun i y hy k hk => (normalized i y hy k hk).trans ratio)
      K fee second comparisonPaid input.1.1
  obtain ⟨W,priced,_,move⟩ := actual
  exact ⟨q,step,⟨W,priced,move⟩,zero,amp,passed.1,passed.2.1,passed.2.2,standard⟩

/-- Buy a finer accuracy before selecting the map. Its real high metric
rows construct the first recorded edge and both exit tests. No initial
four-weight record or successful exit is assumed. -/
theorem native_first_metric_execution_request
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard)
    (g : Reference.Draft.Metric n M) (cut : ∀ i y, |A.cutoff i y| ≤ 1)
    {comparison velocity : ℕ → ℝ≥0} (prices : QuarticBlockPrices B comparison velocity)
    (β : ℕ → ℝ) (nonneg : 0 ≤ β 0) (narrow : 2*β 0 ≤ blockExponent 0/4096)
    (geometry : MixedPriceGeometry A) (G : ℕ)
    (current : (B.block 0).grade ≤ G) (next : (B.block 1).grade ≤ G)
    (ε : Pos) (K fee : ℕ → Fin 4 → ℝ≥0)
    (second : (ε:ℝ) ≤ (fee 0 1:ℝ))
    (comparisonPaid : 4*(ε:ℝ) ≤ ((B.block 0).comparisonPrice:ℝ)) :
    let paid := nativeFirstGridBudget A B request common guard hg
    let h := installedQuarticAmplitude A B paid guard hg
    let spec := nativeFirstGridBudget_entrance A B request common req pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    let cap := finiteExitCap A B paid guard hg
    ∃ (fine : ℕ → ℝ) (finePos : ∀ r, 0 < fine r),
      (∀ r, fine r ≤ paid r) ∧ (∀ r, 0 < r → fine r = paid r) ∧
      let t := installedQuarticAmplitude A B fine guard hg
      t ≤ h ∧
      ∀ (F : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ F)
        (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1)
        (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1),
      (∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*μ) F
          (A.nativeCharts c s i)) y‖ ≤ t) →
      ∃ q : State,
        PhysicalFiniteStep A c s hs B.block g F ((s:ℝ)*μ) β cap guard 0 start q ∧
        ExecutedQuarticWeights A c s hs B.block g F ((s:ℝ)*μ) K fee β 0 start q ∧
        q.position = 0 ∧ q.amplitude = h^(65/32:ℝ) ∧
        physicalIterationResidual A c s hs B.block g F ((s:ℝ)*μ) 0 q ≤ 1 ∧
        physicalIterationPlacement A c s hs B.block 0 q ≤ 1 ∧
        q.amplitude ≤ cap 1 ∧
        PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) 1 q := by
  intro paid h spec start cap
  have paidPos (r : ℕ) : 0 < paid r :=
    (nativeFirstGridBudget_bounds A B request common req pos guard hg r).1
  let accuracy := nativeFirstMetricPrice A (B.block 1).grade ε ⟨h,spec.1⟩
  obtain ⟨fine,finePos,under,later,closer,ratio⟩ :=
    first_installation_request A B paid paidPos guard hg accuracy
  refine ⟨fine,finePos,under,later,closer,?_⟩
  exact native_first_metric_execution_of_samples A B request common req pos guard hg g cut
    prices β nonneg narrow geometry G current next ε K fee second comparisonPaid
    (installedQuarticAmplitude A B fine guard hg) closer ratio

#print axioms native_metric_jets_at_outer_amplitude
#print axioms native_first_metric_execution_of_samples
#print axioms native_first_metric_execution_request

end CriticalEmbedding.Endpoint
end
