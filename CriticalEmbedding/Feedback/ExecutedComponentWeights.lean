import CriticalEmbedding.Feedback.RecordedWeightJets
import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint

/-!
# Read the four component families of an executed record

The component data recovered from the local prices represent exactly the
original four weights. Thus each forcing, including the fourth, is the
one used by that record. The incoming state and its successor are fixed
when recovering the movement identity.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M «ι» κ : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype «ι»] [DecidableEq κ]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Scale" => {s : ℝ // 0 < s}
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The chartwise prices for a fixed family can be assembled into full
component data. This recovers the chosen weights, including their mode
counts, both quadratures and wavelengths. -/
theorem FeedbackComponentWeights.of_weight_prices
    {site : MixedPhysicalSite κ «ι» n M} {m : ℕ} {K fee : Fin 4 → ℝ≥0}
    {W : Fin 4 → QuarticWeight n M}
    (paid : ∀ i b, ∀ z ∈ site.obs b, Nonempty (QuarticWeightPrices i
      ((QuarticPacketFamily.ofWeights W).forcing site.demand i) (W i) site.reference (site.chart b) z
      m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ (K i) (fee i))) :
    ∃ parts : FeedbackComponentWeights site m K fee, parts.weights = W := by
  classical
  have slope : site.σ ≠ 0 := mul_ne_zero site.scale.2.ne' site.slope_ne
  have width : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have purchase (i : Fin 4) := (W i).recorded_data (i:=i) (chart:=site.chart) (obs:=site.obs)
    (H:=(QuarticPacketFamily.ofWeights W).forcing site.demand i) (F:=site.reference)
    (m:=m) (t:=Real.sqrt site.amplitude) (σ:=site.σ) (h:=site.amplitude) (δ:=site.δ)
    (K:=(K i:ℝ)) (fee:=(fee i:ℝ)) slope width (paid i)
  choose data wavelength means modes movement comparison using purchase
  let fields := fun i ↦ QuarticWeight.fromComponents (data i).wavelength
    (W i).recordedMean (W i).recordedMode
  have same : fields = W := by
    funext i
    exact congrArg (fun wave : Fin (W i).count → ℝ ↦ QuarticWeight.fromComponents
      wave (W i).recordedMean (W i).recordedMode) (wavelength i)
  have ready (i : Fin 4) : (data i).MeanReady site.chart site.obs
      ((QuarticPacketFamily.ofWeights fields).forcing site.demand i) site.reference
        site.σ site.δ m (W i).recordedMean := by
    rw [same]
    exact means i
  let parts : FeedbackComponentWeights site m K fee := {
    count := fun i ↦ (W i).count
    data := data
    mean := fun i ↦ (W i).recordedMean
    modes := fun i ↦ (W i).recordedMode
    meanReady := ready
    modeReady := modes
    movement := movement
    comparison := comparison }
  exact ⟨parts,same⟩

variable [T2Space M]

/-- The data on the attained physical site recover a specified paid
weight family. The windows need no relation to the carriers chosen by
the local receipts since the recovered symbols are full variations. -/
theorem PricedQuarticWeights.feedback_components
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {c : «ι» → X}
    {s : Scale} {hs : (s:ℝ) ≤ 1} {g : Reference.Draft.Metric n M} {Fstar : M → Y}
    (smooth : ContMDiff IM IY ∞ Fstar) {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    {r : ℕ} (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows A κ)
    {K fee : Fin 4 → ℝ≥0} {p : State} {W : Fin 4 → QuarticWeight n M}
    (paid : PricedQuarticWeights A c s hs B.block g Fstar ((s:ℝ)*μ) r sampling.β p K fee W) :
    ∃ parts : FeedbackComponentWeights
      (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows)
      (B.block (r+1)).grade K fee, parts.weights = W := by
  apply FeedbackComponentWeights.of_weight_prices (W:=W)
  intro i b z hz
  exact paid i b z hz

/-- Recover component families producing the actual recorded increment.
Conversely, any such families certify the record at its original fees. -/
theorem executed_quartic_weights_iff_feedback_components
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {c : «ι» → X}
    {s : Scale} {hs : (s:ℝ) ≤ 1} {g : Reference.Draft.Metric n M} {Fstar : M → Y}
    (smooth : ContMDiff IM IY ∞ Fstar) {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i) (windows : FeedbackMaterialWindows A κ)
    {K fee : ℕ → Fin 4 → ℝ≥0} {r : ℕ} {p q : State} :
    ExecutedQuarticWeights A c s hs B.block g Fstar ((s:ℝ)*μ) K fee (fun i ↦ (sampling i).β) r p q ↔
      ∃ parts : FeedbackComponentWeights
        (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
        (B.block (r+1)).grade (K r) (fee r),
        p.move q = (QuarticPacketFamily.ofWeights parts.weights).displacement (Real.sqrt p.amplitude) := by
  constructor
  · rintro ⟨W,paid,move⟩
    obtain ⟨parts,same⟩ := PricedQuarticWeights.feedback_components (A:=A) (B:=B)
      (c:=c) (s:=s) (hs:=hs) (g:=g) (p:=p) smooth hμ hμ₁ (sampling r) windows paid
    exact ⟨parts,by rw [same]; exact move⟩
  · rintro ⟨parts,move⟩
    exact ⟨parts.weights,reached_priced_quartic_weights_of_components
      A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p (K r) (fee r) windows parts,move⟩

#print axioms FeedbackComponentWeights.of_weight_prices
#print axioms PricedQuarticWeights.feedback_components
#print axioms executed_quartic_weights_iff_feedback_components

end CriticalEmbedding.Endpoint
end
