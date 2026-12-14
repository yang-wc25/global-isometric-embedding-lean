import CriticalEmbedding.Convergence.PhysicalTransferDecay
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorBounds
import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint

/-!
# Demand of the actual smoothed pair after an executed edge

The current physical edge supplies decay of the incoming normalized
deficit on the complete cutoff supports. The original first convolution
then buys any fixed number of derivatives at every width up to its own
smoothing width. Its finite price and allowance precede all installations.
-/

noncomputable section
open Set Function Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance executedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance executedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Form" => ChartForm (CriticalEmbedding.E n)

private theorem executed_gain_width {B C P b d T : ℝ} (hb : 0 < b) (hd : 0 < d)
    (fit : d ≤ b) (hT : 0 ≤ T) (hB : 0 ≤ B) (hp : P ≤ C) (k : ℕ)
    (bound : T ≤ P * (B * (b⁻¹)^k)) : d^k * T ≤ C*B := by
  calc
    _ ≤ b^k * (P * (B * (b⁻¹)^k)) :=
      mul_le_mul (pow_le_pow_left₀ hd.le fit k) bound hT (pow_nonneg hb.le k)
    _ = P*B := by
      rw [← mul_assoc P,mul_left_comm (b^k) (P*B),← mul_pow,mul_inv_cancel₀ hb.ne',one_pow,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp hB

/-- Material observation prices and a fixed kernel buy the jets of the
tensor component of the smoothed pair from zeroth-order source bounds. -/
theorem Smoothing.BufferedScalarAtlas.exists_pair_demand_price
    (ag : BufferedScalarAtlas idx n M) (m N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (_cut : ∀ i w, |ag.cutoff i w| ≤ 1),
    ∀ (c : idx → CriticalEmbedding.E n) (s : Pos), (s:ℝ) ≤ 1 →
    ∀ b : ℝ, 0 < b → b ≤ 1 → 2*b ≤ ag.radius →
    ∀ (W : M → CriticalEmbedding.E (criticalDim n)), ContMDiff IM IY ∞ W →
    ∀ T : SymmetricTensorSection (I:=IM) (M:=M),
      ContMDiff IM ((IM).prod 𝓘(ℝ,Form)) ∞
        (fun x ↦ TotalSpace.mk' Form x (continuousTensorSection T.val x)) →
    ∀ B : ℝ, 0 ≤ B →
    (∀ i, ∀ w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius,
      ‖chartTensorField (ag.nativeCharts c s i) T.val w‖ ≤ B) →
    let pair := smoothedCorrectionPair m b ag.part (ag.nativeCharts c s) (ag.nativeCutoffs c s) W T
    ∀ d : Pos, (d:ℝ) ≤ b → ∀ i, ForcingJet N d (ag.nativeCharts c s i).target
      (ag.observationSet c s i) (chartTensorField (ag.nativeCharts c s i) pair.2.val) (C*B) := by
  classical
  obtain ⟨P,J,hP,hJ₁,prices⟩ := ag.exists_native_observation_prices (N+1)
  have hJ := zero_le_one.trans hJ₁
  let K := smoothingKernel n m
  let cost (k : ℕ) := tensorAtlasGainCost k (Fintype.card idx) P J (kernelJetBudget volume K k)
  have kernel (k : ℕ) : 0 ≤ kernelJetBudget volume K k :=
    Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
  have nonneg (k : ℕ) : 0 ≤ cost k := tensorAtlasGainCost_nonneg k _ hP hJ (kernel k)
  let C := (∑ k ∈ Finset.range (N+1), cost k) + 1
  have pos : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun k _ ↦ nonneg k)) zero_lt_one
  refine ⟨C,pos,?_⟩
  intro cut c s hs b hb hb1 buffer W hW T smooth B hB values pair d fit i
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have regular := (smoothedCorrectionPair_spec m b atlas.part atlas.chart atlas.maximal
    atlas.subordinate atlas.cutoff (fun a ↦ (atlas.regular a).1) (fun a ↦ (atlas.regular a).2.1)
    (fun a ↦ (atlas.regular a).2.2) W hW T smooth).2.2.2
  have whole := chartTensorField_contDiffOn (atlas.chart i) (atlas.maximal i) pair.2.val regular
  refine ⟨whole,whole.of_le (by simp),mul_nonneg pos.le hB,?_⟩
  intro k hk z hz
  have active := prices c s hs i z hz
  have target : z ∈ (atlas.chart i).target := (atlas.regular i).2.2 hz
  have paid : cost k ≤ C :=
    (Finset.single_le_sum (s:=Finset.range (N+1)) (f:=cost)
      (fun j _ ↦ nonneg j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_right zero_le_one)
  apply executed_gain_width hb d.property fit (norm_nonneg _) hB paid
  rw [chartTensorField_eq_maximalCoordinates]
  have hK := smoothingKernel_spec n m
  obtain ⟨inner,outer,_,_,_,center,_,segment⟩ :=
    atlasTaylorWindow_spec atlas.part atlas.chart atlas.cutoff atlas.radius_pos
      (fun a ↦ (atlas.regular a).2.2) atlas.plateau
  have unit (a : idx) (x : CriticalEmbedding.E n) : |atlas.cutoff a x| ≤ 1 :=
    cut a ((nativeCoordinateHomeomorph (c a) s).symm x)
  exact maximalChartTensorSmoothing_high_gain atlas.part atlas.chart atlas.maximal atlas.subordinate
    atlas.cutoff (fun a ↦ (atlas.regular a).1) (fun a ↦ (atlas.regular a).2.2) unit
    (atlas.chart i) (atlas.maximal i) target k (Fintype.card idx) hP hJ (Finset.card_le_univ _)
    (fun a ha j hj ↦ (active a ha).1 j (by omega))
    (fun a ha j hj hj' ↦ (active a ha).2 j hj (by omega))
    _ _ inner outer
    (fun a ha ↦ center a _ ((atlas.part.mem_fintsupport_iff _ a).mp ha))
    volume hK.1 hK.2.1 hb hb1
    (fun a _ x hx y hy ↦ by
      simpa only [one_smul] using segment K hK.2.2.1 b hb buffer a x hx y hy 1 ⟨zero_le_one,le_rfl⟩)
    (continuousTensorSection T.val) smooth hB
    (fun a _ w hw ↦ by
      rw [← chartTensorField_eq_maximalCoordinates]
      exact values a w hw)

def executedDemandEntry (ag : BufferedScalarAtlas idx n M) (r N : ℕ) (ε : Pos) : Pos :=
  let price := ag.exists_pair_demand_price (Checks.outputGrade (blockExponent r)) N
  ⟨fixedSourceThreshold price.choose (3/416) (ε:ℝ),
    (fixedSourceThreshold_spec price.choose_spec.1.le (by norm_num : (0:ℝ)<3/416) ε.2).1⟩

-- Keep the atlas-dependent choice out of the scalar rearrangement.
private theorem executed_demand_power {C h ε : ℝ} (cost : 0 ≤ C)
    (tol : 0 < ε) (hp : 0 < h)
    (small : h ≤ fixedSourceThreshold C (3/416) ε) :
    C*h^(1/26:ℝ) ≤ ε*h^(1/32:ℝ) := by
  have gate := fixedSourceThreshold_spec cost (by norm_num : (0:ℝ) < 3/416) tol
  have saved := gate.2.2 h 1 hp small zero_lt_one le_rfl 1 le_rfl C cost le_rfl
  rw [one_mul,pow_one,mul_comm _ C] at saved
  rw [show (1/26:ℝ) = 3/416 + 1/32 by norm_num,Real.rpow_add hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right saved (Real.rpow_nonneg hp.le _)

theorem executedDemandEntry_spec (ag : BufferedScalarAtlas idx n M) (r N : ℕ)
    (ε : Pos) {h : ℝ} (hp : 0 < h) (small : h ≤ (executedDemandEntry ag r N ε:ℝ)) :
    (ag.exists_pair_demand_price (Checks.outputGrade (blockExponent r)) N).choose *
      h^(1/26:ℝ) ≤ (ε:ℝ)*h^(1/32:ℝ) := by
  let price := ag.exists_pair_demand_price (Checks.outputGrade (blockExponent r)) N
  exact executed_demand_power (C:=price.choose) (ε:=(ε:ℝ)) price.choose_spec.1.le ε.2 hp small

variable [T2Space M] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget β : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0} {t r : ℕ} {κ : Type*} [DecidableEq κ]

/-- Price the elected kernel and output order before even the predecessor
input is known. A repeat or an advance can supply the incoming edge. -/
theorem PhysicalFiniteStep.executed_demand_through_buffer
    {prev p : PhysicalIterationState (n:=n) (M:=M)}
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block t)
        (blocks.block (t+1)).grade (ag.nativeCharts c s i) z)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hβ₀ : 0 ≤ β t) (hβ : 2 * β t ≤ blockExponent t/4096)
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
      (finiteExitCap ag blocks budget guard hg) guard t prev p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (N : ℕ) (ε : Pos) (small : p.amplitude ≤ (executedDemandEntry ag r N ε:ℝ)) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
    ∀ d : Pos, (d:ℝ) ≤ p.width*p.amplitude^(blocks.block r).ε →
    ∀ i, ForcingJet N d (site.chart i).target (site.obs i)
      (chartTensorField (site.chart i) site.demand.val) ((ε:ℝ)*p.amplitude^(1/32:ℝ)) := by
  intro site d fit i
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let σ := (s:ℝ)*μ
  let Fn := installedPosition Fstar p.position σ
  let Din := originalTransferDemand g Fn σ p.amplitude
  let w := p.width * p.amplitude^(blocks.block r).ε
  have hm : (blocks.block t).grade ≤ (blocks.block (t+1)).grade := by
    rw [(prices t).1,(prices (t+1)).1]
    exact physicalOutputGrade_mono t
  have entrance := (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg t).trans
    (physicalUniformThreshold_native ag blocks.block budget guard hg c s hs t).1
  have raw (a : idx) (z : CriticalEmbedding.E n)
      (hz : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) a ag.radius) :
      ‖chartTensorField (ag.nativeCharts c s a) Din.val z‖ ≤ p.amplitude^(1/26:ℝ) := by
    have hit := ag.native_window_subset_cutoff c s hs a (subset_closure hz)
    have zeroth := step.original_decay smooth (mul_pos s.property hμ).ne' (prices t).2.1
      hβ₀ hβ hm entrance a z hit (observe a z hit) 0 (Nat.zero_le _)
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using zeroth
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r))
    p.width_pos p.width_le_one
  have current : ContMDiff IM IY ∞ Fn :=
    smooth.add (contMDiff_const_rescale p.position p.smooth σ)
  have regular := incoming_tensor_total_contMDiff g Fn current p.positive.ne' Din
    (originalTransferDemand_spec g Fn σ p.amplitude p.positive)
  let price := ag.exists_pair_demand_price (Checks.outputGrade (blockExponent r)) N
  have gain := price.choose_spec.2 cut c s hs w width.1 width.2.1 width.2.2 p.position p.smooth
    Din regular (p.amplitude^(1/26:ℝ)) (Real.rpow_nonneg p.positive.le _) raw d fit i
  have same : site.demand = (smoothedCorrectionPair (Checks.outputGrade (blockExponent r))
      w atlas.part atlas.chart atlas.cutoff p.position Din).2 := by
    exact congrArg (fun m ↦ (smoothedCorrectionPair m w atlas.part atlas.chart atlas.cutoff
      p.position Din).2) (prices r).1
  rw [same]
  exact gain.increase (executedDemandEntry_spec ag r N ε p.positive small)

/-- The observer's enlarged width fits the true smoothing width on either
kind of incoming edge. Only the exponent update is needed at the new
level, even when its next-grade standard class has not yet been read. -/
theorem PhysicalFiniteStep.executed_observer_width
    {prev p : PhysicalIterationState (n:=n) (M:=M)}
    {σ : ℝ} {cap : ℕ → ℝ}
    (heps : (blocks.block r).ε = blockExponent r/2048)
    (hβ : 2 * β t ≤ blockExponent t/4096) (whereAt : r = t ∨ r = t+1)
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β cap guard t prev p)
    (P : PhysicalFeedbackParameters n r) :
    p.amplitude^(blockExponent r/2 - P.β - P.η) ≤
      p.width*p.amplitude^(blocks.block r).ε := by
  have inherited : p.incomingExponent ≤ blockExponent r * ((64/129)*(1+1/4096)) :=
    step.exponent.trans_le (previousExponentBound whereAt hβ)
  have nonneg : 0 ≤ 2*(n:ℝ)*P.β :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) P.beta_pos.le
  have price := P.determinant_loss
  unfold physicalFeedbackMargin at price
  rw [PhysicalIterationState.width,← Real.rpow_add p.positive,heps]
  exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    (by linarith only [inherited,nonneg,price,P.fine_width,blockExponent_pos r])

/-- Both actual bands are priced by one finite choice. -/
theorem PhysicalFiniteStep.executed_demand_at_bands
    {prev p : PhysicalIterationState (n:=n) (M:=M)}
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block t)
        (blocks.block (t+1)).grade (ag.nativeCharts c s i) z)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hβ₀ : 0 ≤ β t) (hβ : 2 * β t ≤ blockExponent t/4096)
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
      (finiteExitCap ag blocks budget guard hg) guard t prev p)
    (whereAt : r = t ∨ r = t+1)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (N : ℕ) (ε : Pos) (small : p.amplitude ≤ (executedDemandEntry ag r N ε:ℝ)) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
    ∀ x, (x = blockExponent r ∨ x = blockExponent r + 2*P.β) →
    let d : Pos :=
      ⟨Real.sqrt (p.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
    ∀ i, ForcingJet N d (site.chart i).target (site.obs i)
      (chartTensorField (site.chart i) site.demand.val) ((ε:ℝ)*p.amplitude^(1/32:ℝ)) := by
  intro site x label d i
  have fit : (d:ℝ) ≤ p.width*p.amplitude^(blocks.block r).ε := by
    refine le_trans ?_ (step.executed_observer_width (prices r).2.1 hβ whereAt P)
    change Real.sqrt (p.amplitude^x) ≤ _
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul p.positive.le]
    apply Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    rcases label with h | h <;> rw [h] <;> linarith only [P.beta_pos,P.eta_pos]
  exact step.executed_demand_through_buffer cut prices observe smooth hμ hμ₁ hβ₀ hβ
    entry P windows N ε small d fit i

end CriticalEmbedding.Convergence
