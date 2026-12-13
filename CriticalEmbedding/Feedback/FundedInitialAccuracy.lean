import CriticalEmbedding.Coefficients.NativeInstalledAnalyticTail
import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold
import CriticalEmbedding.Feedback.DemandTests

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedFirstDemand
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedFirstDemandFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedFirstDemandFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx M : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)

/-- The correction uses h. The installation may be ordered at the finer
accuracy below. No price, block or sampling choice is changed here. -/
def fundedInitialAccuracy (ag : BufferedScalarAtlas idx n M) (m : ℕ) (h : ℝ) : ℝ :=
  min h (h * (h^(9/8:ℝ) / fundedRawDemandPrice ag 0 m))

theorem fundedInitialAccuracy_pos (ag : BufferedScalarAtlas idx n M)
    (m : ℕ) {h : ℝ} (hp : 0 < h) : 0 < fundedInitialAccuracy ag m h :=
  lt_min hp (mul_pos hp (div_pos (Real.rpow_pos_of_pos hp _) (fundedRawDemandPrice_pos ag 0 m)))

theorem fundedInitialAccuracy_request (ag : BufferedScalarAtlas idx n M)
    (blocks : PhysicalTransferBlocks ag) {guard mc : ℝ} (hg : 0 < guard) (mcPos : 0 < mc)
    (m : ℕ) {h : ℝ} (hp : 0 < h) (request : ℕ → ℝ) (req : ∀ i, 0 < request i) :
    ∃ fine : ℕ → ℝ, (∀ i, 0 < fine i ∧ fine i ≤ request i) ∧
      (∀ i, 0 < i → fine i = request i) ∧
      installedQuarticAmplitude ag blocks (weightInitialAllowance fine mc) guard hg ≤
        fundedInitialAccuracy ag m h := by
  let fine := fun i : ℕ ↦ if i = 0 then min (request 0) (fundedInitialAccuracy ag m h) else request i
  have chosen (i : ℕ) : 0 < fine i ∧ fine i ≤ request i := by
    by_cases hi : i = 0
    · subst i
      exact ⟨lt_min (req 0) (fundedInitialAccuracy_pos ag m hp),min_le_left _ _⟩
    · simp only [fine,if_neg hi]
      exact ⟨req i,le_rfl⟩
  refine ⟨fine,chosen,fun i hi ↦ if_neg hi.ne',?_⟩
  have spec := installedQuarticAmplitude_spec ag blocks (weightInitialAllowance fine mc)
    (weightInitialAllowance_pos (fun i ↦ (chosen i).1) mcPos) guard hg
  have entry : installedQuarticAmplitude ag blocks (weightInitialAllowance fine mc) guard hg ≤ fine 0 :=
    spec.2.2.trans ((finiteExitCap_le_uniform ag blocks _ guard hg 0).trans
      ((min_le_left _ _).trans (min_le_left _ _)))
  exact entry.trans (min_le_right _ _)

/-- Lift the first entrance from its finer physical tables. The actual
first state still has zero position and its original width one. -/
theorem fundedInitialAccuracy_start
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    {μ guard h t : ℝ} (hg : 0 < guard) (hp : 0 < h) (small : h < 1)
    {initial : ℕ → ℝ} (entry : h ≤ finiteExitCap ag blocks initial guard hg 0)
    (m : ℕ) (fine : t ≤ fundedInitialAccuracy ag m h)
    (jets : ∀ i y, y ∈ ag.observationSet c s i → ∀ k ≤ (blocks.block 0).grade,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*μ) F (ag.nativeCharts c s i)) y‖ ≤ t) :
    BlockEntrance (PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low ag c s) 0
      (finiteExitCap ag blocks initial guard hg) guard 0 (PhysicalIterationState.first h hp small) := by
  refine ⟨?_,hp,small,entry,?_⟩
  · apply physicalIterationStandard_first ag c s hs blocks.block g F ((s:ℝ)*μ) smooth h hp small
    intro i y hy k hk
    have obs := ag.native_window_subset_cutoff c s hs i (subset_closure hy)
    exact (jets i y obs k hk).trans (fine.trans (min_le_left _ _))
  · rw [PhysicalIterationState.first_low]
    simp

/-- At the same installed F and same scale, the zeroth physical input
alone pays every demanded derivative of the smoothed tensor. This rules
out the first-stage failure even when the mask and sampling data are
chosen after the installation. -/
theorem fundedInitialAccuracy_quiet
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    {μ guard h t : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    (hp : 0 < h) (small : h < 1)
    {budget : ℕ → ℝ} (entry : h ≤ finiteExitCap ag blocks budget guard hg 0)
    (std : PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ) 0
      (PhysicalIterationState.first h hp small))
    (m : ℕ) (fine : t ≤ fundedInitialAccuracy ag m h)
    (zero : ∀ i y, y ∈ ag.observationSet c s i →
      ‖chartHistoryTensor g ((s:ℝ)*μ) F (ag.nativeCharts c s i) y‖ ≤ t)
    (P : PhysicalFeedbackParameters n 0) (windows : FeedbackMaterialWindows ag Key)
    (cost : NativeGridSeedCosts) (unit : 1 ≤ (cost.meanError 0:ℝ)) :
    FundedQuietDemand (reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ 0 P
      (PhysicalIterationState.first h hp small) windows) 0 m cost := by
  by_contra failure
  obtain ⟨i,y,hy,over⟩ := PhysicalIterationStandard.funded_raw_demand_witness
    (g:=g) (c:=c) (s:=s) (p:=PhysicalIterationState.first h hp small) (budget:=budget)
    ticket hs smooth hμ hμ₁ hg std entry P windows m cost failure
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let σ := (s:ℝ)*μ
  have obs := ag.native_window_subset_cutoff c s hs i (subset_closure hy)
  have exactInput : installedPosition F (0 : M → Y) σ = F := by
    simp only [installedPosition,smul_zero,add_zero]
  change ((cost.meanError 0:ℝ) * h^(9/8:ℝ)) / fundedRawDemandPrice ag 0 m <
    ‖chartTensorField (atlas.chart i) (originalTransferDemand g (installedPosition F 0 σ) σ h).val y‖ at over
  rw [exactInput] at over
  have measured := normalizedTransferDemand_jet_eq g F σ smooth (atlas.chart i)
    (atlas.maximal i) y ((atlas.regular i).2.2 obs) 0 1 hp
  rw [pow_zero,one_mul,one_mul,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero] at measured
  rw [measured] at over
  apply over.not_ge
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm _ h]
  refine ((zero i y obs).trans (fine.trans (min_le_right _ _))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) unit)
      (fundedRawDemandPrice_pos ag 0 m).le) hp.le

#print axioms fundedInitialAccuracy_request
#print axioms fundedInitialAccuracy_start
#print axioms fundedInitialAccuracy_quiet
end FundedFirstDemand
end CriticalEmbedding.Convergence
end
noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedInitialTail
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedInitialTailFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedInitialTailFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx M : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
open CriticalEmbedding.Reference Installation.TerminalMetricBudget
  Installation.TerminalMetricBudget.InstalledPacket
local notation "Scale" => {v : ℝ // 0 < v}

@[reducible] private local instance (priority := 2500) fundedInitialTailENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

private theorem fundedInitialAccuracy_hessian
    (A : BufferedScalarAtlas idx n M) (c : idx → X) (e : Scale)
    (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    {h ε : ℝ} (hunit : h ≤ 1) (hε : 0 ≤ ε) {N G : ℕ} (enough : N+1 ≤ G)
    (low : NativeReferenceSecondThird A c e (1/2) F)
    (positiveRows : ∀ i, ∀ y ∈ A.observationSet c e i, ∀ j : ℕ, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) e) y‖ ≤ 1/2) :
    FeedbackReferenceTables A c e F h ε N := by
  intro a w ha small hw hw1 i y hy j hj
  have unit : w*a^ε ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) hw1).trans
    (Real.rpow_le_one ha.le (small.trans hunit) hε)
  have factor : (w*a^ε)^(j-1) ≤ 1 := pow_le_one₀ (mul_nonneg hw.le (Real.rpow_nonneg ha.le _)) unit
  constructor
  · intro htwo
    rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet A c e F smooth i y hy (j+1) (by omega)]
    exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans (positiveRows i y hy j (by omega) (by omega))
  · change (w*a^ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ
        (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) e))) y‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    apply (mul_le_of_le_one_left (norm_nonneg _) factor).trans
    rcases lt_or_ge j 2 with smaller | _
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact (low i y hy).1
      · exact (low i y hy).2
    · exact positiveRows i y hy (j+1) (by omega) (by omega)

/-- A finer physical installation suffices for a quiet first return at
the original correction amplitude. Rebuy the tail at this amplitude
from the actual unweighted derivatives on the same installed map. -/
theorem fundedInitialAccuracy_schedule
    (ag : BufferedScalarAtlas idx n M) (cut : ∀ i w, |ag.cutoff i w| ≤ 1)
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) {cb db : ℝ}
    (hcb : 0 < cb) (hdb : 0 < db) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
    ∀ guard : ℝ, ∀ hg : 0 < guard, guard ≤ radius →
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag),
      ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice
        (Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) →
      (∀ r, CorrectionSourceObservation ag (blocks.block r)
        (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) →
    let depth := nativeGridFeedbackDepth n
    ∀ G : ℕ, allQuarticOrders blocks depth 0+1 ≤ G →
    ∃ cap : ℝ, 0 < cap ∧ WeightMetricAllowance g ag cap ∧
    ∀ initial : ℕ → ℝ, ∀ paid : ∀ i, 0 < initial i, initial 0 ≤ cap →
    let h := installedQuarticAmplitude ag blocks initial guard hg
    let spec := installedQuarticAmplitude_spec ag blocks initial paid guard hg
    ∀ (m : ℕ) (mc : ℝ), ∀ mcPos : 0 < mc, ∀ request : ℕ → ℝ, (∀ i, 0 < request i) →
    ∃ fine : ℕ → ℝ, ∃ req : ∀ i, 0 < fine i, (∀ i, fine i ≤ request i) ∧
      (∀ i, 0 < i → fine i = request i) ∧
    ∀ (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
      (s : Scale) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks)
        (analytic:=weightInitialAllowance fine mc) (hα:=weightInitialAllowance_pos req mcPos)
        (guard:=guard) (hg:=hg) height cb db F s μ →
      (∀ c, NativeReferenceSecondThird ag c s (1/2) F) →
      (∀ (c : idx → X) i, ∀ y ∈ ag.observationSet c s i, ∀ j : ℕ, 1 ≤ j → j ≤ G →
        ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((ag.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2) →
      (∃ I : FiniteInstallationTo g height (criticalHeightReadout n h₇) F (cb/2) (db/4), 2 ≤ I.K) ∧
      ∀ c : idx → X, ∃ hs : (s:ℝ) ≤ 1,
        (∀ (P : PhysicalFeedbackParameters n 0) (windows : FeedbackMaterialWindows ag Key)
          (cost : NativeGridSeedCosts), 1 ≤ (cost.meanError 0:ℝ) →
          FundedQuietDemand (reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ 0 P
            (PhysicalIterationState.first h spec.1 spec.2.1) windows) 0 m cost) ∧
        BlockEntrance (PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ))
          PhysicalIterationState.amplitude (PhysicalIterationState.low ag c s) 0
          (finiteExitCap ag blocks initial guard hg) guard 0 (PhysicalIterationState.first h spec.1 spec.2.1) ∧
        ∀ sampling : (r : ℕ) → PhysicalFeedbackParameters n r,
          UniformFeedbackPricedContinuation ag blocks (allQuarticOrders blocks depth)
            g F μ c s hs K fee initial (fun r ↦ (sampling r).β) paid guard hg L α := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩ := prepaid_installed_feedback_refinement ag cut g
  let reserve := (exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)
  refine ⟨L,α,min radius reserve.choose,hL,hα,lt_min hr reserve.choose_spec.1,
    (min_le_left _ _).trans one,?_⟩
  intro guard hg within K fee blocks ticket observations depth G enough
  have grow (r : ℕ) : (blocks.block r).grade ≤ (blocks.block (r+1)).grade := by
    rw [(ticket.prices r).1,(ticket.prices (r+1)).1]
    exact physicalOutputGrade_mono r
  have full : quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0) ≤ G :=
    (Nat.le_succ _).trans enough
  have first : (blocks.block 1).grade ≤ G := by
    unfold quarticFeedbackOrder at full
    omega
  obtain ⟨cap,positive,metric,tail⟩ := buy guard hg (within.trans (min_le_left _ _)) blocks
    grow observations G first
  refine ⟨cap,positive,metric,?_⟩
  intro initial paid eligible h spec m mc mcPos request req
  obtain ⟨fine,ok,later,small⟩ := fundedInitialAccuracy_request ag blocks hg mcPos m spec.1 request req
  refine ⟨fine,fun i ↦ (ok i).1,fun i ↦ (ok i).2,later,?_⟩
  intro F smooth s μ hμ hμ₁ installed low rows
  obtain ⟨_,_,margin,install,entrances⟩ := installed
  refine ⟨install,?_⟩
  intro c
  obtain ⟨hs,jets,_⟩ := entrances c
  have entered := fundedInitialAccuracy_start (g:=g) (μ:=μ) (initial:=initial) (c:=c) (s:=s)
    (blocks:=blocks) hs smooth hg spec.1 spec.2.1 spec.2.2 m small jets
  refine ⟨hs,?_,entered,?_⟩
  · refine fundedInitialAccuracy_quiet (g:=g) (c:=c) (s:=s) (budget:=initial) ticket hs smooth
      hμ hμ₁ hg spec.1 spec.2.1 spec.2.2 entered.1 m small ?_
    intro i y hy
    simpa only [norm_iteratedFDeriv_zero] using jets i y hy 0 (Nat.zero_le _)
  intro sampling
  have high (i : idx) (j : ℕ) (hj : 2 ≤ j) (hJ : j ≤ firstMeasuredFeedbackOrder blocks G 0)
      (y : X) (hy : y ∈ ag.observationSet c s i) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap ag c s F i)) y‖ ≤ 1/2 := by
    rw [firstMeasuredFeedbackOrder_full blocks full] at hJ
    rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet ag c s F smooth i y hy
      (j+1) (by omega)]
    exact rows c i y hy j (by omega) (hJ.trans full)
  have refinement := tail initial paid eligible F c s hs μ hμ hμ₁ smooth entered (low c) high
  have hessian := fundedInitialAccuracy_hessian ag c s F smooth spec.2.1.le
    (blocks.block 0).ε_pos.le enough (low c) (rows c)
  refine uniformFeedbackPricedContinuation_of_preparation ?_ hessian
  obtain ⟨budget,under,atZero,same,reference,order⟩ := refinement.at_quartic_order full
  have reader : EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth)
      c s hs g F μ L α h budget guard hg := order
  obtain ⟨rowPrice,nonneg,measured⟩ := exists_measured_installed_reference_rows ag blocks.block
    c s F smooth spec.1.le spec.2.1.le
  refine ⟨budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,?_⟩
  intro weights
  have sameEntry : BlockEntrance (PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low ag c s) 0
      (finiteExitCap ag blocks budget guard hg) guard 0 (PhysicalIterationState.first h spec.1 spec.2.1) := by
    refine ⟨entered.1,entered.2.1,entered.2.2.1,?_,entered.2.2.2.2⟩
    rw [finiteExitCap_congr_at ag blocks budget initial guard hg 0 atZero]
    exact entered.2.2.2.1
  have evaluator := reserve.choose_spec.2.2.2 K fee blocks ticket.prices
    (fun r c' e he i y hy ↦
      (observations r c' e he i y hy).lower_grade (by unfold quarticFeedbackOrder; omega))
  have recorded := evaluator guard hg (within.trans (min_le_right _ _)) budget
    (fun r ↦ (sampling r).β) (fun r ↦ (under r).1) (fun r ↦ (sampling r).beta_pos.le)
    (fun r ↦ (sampling r).fine_width) F smooth c s hs μ hμ hμ₁ h spec.1 spec.2.1 sameEntry margin weights
  obtain ⟨H,W,prices,moves,witness⟩ := RecordedWeightResult.packetSeries ag c s hs
    blocks.block g F recorded
  refine ⟨H,W,?_,moves,witness⟩
  intro r
  exact ⟨reader.on_run (β:=fun r ↦ (sampling r).β) (hp:=spec.1) (hsmall:=spec.2.1) H r,
    reference.full_on_weight_run (hs:=hs) (g:=g) (σ:=(s:ℝ)*μ)
      (β:=fun r ↦ (sampling r).β) (hp:=spec.1) (hsmall:=spec.2.1) measured H r,prices r⟩

#print axioms fundedInitialAccuracy_schedule

end FundedInitialTail
end CriticalEmbedding.Convergence
end
