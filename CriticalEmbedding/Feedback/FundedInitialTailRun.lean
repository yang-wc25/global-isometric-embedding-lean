import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedTailExecution
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {idx M : Type*} {n : ℕ} [Fintype idx]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
open CriticalEmbedding.Reference Installation.TerminalMetricBudget
  Installation.TerminalMetricBudget.InstalledPacket
local notation "Scale" => {v : ℝ // 0 < v}

@[reducible] private local instance (priority := 2500) fundedTailExecutionENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- After the installation and the choice of centers the whole positive
tail may be restricted again. The first amplitude, measured rows and
installed map stay fixed. The evaluator constructs a run on the new
system, so no relation between its reached states and the old ones is used. -/
theorem fundedInitialAccuracy_at_tail
    {κ : Type*} [DecidableEq κ] {ag : BufferedScalarAtlas idx n M}
    {blocks : PhysicalTransferBlocks ag} {g : Reference.Draft.Metric n M}
    (cut : ∀ i w, |ag.cutoff i w| ≤ 1) (h7 : 7 ≤ n)
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db)
    {guard : ℝ} {hg : 0 < guard}
    (within : guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
      (criticalHeightReadout n h7) (half_pos hcb) (half_pos hdb)).choose)
    {K fee : ℕ → Fin 4 → ℝ≥0}
    (ticket : ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice
      (Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    (observations : ∀ r, CorrectionSourceObservation ag (blocks.block r)
      (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r)))
    {c : idx → X} {s : Scale} {hs : (s:ℝ) ≤ 1} {F : M → Y}
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (margin : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      Reference.Draft.heightMargins (criticalHeightReadout n h7 ∘ F)
        (fun x y : M ↦ (riemannianEDist IM x y).toReal) (cb/2) (db/2))
    {initial : ℕ → ℝ} {paid : ∀ i, 0 < initial i} {L α : ℝ}
    (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    (ready : UniformFeedbackPricedContinuation ag blocks
      (allQuarticOrders blocks (nativeGridFeedbackDepth n)) g F μ c s hs K fee
      initial (fun r ↦ (sampling r).β) paid guard hg L α) :
    let h := installedQuarticAmplitude ag blocks initial guard hg
    let spec := installedQuarticAmplitude_spec ag blocks initial paid guard hg
    let depth := nativeGridFeedbackDepth n
    BlockEntrance (PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low ag c s) 0
      (finiteExitCap ag blocks initial guard hg) guard 0 (PhysicalIterationState.first h spec.1 spec.2.1) →
    ∃ (budget : ℕ → ℝ) (rowPrice : ℝ),
      (∀ r, 0 < budget r ∧ budget r ≤ initial r) ∧ budget 0 = initial 0 ∧
      installedQuarticAmplitude ag blocks budget guard hg = h ∧ 0 ≤ rowPrice ∧
      EndpointReferenceTable ag blocks c s F budget guard hg ∧
      InstalledReferenceRows ag blocks.block c s F h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
      EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs g F μ L α h budget guard hg ∧
      FeedbackReferenceTables ag c s F h (blocks.block 0).ε (allQuarticOrders blocks depth 0) ∧
      ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ budget r) → tail 0 = budget 0 →
        EndpointReferenceTable ag blocks c s F tail guard hg ∧
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs g F μ L α h tail guard hg ∧
        (ReachedFeedbackComponents (κ:=κ) ag blocks depth g F smooth μ hμ hμ₁ c s hs K fee tail
          sampling guard hg h spec.1 spec.2.1 L α rowPrice →
          UniformFeedbackPhysicalSeries ag blocks (allQuarticOrders blocks depth) g F μ c s hs K fee tail
            (fun r ↦ (sampling r).β) guard hg h spec.1 spec.2.1 L α rowPrice) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro h spec depth entered
  obtain ⟨budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,table,_⟩ := ready
  have hessian : FeedbackReferenceTables ag c s F h (blocks.block 0).ε
      (allQuarticOrders blocks depth 0) := by
    rw [← same]
    exact table
  refine ⟨budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,hessian,?_⟩
  intro tail smaller zero
  have mono := finiteExitCap_mono ag blocks tail budget guard hg (fun r ↦ (smaller r).2)
  have refTail : EndpointReferenceTable ag blocks c s F tail guard hg := by
    intro r a w ha cap
    exact reference r a w ha (cap.trans (mono (r+1)))
  have readTail : EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth)
      c s hs g F μ L α h tail guard hg := by
    intro r p std amp cap
    exact reader r p std amp (cap.trans (mono r))
  refine ⟨refTail,readTail,?_⟩
  intro components
  have provide := finiteFeedbackPricedQuarticProvider_of_components
    (κ:=κ) (sampling:=sampling) components
  let β := fun r ↦ (sampling r).β
  have weights : ReachablePricedQuarticWeights ag c s hs blocks.block g F ((s:ℝ)*μ)
      K fee β (finiteExitCap ag blocks tail guard hg) guard (PhysicalIterationState.first h spec.1 spec.2.1) := by
    refine fun r p reached standard entry low ↦ ?_
    have amp := reached_weight_amplitude_le_initial (A:=ag) (B:=blocks)
      (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=F) (μ:=μ) (ρ:=guard) (hρ:=hg)
      (h:=h) (hp:=spec.1) (hsmall:=spec.2.1) (analytic:=tail) (β:=β)
      (record:=ExecutedQuarticWeights ag c s hs blocks.block g F ((s:ℝ)*μ) K fee β) (r:=r) (p:=p) reached
    exact provide r p reached standard entry low (readTail r p standard amp entry low.le)
      (refTail.at_amplitude (r:=r) (p:=p) measured amp entry)
      (firstBlockFeedbackHessianAt_of_table hessian r p amp)
  have sameEntry : BlockEntrance (PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low ag c s) 0
      (finiteExitCap ag blocks tail guard hg) guard 0 (PhysicalIterationState.first h spec.1 spec.2.1) := by
    refine ⟨entered.1,entered.2.1,entered.2.2.1,?_,entered.2.2.2.2⟩
    rw [finiteExitCap_congr_at ag blocks tail initial guard hg 0 (zero.trans atZero)]
    exact entered.2.2.2.1
  have evaluator := ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
    (criticalHeightReadout n h7) (half_pos hcb) (half_pos hdb)).choose_spec.2.2.2
    K fee blocks ticket.prices (fun r c' e he i y hy ↦
      (observations r c' e he i y hy).lower_grade (by unfold quarticFeedbackOrder; omega))
  have recorded := evaluator guard hg within tail β (fun r ↦ (smaller r).1)
    (fun r ↦ (sampling r).beta_pos.le) (fun r ↦ (sampling r).fine_width)
    F smooth c s hs μ hμ hμ₁ h spec.1 spec.2.1 sameEntry margin weights
  obtain ⟨H,W,prices,moves,witness⟩ := RecordedWeightResult.packetSeries ag c s hs blocks.block g F recorded
  refine ⟨H,W,?_,moves,witness⟩
  intro j
  have amp := attained_weight_amplitude_le_initial (A:=ag) (B:=blocks) (c:=c) (s:=s) (hs:=hs)
    (g:=g) (Fstar:=F) (σ:=(s:ℝ)*μ) (ρ:=guard) (h:=h) (hp:=spec.1) (hsmall:=spec.2.1)
    (β:=β) (cap:=finiteExitCap ag blocks tail guard hg) H j
  exact ⟨readTail.on_run (β:=β) (hp:=spec.1) (hsmall:=spec.2.1) H j,
    refTail.full_on_weight_run (hs:=hs) (g:=g) (σ:=(s:ℝ)*μ)
      (β:=β) (hp:=spec.1) (hsmall:=spec.2.1) measured H j,
    firstBlockFeedbackHessianAt_of_table hessian _ _ amp,prices j⟩

#print axioms fundedInitialAccuracy_at_tail

end FundedTailExecution
end CriticalEmbedding.Convergence
end
