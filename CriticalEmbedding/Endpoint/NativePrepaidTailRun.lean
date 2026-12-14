import CriticalEmbedding.Endpoint.UniformFeedbackEndpoint

/-!
# Refining the future caps of an installed reference

The zeroth allowance fixes the physical entrance. Every tighter positive
tail then has its own reached states. Apply the same order reader and
reference estimates directly to those states, keeping the recorded prices
on the resulting series.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n a : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type*} [Fintype «ι»] [CompactSpace M] [T2Space M]

local notation "IM" => 𝓘(ℝ,E n)

@[reducible] private local instance (priority := 2500) tailRunRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- The reader and the first reference arrays are fixed before the new
tail and widths. The only test of the old caps is at the first slot.
The provider operates on the system with the new caps throughout. -/
theorem EndpointCorrectionOrderReader.prepaid_tail_series
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {c : «ι» → E n} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {F : M → E (criticalDim n)}
    {R : E (criticalDim n) →L[ℝ] E a} {cb db reserve : ℝ}
    {μ L α guard h price : ℝ} {hg : 0 < guard} {hp : 0 < h} {hsmall : h < 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial budget : ℕ → ℝ}
    (reader : EndpointCorrectionOrderReader A B orders c s hs g F μ L α h budget guard hg)
    (reference : EndpointReferenceTable A B c s F budget guard hg)
    (measured : InstalledReferenceRows A B.block c s F h (fun _ _ ↦ price) (fun _ _ ↦ price))
    (hessian : FeedbackReferenceTables A c s F h (B.block 0).ε (orders 0))
    (evaluator : WaveformPricedEvaluator A B g g R cb db reserve K fee)
    (within : guard ≤ reserve) (smooth : ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (margin : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      Reference.Draft.heightMargins (R ∘ F) (fun x y : M ↦ (riemannianEDist IM x y).toReal) cb db)
    (entered : BlockEntrance (PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s)
      0 (finiteExitCap A B initial guard hg) guard 0 (PhysicalIterationState.first h hp hsmall))
    (atZero : budget 0 = initial 0) (tail : ℕ → ℝ)
    (smaller : ∀ r, 0 < tail r ∧ tail r ≤ budget r) (zero : tail 0 = budget 0) :
    installedQuarticAmplitude A B tail guard hg = installedQuarticAmplitude A B initial guard hg ∧
    EndpointReferenceTable A B c s F tail guard hg ∧
    EndpointCorrectionOrderReader A B orders c s hs g F μ L α h tail guard hg ∧
    ∀ β : ℕ → ℝ, (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
      FiniteFeedbackPricedQuarticProvider A B orders g F μ c s hs K fee tail β
        guard hg h hp hsmall L α price →
      UniformFeedbackPhysicalSeries A B orders g F μ c s hs K fee tail β
        guard hg h hp hsmall L α price := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  have mono := finiteExitCap_mono A B tail budget guard hg (fun r ↦ (smaller r).2)
  have refTail : EndpointReferenceTable A B c s F tail guard hg := by
    intro r a w ha cap
    exact reference r a w ha (cap.trans (mono (r+1)))
  have readTail : EndpointCorrectionOrderReader A B orders c s hs g F μ L α h tail guard hg := by
    intro r p std amp cap
    exact reader r p std amp (cap.trans (mono r))
  have sameEntry : BlockEntrance (PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s)
      0 (finiteExitCap A B tail guard hg) guard 0 (PhysicalIterationState.first h hp hsmall) := by
    refine ⟨entered.1,entered.2.1,entered.2.2.1,?_,entered.2.2.2.2⟩
    rw [finiteExitCap_congr_at A B tail initial guard hg 0 (zero.trans atZero)]
    exact entered.2.2.2.1
  refine ⟨installedQuarticAmplitude_initial_congr A B tail initial guard hg (zero.trans atZero),
    refTail,readTail,?_⟩
  intro β nonnegative fine provide
  have weights : ReachablePricedQuarticWeights A c s hs B.block g F ((s : ℝ)*μ) K fee β
      (finiteExitCap A B tail guard hg) guard (PhysicalIterationState.first h hp hsmall) := by
    intro r p reached standard entry low
    have amplitude : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=A) (B:=B)
      (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=F) (μ:=μ) (ρ:=guard) (hρ:=hg)
      (h:=h) (hp:=hp) (hsmall:=hsmall) (analytic:=tail) (β:=β)
      (record:=ExecutedQuarticWeights A c s hs B.block g F ((s : ℝ)*μ) K fee β) (r:=r) (p:=p) reached
    exact provide r p reached standard entry low (readTail r p standard amplitude entry low.le)
      (refTail.at_amplitude (r:=r) (p:=p) measured amplitude entry)
      (firstBlockFeedbackHessianAt_of_table hessian r p amplitude)
  have recorded := evaluator guard hg within tail β (fun r ↦ (smaller r).1) nonnegative fine
    F smooth c s hs μ hμ hμ₁ h hp hsmall sameEntry margin weights
  obtain ⟨H,W,paid,moves,witness⟩ := RecordedWeightResult.packetSeries A c s hs B.block g F recorded
  refine ⟨H,W,?_,moves,witness⟩
  intro j
  have amplitude := attained_weight_amplitude_le_initial (A:=A) (B:=B) (c:=c) (s:=s) (hs:=hs)
    (g:=g) (Fstar:=F) (σ:=(s : ℝ)*μ) (ρ:=guard) (h:=h) (hp:=hp) (hsmall:=hsmall)
    (β:=β) (cap:=finiteExitCap A B tail guard hg) H j
  exact ⟨readTail.on_run (β:=β) (hp:=hp) (hsmall:=hsmall) H j,
    refTail.full_on_weight_run (hs:=hs) (g:=g) (σ:=(s : ℝ)*μ) (β:=β)
      (hp:=hp) (hsmall:=hsmall) measured H j,
    firstBlockFeedbackHessianAt_of_table hessian _ _ amplitude,paid j⟩

#print axioms EndpointCorrectionOrderReader.prepaid_tail_series

end CriticalEmbedding.Endpoint
