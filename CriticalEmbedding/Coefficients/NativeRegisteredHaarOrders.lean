import CriticalEmbedding.Coefficients.NativeRegisteredMetricVisits
import CriticalEmbedding.Coefficients.NativeRegisteredWindowCover
import CriticalEmbedding.Feedback.NativeHarmonicSampledNodeTests

/-!
# Buy the chart depths and the angular nodes from one election

The same order sequence fixes the angular degree, material depth and
protected first request. Shrinking the initial grid by every chart gate
before the metric installation keeps the chart payment available at the
actual measured failure, including at the first positive stage.
-/


noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1 SpatialGridPriceBook
section Execution

variable {«ι» J S V M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (u : Module.Basis J ℝ V) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) registeredRunFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The extra stage order pays for the observer. The original full source
order is retained independently of the shortened radial truncation. -/
def registeredHaarMaterial (n : ℕ) (orders : ℕ → SamplingOrders)
    (trunc₀ extra : ℕ → ℕ) : ℕ → ℕ :=
  nativeSampledMaterialOrder n orders trunc₀ (fun k ↦
    max (extra k) (quarticFeedbackOrder (samplingGrade k) (nativeGridFeedbackDepth n k)))

/-- This is the actual slope and positive-row table purchased at stage k. -/
def registeredHaarDepth (n : ℕ) (orders : ℕ → SamplingOrders)
    (trunc₀ extra : ℕ → ℕ) (k : ℕ) : ℕ :=
  max 1 (registeredHaarMaterial n orders trunc₀ extra k) + 513

theorem registered_haar_depth_spec (n : ℕ) (orders : ℕ → SamplingOrders)
    (trunc₀ extra : ℕ → ℕ) :
    let material := registeredHaarMaterial n orders trunc₀ extra
    let depth := registeredHaarDepth n orders trunc₀ extra
    depth 1 ≤ nativeProtectedOrder n (depth 1) ∧
    ∀ k, extra k ≤ material k ∧
      quarticFeedbackOrder (samplingGrade k) (nativeGridFeedbackDepth n k) ≤ material k ∧
      max 1 (material k) + 513 ≤ depth k := by
  intro material depth
  refine ⟨(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro k
  have both : max (extra k)
      (quarticFeedbackOrder (samplingGrade k) (nativeGridFeedbackDepth n k)) ≤ material k :=
    le_max_left _ _
  exact ⟨(le_max_left _ _).trans both, (le_max_right _ _).trans both, le_rfl⟩

def registeredHaarRequest (request entry : ℕ → Pos) (k : ℕ) : Pos :=
  ⟨min (request k : ℝ) (entry k : ℝ), lt_min (request k).property (entry k).property⟩

/-- Use the first packet already paid by the measured installation. Only
the late caps vary after that choice. The original transition, all rows,
and both failure alternatives use the same prices and observation. -/
theorem registered_run_at_haar_depth {Tag Test : Type*} [Fintype Tag] [Fintype Test]
    (collar : MaterialPhaseCollar A windows.window) (g : Draft.Metric n M)
    (plan : SpatialGridPriceBook) (B : PhysicalTransferBlocks A)
    (loss : ℕ → SamplingLosses Test) (menu : HistoryMenu Tag Test) (index : ℕ → ℕ)
    (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0) (gap : ℕ → Fin 3 → Pos)
    (L α guard : ℝ) (hg : 0 < guard) (metric : ℝ)
    (request entry : ℕ → Pos) (limit : ℝ)
    (paid common : ℕ → ℝ) (h : ℝ) (start : State)
    (F : M → Y) (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (c : «ι» → X) (hs : (s:ℝ) ≤ 1)
    (orders : ℕ → SamplingOrders) (trunc₀ extra : ℕ → ℕ)
    (chartPrice lowCost : ℝ) (slopeCost highCost : ℕ → ℕ → ℝ)
    (outcome : RegisteredMovingOutcome (q:=q) j β u A windows collar g plan B loss menu index
      packet owner gap L α guard hg metric
      (weightInitialAllowance (fun k ↦ min (registeredHaarRequest request entry k : ℝ) (common k)) limit)
      paid common h start F smooth s μ hμ unit c hs
      (nativeProtectedOrder n (registeredHaarDepth n orders trunc₀ extra 1))
      chartPrice lowCost slopeCost highCost) :
  let accepted := weightInitialAllowance
    (fun k ↦ min (registeredHaarRequest request entry k : ℝ) (common k)) limit
  let depth := registeredHaarDepth n orders trunc₀ extra
  let price := nativeInstalledReferencePrice g A
  let par := samplingAt (q:=q) j β u A windows plan
  let K := registeredMenuMove plan
  let fee := registeredMenuError plan
  let σ := (s:ℝ)*μ
  let width := fun r ↦ (par r).β
  let record := ExecutedQuarticWeights A c s hs B.block g F σ K fee width
  ∃ first : State, first.position = 0 ∧ first.amplitude = h^(65/32:ℝ) ∧
    PhysicalFiniteStep A c s hs B.block g F σ width
      (finiteExitCap A B paid guard hg) guard 0 start first ∧
    record 0 start first ∧
  ∃ W : Fin 4 → QuarticWeight n M,
    PricedQuarticWeights A c s hs B.block g F σ 0 (width 0) start (K 0) (fee 0) W ∧
    start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt start.amplitude) ∧
  ∀ (lateCap lateWidth : ℕ → ℝ) (_ : ∀ r, 2 ≤ r → 0 < lateCap r ∧ 0 < lateWidth r),
  FeedbackReferenceTables A c s F h (B.block 0).ε (allQuarticOrders B (nativeGridFeedbackDepth n) 0) ∧
  ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
    tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
    EndpointReferenceTable A B c s F tail guard hg ∧
    EndpointCorrectionOrderReader A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s hs
      g F μ L α h tail guard hg ∧
    (∀ r, 2 ≤ r → tail r ≤ lateCap r ∧
      tail r ≤ lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹)) ∧
  let clipped := fun r ↦ min (min (tail r) (common r)) h
  let cap := finiteExitCap A B clipped guard hg
  let «D» := finiteExitSystem A c s hs B.block g F σ width cap guard
  installedQuarticAmplitude A B tail guard hg = h ∧
  installedQuarticAmplitude A B clipped guard hg = h ∧ cap 0 = h ∧ cap 1 = h ∧
  (∀ k, finiteExitCap A B tail guard hg k ≤ accepted k ∧
    finiteExitCap A B tail guard hg k ≤ common k) ∧
  (∀ r p, «D».Reached record start r p → ‖p.low A c s‖ < guard/4) ∧
  ((∃ H : AttainedLocalRun «D» cap guard start, H.entry 1 = 1 ∧ H.state 1 = first ∧
      (∀ k, record (stageIndex H.entry k) (H.state k) (H.state (k+1))) ∧
      PrescribedMetricWitness g (installedQuarticSeries F H.state s μ)) ∨
    ∃ (r : ℕ) (p : State) (std : «D».standard r p) (small : p.amplitude ≤ common r),
      0 < r ∧ «D».Reached (prescribedFirstEdge record start first) start r p ∧
      «D».Reached record start r p ∧
      (finiteExitSystem A c s hs B.block g F σ width (finiteExitCap A B tail guard hg) guard).Reached
        record start r p ∧
      p.width ≤ p.amplitude ^ (blockExponent r / (65/32:ℝ)) ∧
      (2 ≤ r → p.amplitude ≤ lateCap r ∧ p.width ≤ lateWidth r ∧
        p.width * p.amplitude ^ (B.block r).ε ≤ lateWidth r) ∧
      p.amplitude ≤ h^(65/32 : ℝ) ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧
      p.amplitude ≤ finiteExitCap A B tail guard hg r ∧ p.amplitude ≤ accepted r ∧
      p.amplitude ≤ (request r : ℝ) ∧ p.amplitude ≤ (entry r : ℝ) ∧
      p.amplitude ≤ metric ∧ ‖p.low A c s‖ < guard ∧
      PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r
        (allQuarticOrders B (nativeGridFeedbackDepth n) r) p ∧
      RegisteredFrozenStage j A q c s hs g F μ (B.block r) r (depth r) p (par r) α
        chartPrice (slopeCost r (depth r)) lowCost (highCost r (depth r)) ∧
      QuarticFeedbackPassRows A B (nativeGridFeedbackDepth n) c s hs g F μ guard r p ∧
      IncomingReferenceRows A B.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p ∧
      FirstBlockFeedbackHessianAt A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s F r p ∧
      (¬ ∃ W, PricedQuarticWeights A c s hs B.block g F σ r (width r) p (K r) (fee r) W) ∧
      (¬ ∃ actual : FeedbackMaterialWindows A (ℕ ⊕ ℕ), Nonempty (FeedbackComponentWeights
        (reachedMixedPhysicalSite A B c s hs g F smooth μ hμ unit r (par r) p actual)
        (B.block (r+1)).grade (K r) (fee r))) ∧
      registeredSpatialReading (q:=q) j β u A windows plan B c s hs g F smooth μ hμ unit
        r p collar loss menu (index r) (packet r) (owner r) (gap r) ∧
      ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Tag),
        let base := registeredBookSite (q:=q) j β u A windows plan B c s hs g F
          smooth μ hμ unit r p
        registeredTaggedReceiver (q:=q) j β u plan r base phase wave
          (packet r) (owner r) (gap r) (loss r) (menu r (plan.quoteHistory r) (index r) tag)) := by
  intro accepted depth price par K fee σ width record
  obtain ⟨first,zero,amp,edge,recorded,W,priced,move,afterFirst⟩ := outcome
  refine ⟨first,zero,amp,edge,recorded,W,priced,move,?_⟩
  intro lateCap lateWidth quota
  obtain ⟨tables,tail,bounded,zeroAt,oneAt,head,next,reference,reader,limits,
    installed,same,cap₀,cap₁,allPaid,allLow,execution⟩ :=
    afterFirst depth (registered_haar_depth_spec n orders trunc₀ extra).1 lateCap lateWidth quota
  refine ⟨tables,tail,bounded,zeroAt,oneAt,head,next,reference,reader,limits,
    installed,same,cap₀,cap₁,allPaid,allLow,?_⟩
  rcases execution with attained | failed
  · exact Or.inl attained
  obtain ⟨r,p,std,small,strict,path,seen,originalPath,bound,narrow,advanced,initialAmp,
    atCap,entered,accepted₁,rest⟩ := failed
  have room : p.amplitude ≤ min (request r : ℝ) (entry r : ℝ) :=
    accepted₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  exact Or.inr ⟨r,p,std,small,strict,path,seen,originalPath,bound,narrow,advanced,initialAmp,
    atCap,entered,accepted₁,room.trans (min_le_left _ _),room.trans (min_le_right _ _),rest⟩

#print axioms registered_haar_depth_spec
#print axioms registered_run_at_haar_depth

end Execution

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
