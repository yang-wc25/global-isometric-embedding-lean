import CriticalEmbedding.Endpoint.UniformWaveform
import CriticalEmbedding.Endpoint.FeedbackHessianEndpoint

/-!
# The late-ratio installation and the recorded feedback series

The transfer family, its feedback orders and the first permitted
allowance are held before the strength of the terminal waveform.
The actual installation is read at one higher position order. This
pays the first reference Hessian through the selected feedback order.
The finite solver sees the source and reference rows on the reached
state and, on the first block, the actual reference Hessian there.
The resulting component fields are the terms of one physical series.
-/

noncomputable section
open Set Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1
open Installation.FiniteStageMetricBudget Installation.TerminalShapeBudget
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket

universe u v
variable {n aDim : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance ufeFirstNorm {n k : ℕ} : NormedAddCommGroup (E n →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ufeFirstSpace {n k : ℕ} : NormedSpace ℝ (E n →L[ℝ] E k) := inferInstance
private local instance ufeSecondNorm {n k : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ufeSecondSpace {n k : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E k) := inferInstance

@[reducible] private local instance (priority := 2500) ufeRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- Every point in the first block is read at its *actual* state width
and amplitude. The installed table is independent of the number of
returns to that block. -/
def FirstBlockFeedbackHessianAt (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (c : «ι» → X) (s : Scale) (Fstar : M → V) (r : ℕ) (p : State) : Prop :=
  r = 0 → ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ orders r,
    let width := p.width*p.amplitude^(B.block r).ε
    (2 ≤ k → width^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s Fstar j)) z‖ ≤ 1/2) ∧
    width^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
      (nativePosition (Fstar ∘ ((A.chart j).symm : X → M)) (c j) s)) z‖ ≤ 1/2

theorem firstBlockFeedbackHessianAt_of_table {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {c : «ι» → X} {s : Scale} {Fstar : M → V} {h : ℝ}
    (table : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (orders 0))
    (r : ℕ) (p : State) (small : p.amplitude ≤ h) :
    FirstBlockFeedbackHessianAt A B orders c s Fstar r p := by
  intro first
  subst r
  exact feedback_reference_on_state table p small

section Series
variable [CompactSpace M] [T2Space M]

/-- The outstanding finite problem is evaluated on a reached standard
state. On the first block both feedback tables belong to the same old
reference, at the same order and true source scale. -/
def FiniteFeedbackQuarticProvider (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic β : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let system := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
  ∀ r p, system.Reached record (PhysicalIterationState.first h hp hsmall) r p →
    system.standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (orders r) p →
    IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
    FirstBlockFeedbackHessianAt A B orders c s Fstar r p →
    ∃ fields, PhysicalQuarticComponentSolves A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) fields

/-- The reached operation returns four actual weights with their native prices
after reading the incoming source, reference rows, and first-block Hessian. -/
def FiniteFeedbackPricedQuarticProvider (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic β : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let system := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
  ∀ r p, system.Reached record (PhysicalIterationState.first h hp hsmall) r p →
    system.standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (orders r) p →
    IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
    FirstBlockFeedbackHessianAt A B orders c s Fstar r p →
    ∃ W, PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) W

/-- A component solve yields the prices of its four installed global weights. -/
theorem FiniteFeedbackQuarticProvider.priced {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic β : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (solve : FiniteFeedbackQuarticProvider A B orders g Fstar μ c s hs K fee analytic β ρ hρ h hp hsmall L α rowPrice) :
    FiniteFeedbackPricedQuarticProvider A B orders g Fstar μ c s hs K fee analytic β ρ hρ h hp hsmall L α rowPrice := by
  intro r p reached standard entry low source rows hessian
  obtain ⟨selected,components⟩ := solve r p reached standard entry low source rows hessian
  exact SuccessiveQuarticWeightSolvers.exists_weights
    (physicalIndividualQuarticSolves_of_components A c s hs B.block g Fstar ((s : ℝ)*μ) r (β r) p
      (K r) (fee r) components)

/-- Supply the extra Hessian on the reached state to the finite
component solver. The cap bound here is inherited from the reached
chain starting at the installed first amplitude. -/
theorem feedback_component_solves_of_first_hessian {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic β : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (reference : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (orders 0))
    (solve : FiniteFeedbackQuarticProvider A B orders g Fstar μ c s hs K fee analytic β ρ hρ h hp hsmall L α rowPrice) :
    FeedbackSourceComponentSolves A B orders g Fstar μ c s hs K fee analytic β ρ hρ h hp hsmall L α rowPrice := by
  intro r p reached standard entry low source rows
  have amplitude : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=A) (B:=B)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=ρ) (hρ:=hρ)
    (h:=h) (hp:=hp) (hsmall:=hsmall) (analytic:=analytic) (β:=β)
    (record:=ExecutedQuarticWeights A c s hs B.block g Fstar ((s : ℝ)*μ) K fee β) (r:=r) (p:=p) reached
  exact solve r p reached standard entry low source rows
    (firstBlockFeedbackHessianAt_of_table reference r p amplitude)

/-- An actual sequence of recorded component fields. The last clause
identifies the single map in the critical Euclidean space on which
smoothness, topology, differential injectivity and the original
metric are all certified. -/
def UniformFeedbackPhysicalSeries (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic β : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let system := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  ∃ (H : AttainedLocalRun system cap ρ (PhysicalIterationState.first h hp hsmall))
    (fields : ℕ → Fin 4 → QuarticWeight n M),
    (∀ j, let r := stageIndex H.entry j
      PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (orders r) (H.state j) ∧
      IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r (H.state j) ∧
      FirstBlockFeedbackHessianAt A B orders c s Fstar r (H.state j) ∧
      PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) (H.state j) (K r) (fee r) (fields j)) ∧
    (∀ j, (H.state j).move (H.state (j+1)) =
      (QuarticPacketFamily.ofWeights (fields j)).displacement (Real.sqrt (H.state j).amplitude)) ∧
    PrescribedMetricWitness g (fun x ↦ Fstar x + ∑' j, σ •
      (QuarticPacketFamily.ofWeights (fields j)).displacement (Real.sqrt (H.state j).amplitude) x)

private theorem uniformFeedbackPhysicalSeries_of_source {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic β : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (table : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (orders 0))
    (series : FeedbackExecutedSourceSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h hp hsmall L α rowPrice) :
    UniformFeedbackPhysicalSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h hp hsmall L α rowPrice := by
  obtain ⟨H,fields,stages,moves,witness⟩ := series
  refine ⟨H,fields,?_,moves,witness⟩
  intro j
  obtain ⟨source,rows,weights⟩ := stages j
  have amplitude := attained_weight_amplitude_le_initial (A:=A) (B:=B) (c:=c) (s:=s) (hs:=hs)
    (g:=g) (Fstar:=Fstar) (σ:=(s : ℝ)*μ) (ρ:=ρ) (h:=h) (hp:=hp) (hsmall:=hsmall)
    (β:=β) (cap:=finiteExitCap A B analytic ρ hρ) H j
  exact ⟨source,rows,firstBlockFeedbackHessianAt_of_table table _ _ amplitude,weights⟩

/-- Choose one future analytic cap and the measured price on this
installation. Only its own finite component provider is required by
the execution clause. Its feedback reference is available before and
after restricting the later caps. -/
def UniformFeedbackContinuation (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (L α : ℝ) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ),
    (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧ analytic 0 = initial 0 ∧
    installedQuarticAmplitude A B analytic ρ hρ = h ∧ 0 ≤ rowPrice ∧
    EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
    InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
    EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ ∧
    FeedbackReferenceTables A c s Fstar (installedQuarticAmplitude A B analytic ρ hρ) (B.block 0).ε (orders 0) ∧
    (FiniteFeedbackQuarticProvider A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice →
      UniformFeedbackPhysicalSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice)

/-- The continuation consumes the priced weights on the reached state and
returns their physical series, with the same attained tail and source. -/
def UniformFeedbackPricedContinuation (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (L α : ℝ) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ),
    (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧ analytic 0 = initial 0 ∧
    installedQuarticAmplitude A B analytic ρ hρ = h ∧ 0 ≤ rowPrice ∧
    EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
    InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
    EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ ∧
    FeedbackReferenceTables A c s Fstar (installedQuarticAmplitude A B analytic ρ hρ) (B.block 0).ε (orders 0) ∧
    (FiniteFeedbackPricedQuarticProvider A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice →
      UniformFeedbackPhysicalSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice)

/-- The component-solver interface runs on the same analytic tail as the
priced continuation and retains its reader and measured tables. -/
theorem UniformFeedbackPricedContinuation.components {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (receipt : UniformFeedbackPricedContinuation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α) :
    UniformFeedbackContinuation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α := by
  unfold UniformFeedbackContinuation
  intro h seed
  obtain ⟨analytic,rowPrice,prices,atZero,same,nonnegative,reference,measured,reader,hessian,run⟩ := receipt
  exact ⟨analytic,rowPrice,prices,atZero,same,nonnegative,reference,measured,reader,hessian,
    fun solve ↦ run (FiniteFeedbackQuarticProvider.priced solve)⟩

theorem uniformFeedbackContinuation_of_preparation {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (prepared : FeedbackSourcePreparation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α)
    (table : FeedbackReferenceTables A c s Fstar (installedQuarticAmplitude A B initial ρ hρ)
      (B.block 0).ε (orders 0)) :
    UniformFeedbackContinuation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α := by
  unfold UniformFeedbackContinuation
  intro h seed
  obtain ⟨analytic,rowPrice,prices,atZero,same,nonnegative,reference,measured,reader,run⟩ := prepared
  refine ⟨analytic,rowPrice,prices,atZero,same,nonnegative,reference,measured,reader,
    feedback_reference_preserved_at_initial same table,?_⟩
  intro solve
  exact uniformFeedbackPhysicalSeries_of_source table (run (feedback_component_solves_of_first_hessian table solve))

/-- Supply all three tables at the actual reached state and execute the
priced preparation on its own analytic cap and measured row price. -/
theorem uniformFeedbackPricedContinuation_of_preparation {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (prepared : FeedbackPricedSourcePreparation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α)
    (table : FeedbackReferenceTables A c s Fstar (installedQuarticAmplitude A B initial ρ hρ)
      (B.block 0).ε (orders 0)) :
    UniformFeedbackPricedContinuation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α := by
  unfold UniformFeedbackPricedContinuation
  intro h seed
  obtain ⟨analytic,rowPrice,prices,atZero,same,nonnegative,reference,measured,reader,run⟩ := prepared
  refine ⟨analytic,rowPrice,prices,atZero,same,nonnegative,reference,measured,reader,
    feedback_reference_preserved_at_initial same table,?_⟩
  intro provide
  apply uniformFeedbackPhysicalSeries_of_source table
  apply run
  intro r p reached standard entry low
  have amplitude : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=A) (B:=B)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=ρ) (hρ:=hρ)
    (h:=h) (hp:=seed.1) (hsmall:=seed.2.1) (analytic:=analytic) (β:=β)
    (record:=ExecutedQuarticWeights A c s hs B.block g Fstar ((s : ℝ)*μ) K fee β) (r:=r) (p:=p) reached
  exact provide r p reached standard entry low (reader r p standard amplitude entry low.le)
    (reference.at_amplitude (r:=r) (p:=p) measured amplitude entry)
    (firstBlockFeedbackHessianAt_of_table table r p amplitude)

/-- An available family of finite component solvers can be applied to
the *attained* tail. It receives the chosen analytic cap, measured row
price, held reference and order source before it is asked to solve a
single reached operation. The conclusion is the physical packet series
on that tail and records its equality at the initial amplitude. -/
theorem UniformFeedbackContinuation.execute {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (receipt : UniformFeedbackContinuation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α)
    (provide : ∀ (analytic : ℕ → ℝ) (rowPrice : ℝ),
      (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) → analytic 0 = initial 0 → 0 ≤ rowPrice →
      let h := installedQuarticAmplitude A B initial ρ hρ
      let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
      EndpointReferenceTable A B c s Fstar analytic ρ hρ →
      InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) →
      EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ →
      FeedbackReferenceTables A c s Fstar h (B.block 0).ε (orders 0) →
      FiniteFeedbackQuarticProvider A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
      analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧
      UniformFeedbackPhysicalSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice := by
  intro h seed
  obtain ⟨analytic,rowPrice,caps,atZero,same,priced,reference,measured,source,hessian,run⟩ := receipt
  have held : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (orders 0) := by
    dsimp only [h]
    rw [← same]
    exact hessian
  exact ⟨analytic,rowPrice,caps,atZero,same,run (provide analytic rowPrice caps atZero priced reference measured source held)⟩
/-- Run the installed continuation with the four weights returned after reading
the actual reached-state source, incoming rows, and first-block Hessian. -/
theorem UniformFeedbackPricedContinuation.execute {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (receipt : UniformFeedbackPricedContinuation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α)
    (provide : ∀ (analytic : ℕ → ℝ) (rowPrice : ℝ),
      (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) → analytic 0 = initial 0 → 0 ≤ rowPrice →
      let h := installedQuarticAmplitude A B initial ρ hρ
      let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
      EndpointReferenceTable A B c s Fstar analytic ρ hρ →
      InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) →
      EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ →
      FeedbackReferenceTables A c s Fstar h (B.block 0).ε (orders 0) →
      FiniteFeedbackPricedQuarticProvider A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
      analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧
      UniformFeedbackPhysicalSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice := by
  intro h seed
  obtain ⟨analytic,rowPrice,caps,atZero,same,priced,reference,measured,source,hessian,run⟩ := receipt
  have held : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (orders 0) := by
    dsimp only [h]
    rw [← same]
    exact hessian
  exact ⟨analytic,rowPrice,caps,atZero,same,run (provide analytic rowPrice caps atZero priced reference measured source held)⟩

end Series

section Waveform

variable [CompactSpace M] [T2Space M]
variable {Ord Res Ax Mode Site Reg Donor Copy Labels Harm Channel Leaves Pulses : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Labels] [Fintype Leaves] [Fintype Pulses]
variable {W : CriticalEmbedding.E n → Type*} [∀ x : CriticalEmbedding.E n, NormedAddCommGroup (W x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ (W x)] [∀ x : CriticalEmbedding.E n, CompleteSpace (W x)]
variable {T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) W}
  {base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site (CriticalEmbedding.E n)}
  {S : ∀ l, FourPartEntryMaterial (T l) (base l)}

/-- Consume the actual late-ratio entrance directly. The analytic
argument used for installation is the joint physical threshold from
the original request. Its attained amplitude is therefore the start
of the recorded correction sequence. -/
theorem uniformFeedbackContinuation_of_performed_waveform
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {g auxiliary : MetricData} {R : V →L[ℝ] E aDim} {cb db reserve L α firstCap ρ : ℝ} {hρ : 0 < ρ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW metricCap weightRad : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) LW αW weightRad)
    (within : ρ ≤ reserve) (hnear : ρ ≤ weightRad) (capped : ∀ r, initial r ≤ metricCap)
    (useSeries : WaveformRecordedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (quoteSource : FeedbackFiniteSourceQuote A B orders g L α firstCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ firstCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    {q m : ℕ} {C δ shapeTol gainPrice gainTol : ℝ}
    {hist : Labels → HistoryPrices} {shapeHist : Labels → ShapePrices}
    {p : Labels → TerminalBackground Ord X} {rFinal a err oldWidth : ℝ} {anchorFee : Labels → ℝ≥0}
    {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1} {F P : ℕ → M → V}
    {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    {capPos : ∀ r, 0 < finiteExitCap A B initial ρ hρ r}
    (performed : UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
      A B.block (finiteExitCap A B initial ρ hρ) ρ hρ capPos g auxiliary R cb db (orders 0+1) q m C δ
      shapeTol gainPrice gainTol hist shapeHist p rFinal a err oldWidth anchorFee c s hs F P «D» slope ∧
      PerformedWaveformSource A F P (m+1) (orders 0+1) s (a*rFinal) (installedQuarticAmplitude A B initial ρ hρ))
    (step : ∀ i < m+1, F (i+1) = F i + ((s : ℝ)*slope i) • P i) :
    UniformFeedbackContinuation A B orders g (F (m+1)) (a*rFinal) c s hs K fee initial β positive ρ hρ L α := by
  have prepared := feedback_source_of_uniform_waveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
    useSeries within quoteSource metric guard hnear positive capped firstSmall hβ₀ hβ
    (Nat.le_succ (orders 0)) performed
  obtain ⟨installed,source⟩ := performed
  have table := installed_feedback_reference_of_position_rows A B initial positive ρ hρ c s F P slope (m+1)
    (orders 0) step source.initial_smooth source.increment_smooth (a*rFinal) source.amplitude_pos
    source.amplitude_le_one source.initial_jets installed.2.2.1 installed.2.2.2.1
  exact uniformFeedbackContinuation_of_preparation prepared table

private theorem applied_steps_of_waveform_height {auxiliary : MetricData} {R : V →L[ℝ] E aDim}
    {F P : ℕ → M → V} {m : ℕ} {s : Scale} {slope : ℕ → ℝ} {μ cb db : ℝ}
    (height : WaveformInstalledHeight auxiliary R F P m s slope μ cb db) :
    ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i := by
  obtain ⟨I,_,_,differences,applied,_⟩ := height
  intro i hi
  have difference := applied i hi
  rw [differences] at difference
  exact (sub_eq_iff_eq_add.mp difference).trans (add_comm _ _)

/-- The same performed terminal map supplies the entrance, height margins,
position rows, and first-block Hessian for the priced series. -/
theorem uniformFeedbackPricedContinuation_of_performed_waveform
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {g auxiliary : MetricData} {R : V →L[ℝ] E aDim} {cb db reserve L α firstCap ρ : ℝ} {hρ : 0 < ρ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW metricCap weightRad : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) LW αW weightRad)
    (within : ρ ≤ reserve) (hnear : ρ ≤ weightRad) (capped : ∀ r, initial r ≤ metricCap)
    (useSeries : WaveformPricedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (quoteSource : FeedbackFiniteSourceQuote A B orders g L α firstCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ firstCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    {q m : ℕ} {C δ shapeTol gainPrice gainTol : ℝ}
    {hist : Labels → HistoryPrices} {shapeHist : Labels → ShapePrices}
    {p : Labels → TerminalBackground Ord X} {rFinal a err oldWidth : ℝ} {anchorFee : Labels → ℝ≥0}
    {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1} {F P : ℕ → M → V}
    {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    {capPos : ∀ r, 0 < finiteExitCap A B initial ρ hρ r}
    (performed : UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
      A B.block (finiteExitCap A B initial ρ hρ) ρ hρ capPos g auxiliary R cb db (orders 0+1) q m C δ
      shapeTol gainPrice gainTol hist shapeHist p rFinal a err oldWidth anchorFee c s hs F P «D» slope ∧
      PerformedWaveformSource A F P (m+1) (orders 0+1) s (a*rFinal) (installedQuarticAmplitude A B initial ρ hρ)) :
    UniformFeedbackPricedContinuation A B orders g (F (m+1)) (a*rFinal) c s hs K fee initial β positive ρ hρ L α := by
  have prepared := feedback_source_of_uniform_waveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
    (WaveformPricedEvaluator.recorded useSeries) within quoteSource metric guard hnear positive capped firstSmall hβ₀ hβ
    (Nat.le_succ (orders 0)) performed
  obtain ⟨installed,source⟩ := performed
  obtain ⟨terminal,height,low,rows,_⟩ := installed
  have step := applied_steps_of_waveform_height height
  have smooth := installed_maps_smooth F P (m+1) s slope source.initial_smooth source.increment_smooth
    step (m+1) le_rfl
  have entered := waveform_weight_entrance_of_terminal metric guard hnear positive capped (F (m+1)) smooth
    (a*rFinal) source.amplitude_pos source.amplitude_le_one c s hs capPos terminal low
  have paid := FeedbackSourcePreparation.with_reachable_prices prepared useSeries within hβ₀ hβ
    source.amplitude_pos source.amplitude_le_one smooth height entered
  have table := installed_feedback_reference_of_position_rows A B initial positive ρ hρ c s F P slope (m+1)
    (orders 0) step source.initial_smooth source.increment_smooth (a*rFinal) source.amplitude_pos
    source.amplitude_le_one source.initial_jets low rows
  exact uniformFeedbackPricedContinuation_of_preparation paid table

/-- Recover the continuation from separately supplied installation readings. -/
theorem uniformFeedbackContinuation_of_installed_waveform
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {g auxiliary : MetricData} {R : V →L[ℝ] E aDim} {cb db reserve L α firstCap ρ : ℝ} {hρ : 0 < ρ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW metricCap weightRad : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) LW αW weightRad)
    (within : ρ ≤ reserve) (hnear : ρ ≤ weightRad) (capped : ∀ r, initial r ≤ metricCap)
    (useSeries : WaveformRecordedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (quoteSource : FeedbackFiniteSourceQuote A B orders g L α firstCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ firstCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    {q m : ℕ} {C δ shapeTol gainPrice gainTol : ℝ}
    {hist : Labels → HistoryPrices} {shapeHist : Labels → ShapePrices}
    {p : Labels → TerminalBackground Ord X} {rFinal a err oldWidth : ℝ} {anchorFee : Labels → ℝ≥0}
    {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1} {F P : ℕ → M → V}
    {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    (capPos : ∀ r, 0 < finiteExitCap A B initial ρ hρ r)
    (installed : UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
      A B.block (finiteExitCap A B initial ρ hρ) ρ hρ capPos g auxiliary R cb db (orders 0+1) q m C δ
      shapeTol gainPrice gainTol hist shapeHist p rFinal a err oldWidth anchorFee c s hs F P «D» slope)
    (hμ : 0 < a*rFinal) (hμ₁ : a*rFinal ≤ 1)
    (raw : ContMDiff IM IV ∞ (F 0)) (smooth : ∀ i < m+1, ContMDiff IM IV ∞ (P i))
    (actualStep : ∀ i < m+1, F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (rawSource : NativeSourcePositiveJets A (F 0) (a*rFinal) (installedQuarticAmplitude A B initial ρ hρ)
      (orders 0+2) s) :
    UniformFeedbackContinuation A B orders g (F (m+1)) (a*rFinal) c s hs K fee initial β positive ρ hρ L α := by
  exact uniformFeedbackContinuation_of_performed_waveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
    metric guard within hnear capped useSeries quoteSource positive firstSmall hβ₀ hβ
    (capPos:=capPos) ⟨installed,hμ,hμ₁,raw,smooth,rawSource⟩ actualStep

private inductive FeedbackInstallationOutput where
  | components
  | priced
  | withSource
  | withSlopeJets

/-- Expose the reference price before choosing the physical amplitude. -/
private def FeedbackInstallationOutput.withSlopePrice (output : FeedbackInstallationOutput) (run : ℝ → Prop) : Prop :=
  match output with
  | .withSlopeJets => ∃ price : ℝ, 0 ≤ price ∧ run price
  | _ => run 0

private theorem FeedbackInstallationOutput.withSlopePrice_intro (output : FeedbackInstallationOutput)
    {run : ℝ → Prop} {price : ℝ} (nonnegative : 0 ≤ price)
    (use : ∀ fee, (output = .withSlopeJets → fee = price) → run fee) : output.withSlopePrice run := by
  cases output with
  | withSlopeJets => exact ⟨price,nonnegative,use price (fun _ ↦ rfl)⟩
  | components | priced | withSource => exact use 0 (by intro eq; cases eq)

/-- The family of admissible late physical operations. All ratios are
returned by the backward choice at the held price. The material maps
and the amplitude follow it. The finite solver is charged only after
the attained installation has supplied the reference and its source. -/
private def uniformFeedbackInstallationFor (output : FeedbackInstallationOutput) (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ) (R : V →L[ℝ] E aDim) (cb db L α : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (T : Labels → TerminalFourierData Reg Res Mode X W)
    (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ) : Prop :=
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let b := B.block
    let cap := finiteExitCap A B initial ρ hρ
    let capPositive := fun r ↦ (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl initial positive ρ hρ r).1
    let h := installedQuarticAmplitude A B initial ρ hρ
    let J := orders 0+1
    ∃ C : ℝ, 1 ≤ C ∧ gainPrice/C ≤ gainTol ∧
    ∀ (hist : Labels → HistoryPrices) (shapeHist : Labels → ShapePrices), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (pulse : Pulses → FinitePulseMaterial n) (other : ℝ), ∃ stagePrice : ℝ, 0 < stagePrice ∧ other ≤ stagePrice ∧
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ ∧
    let d := (h/4)/(((m : ℝ)+1)*(max 1 stagePrice)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ d*(tailRatio τ t i)^2) ∧
    let rFinal := totalRatio τ t
    0 < rFinal ∧ ∀ (p : Labels → TerminalBackground Ord X) (anchorFee : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    output.withSlopePrice fun jetPrice ↦
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ r₀ : Scale, (r₀ : ℝ) ≤ 1 →
    ∃ (width : Fin m → Scale) (s : Scale) (hs : (s : ℝ) ≤ 1),
      (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*rFinal ∧
      ∀ (hn : 7 ≤ n) (g' : MetricData) (b₀ : M → E (2*n+1)) (δgraph : ℝ)
        (f fRef u : M → E (2*n-1)) (debit : Debit) (Cs sprayAmplitude ηs : ℝ),
      PhysicalSpraySource hn g g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs →
      RealizedSprayNativeClass A g' debit fRef u (initialCriticalGraph hn δgraph u b₀) (a*rFinal) h (J+1) s →
      ∀ (c : «ι» → X) (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) (e : ℕ → ℝ≥0),
        F 0 = initialCriticalGraph hn δgraph u b₀ → (∀ i < m+1, slope i = a*fullTerminalRatio τ t i) →
        (∀ i < m+1, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ i < m+1, ContMDiff IM IV ∞ (P i)) →
        (∀ i < m+1, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
        (∀ x v w, (∑ i ∈ Finset.range (m+1), «D» i x v w) = debit x v w) →
        Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
        (e 0 : ℝ) ≤ d*rFinal^2 → (∀ i : Fin m, (e (i.val+1) : ℝ) ≤ stagePrice*((e i.val : ℝ)+t i+slope i.val)) →
        (∀ i : Fin m, ∀ j, ∀ z ∈ A.observationSet c s j,
          (∃ (l : Pulses) (oldWidth : Scale), (oldWidth : ℝ) = (r₀ : ℝ)*stagePrecedingRatio t i ∧
            Nonempty (FinitePulseChart (pulse l) J F «D» slope i.val (A.chart j) (c j) s (width i) oldWidth z
              (a/(r₀ : ℝ)) (e i.val))) ∨
          Nonempty (NativeStageMetricWindow (b 0).grade F «D» slope i.val (A.chart j) (c j) s (width i) z
            (other*((e i.val : ℝ)+t i+slope i.val))) ∧
          StrongPositionObservation strong J (F i.val) (F (i.val+1)) (slope i.val) (A.chart j) (c j) s z) →
        (∀ j, ∀ z ∈ A.observationSet c s j, ∃ l, Nonempty
          (AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) (T l) ((p l).install (base l) rFinal)
            (terminalMaterialWithBackground (S l) (p l) rFinal) (hist l) (shapeHist l)
            J q m C a (anchorFee l) (e m) ((r₀ : ℝ)*(∏ i, t i)) F «D» slope (A.chart j) (c j) z s)) →
        UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
          A b cap ρ hρ capPositive g auxiliary R cb db J q m C δ shapeTol gainPrice gainTol
          hist shapeHist p rFinal a (e m) ((r₀ : ℝ)*(∏ i, t i)) anchorFee c s hs F P «D» slope ∧
        (let continuation := UniformFeedbackPricedContinuation A B orders g (F (m+1)) (a*rFinal) c s hs
            K fee initial β positive ρ hρ L α
         match output with
         | .components => UniformFeedbackContinuation A B orders g (F (m+1)) (a*rFinal) c s hs
             K fee initial β positive ρ hρ L α
         | .priced => continuation
         | .withSource => (PerformedWaveformSource A F P (m+1) J s (a*rFinal) h ∧
             ContMDiff IM IV ∞ (F (m+1))) ∧ continuation
         | .withSlopeJets => ((PerformedWaveformSource A F P (m+1) J s (a*rFinal) h ∧
             ContMDiff IM IV ∞ (F (m+1))) ∧ continuation) ∧
             TerminalReferenceSlopeJets A c s (F (m+1)) (a*rFinal) J jetPrice)

/-- Late installations whose continuation accepts local component solves. -/
def UniformFeedbackInstallation (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ) (R : V →L[ℝ] E aDim) (cb db L α : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (T : Labels → TerminalFourierData Reg Res Mode X W)
    (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ) : Prop :=
  uniformFeedbackInstallationFor (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .components g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
    T base S q m shapeTol gainPrice gainTol

/-- Late installations whose continuation accepts the four priced weights on each reached state. -/
def UniformFeedbackPricedInstallation (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ) (R : V →L[ℝ] E aDim) (cb db L α : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (T : Labels → TerminalFourierData Reg Res Mode X W)
    (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ) : Prop :=
  uniformFeedbackInstallationFor (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .priced g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
    T base S q m shapeTol gainPrice gainTol

/-- The priced installation retains the performed source and smooth terminal
map used to define the physical mixed site of every later reached block. -/
def UniformFeedbackPricedInstallationWithSource (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ) (R : V →L[ℝ] E aDim) (cb db L α : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (T : Labels → TerminalFourierData Reg Res Mode X W)
    (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ) : Prop :=
  uniformFeedbackInstallationFor (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .withSource g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
    T base S q m shapeTol gainPrice gainTol

/-- The performed source and the priced continuation share the terminal reference
whose Hessian and higher native derivatives are charged at its actual slope. -/
def UniformFeedbackPricedInstallationWithSlopeJets (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ) (R : V →L[ℝ] E aDim) (cb db L α : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (T : Labels → TerminalFourierData Reg Res Mode X W)
    (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ) : Prop :=
  uniformFeedbackInstallationFor (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .withSlopeJets g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
    T base S q m shapeTol gainPrice gainTol

/-- Run the uniform terminal estimate at exactly feedback order plus one.
The source bound, metric admissibility and projected movement price have
all been chosen for the same first request. The performed source supplies
the terminal amplitude bounds and the extra order for the reference Hessian. -/
private theorem uniformFeedbackInstallation_for_early_prices (output : FeedbackInstallationOutput) {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g auxiliary : MetricData} {R : V →L[ℝ] E aDim}
    {cb db reserve L α sourceCap ρ : ℝ} {hρ : 0 < ρ} (hcb : 0 < cb) (hdb : 0 < db)
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW metricCap weightRad : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) LW αW weightRad)
    (within : ρ ≤ reserve) (hnear : ρ ≤ weightRad) (capped : ∀ r, initial r ≤ metricCap)
    (useSeries : match output with
      | .components => WaveformRecordedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee
      | _ => WaveformPricedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (quoteSource : FeedbackFiniteSourceQuote A B orders g L α sourceCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ sourceCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (grow : (B.block 0).grade ≤ (B.block 1).grade) (enough : (B.block 1).grade ≤ orders 0)
    (order : 1 ≤ orders 0)
    (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ)
    (hshape : 0 < shapeTol) (hgain : 0 < gainTol) :
    uniformFeedbackInstallationFor (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
      (Leaves:=Leaves) (Pulses:=Pulses) output g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
      T base S q m shapeTol gainPrice gainTol := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  unfold uniformFeedbackInstallationFor
  intro dist b cap capPositive h J
  have orderJ : 2 ≤ J := by dsimp only [J]; omega
  have next : (b 1).grade ≤ J := by dsimp only [J,b]; omega
  have first : (b 0).grade ≤ J := grow.trans next
  have grade : (b 0).grade ≤ (b 1).grade+1 := grow.trans (Nat.le_succ _)
  obtain ⟨C,hC,gain,quote⟩ := exists_late_background_waveform_source_with_slope_jets (Donor:=Donor) (Copy:=Copy) (Harm:=Harm)
    (Channel:=Channel) (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A b cap ρ hρ capPositive R cb db hcb hdb
    T base S J q m orderJ grade first next shapeTol gainPrice gainTol hshape hgain
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  obtain ⟨δ,hδ,hδ₁,late⟩ := quote hist shapeHist
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro pulse other
  obtain ⟨stagePrice,priced,ordinary,τ,hτ,hτ₁,small,t,ratios,hr,book⟩ := late pulse other
  refine ⟨stagePrice,priced,ordinary,τ,hτ,hτ₁,small,?_⟩
  intro d
  refine ⟨t,ratios,?_⟩
  intro rFinal
  refine ⟨hr,?_⟩
  intro p anchorFee strong
  obtain ⟨jetPrice,nonnegative,a₀,ha₀,chooseScale⟩ := book p anchorFee strong
  apply output.withSlopePrice_intro nonnegative
  intro feeForJets samePrice
  refine ⟨a₀,ha₀,?_⟩
  intro a ha size r₀ hr₀
  obtain ⟨width,s,hs,own,finalWidth,install⟩ := chooseScale a ha size r₀ hr₀
  refine ⟨width,s,hs,own,finalWidth,?_⟩
  intro hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height e₀ recur earlier last
  obtain ⟨performed,terminalJets⟩ := install hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native
    c F P «D» slope e start strengths step smooth tensors split height e₀ recur earlier last
  refine ⟨performed.1,?_⟩
  have fromPrices (evaluator : WaveformPricedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee) :=
    And.intro (And.intro performed.2 (installed_maps_smooth F P (m+1) s slope
      performed.2.initial_smooth performed.2.increment_smooth (applied_steps_of_waveform_height performed.1.2.1)
      (m+1) le_rfl))
      (uniformFeedbackPricedContinuation_of_performed_waveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
        metric guard within hnear capped evaluator quoteSource positive firstSmall hβ₀ hβ performed)
  cases output with
  | components =>
    exact uniformFeedbackContinuation_of_performed_waveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
      metric guard within hnear capped useSeries quoteSource positive firstSmall hβ₀ hβ performed step
  | priced => exact (fromPrices useSeries).2
  | withSource => exact fromPrices useSeries
  | withSlopeJets =>
    refine ⟨fromPrices useSeries,?_⟩
    rw [samePrice rfl]
    exact terminalJets

/-- The component evaluator uses the cap and scales selected before the terminal material. -/
theorem uniformFeedbackInstallation_of_early_prices {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g auxiliary : MetricData} {R : V →L[ℝ] E aDim}
    {cb db reserve L α sourceCap ρ : ℝ} {hρ : 0 < ρ} (hcb : 0 < cb) (hdb : 0 < db)
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW metricCap weightRad : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) LW αW weightRad)
    (within : ρ ≤ reserve) (hnear : ρ ≤ weightRad) (capped : ∀ r, initial r ≤ metricCap)
    (useSeries : WaveformRecordedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (quoteSource : FeedbackFiniteSourceQuote A B orders g L α sourceCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ sourceCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (grow : (B.block 0).grade ≤ (B.block 1).grade) (enough : (B.block 1).grade ≤ orders 0)
    (order : 1 ≤ orders 0)
    (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ)
    (hshape : 0 < shapeTol) (hgain : 0 < gainTol) :
    UniformFeedbackInstallation (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
      (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
      T base S q m shapeTol gainPrice gainTol := by
  exact uniformFeedbackInstallation_for_early_prices (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .components hcb hdb metric guard within hnear capped useSeries quoteSource
    positive firstSmall hβ₀ hβ grow enough order T base S q m shapeTol gainPrice gainTol hshape hgain

/-- The priced evaluator uses the same late-ratio construction and the performed terminal source. -/
theorem uniformFeedbackPricedInstallation_of_early_prices {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g auxiliary : MetricData} {R : V →L[ℝ] E aDim}
    {cb db reserve L α sourceCap ρ : ℝ} {hρ : 0 < ρ} (hcb : 0 < cb) (hdb : 0 < db)
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW metricCap weightRad : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) LW αW weightRad)
    (within : ρ ≤ reserve) (hnear : ρ ≤ weightRad) (capped : ∀ r, initial r ≤ metricCap)
    (useSeries : WaveformPricedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (quoteSource : FeedbackFiniteSourceQuote A B orders g L α sourceCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ sourceCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (grow : (B.block 0).grade ≤ (B.block 1).grade) (enough : (B.block 1).grade ≤ orders 0)
    (order : 1 ≤ orders 0)
    (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ)
    (hshape : 0 < shapeTol) (hgain : 0 < gainTol) :
    UniformFeedbackPricedInstallation (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
      (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
      T base S q m shapeTol gainPrice gainTol := by
  exact uniformFeedbackInstallation_for_early_prices (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .priced hcb hdb metric guard within hnear capped useSeries quoteSource
    positive firstSmall hβ₀ hβ grow enough order T base S q m shapeTol gainPrice gainTol hshape hgain

/-- Pay for the reached weights and keep the source of the smooth installed map. -/
theorem uniformFeedbackPricedInstallationWithSource_of_early_prices {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g auxiliary : MetricData} {R : V →L[ℝ] E aDim}
    {cb db reserve L α sourceCap ρ : ℝ} {hρ : 0 < ρ} (hcb : 0 < cb) (hdb : 0 < db)
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW metricCap weightRad : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) LW αW weightRad)
    (within : ρ ≤ reserve) (hnear : ρ ≤ weightRad) (capped : ∀ r, initial r ≤ metricCap)
    (useSeries : WaveformPricedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (quoteSource : FeedbackFiniteSourceQuote A B orders g L α sourceCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ sourceCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (grow : (B.block 0).grade ≤ (B.block 1).grade) (enough : (B.block 1).grade ≤ orders 0)
    (order : 1 ≤ orders 0)
    (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ)
    (hshape : 0 < shapeTol) (hgain : 0 < gainTol) :
    UniformFeedbackPricedInstallationWithSource (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
      (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
      T base S q m shapeTol gainPrice gainTol := by
  exact uniformFeedbackInstallation_for_early_prices (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .withSource hcb hdb metric guard within hnear capped useSeries quoteSource
    positive firstSmall hβ₀ hβ grow enough order T base S q m shapeTol gainPrice gainTol hshape hgain

/-- Prepay the physical series, the low geometry, and all feedback orders.
The first cap uses the actual first elected block and the requested
number of returns. Its choice precedes the terminal strength, the
ordinary weights, every backward installation ratio and the amplitude. -/
private theorem exists_uniform_feedback_endpoint_for (output : FeedbackInstallationOutput) (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {aDim : ℕ} (R : V →L[ℝ] E aDim) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖R‖*price)*radius < cb/2 ∧ 2*((‖R‖*price)*radius) < db/2 ∧
      ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        let orders := fun r ↦ (B.block (r+1)).grade+3+returns r
        (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request firstCap
        ∃ positive : ∀ r, 0 < initial r,
          ∀ (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
            (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ),
            0 < shapeTol → 0 < gainTol →
            uniformFeedbackInstallationFor (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
              (Leaves:=Leaves) (Pulses:=Pulses) output g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
              T base S q m shapeTol gainPrice gainTol := by
  obtain ⟨price,hprice,reserveFor⟩ := exists_uniform_waveform_priced_evaluator g auxiliary A hA
  obtain ⟨L,α,sourceRad,hL,hα,hsource,_,sources⟩ := exists_feedback_finite_source_quote A hA g
  obtain ⟨metricCap,hm,_,metric,guards⟩ := exists_prepaid_weight_geometry g A
  obtain ⟨LW,αW,weightRad,_,_,hw,_,guard⟩ := guards (1/2)
  refine ⟨price,L,α,hprice,hL,hα,?_⟩
  intro aDim R cb db hcb hdb
  obtain ⟨reserve,hreserve,chord,value,useSeries⟩ := reserveFor R (half_pos hcb) (half_pos hdb)
  let radius := min reserve (min sourceRad weightRad)
  have inside : radius ≤ reserve := min_le_left _ _
  have scaled := mul_le_mul_of_nonneg_left inside (mul_nonneg (norm_nonneg R) hprice.le)
  refine ⟨radius,lt_min hreserve (lt_min hsource hw),scaled.trans_lt chord,?_,?_⟩
  · linarith only [scaled,value]
  intro returns K fee
  obtain ⟨B,shape,observed⟩ := exists_feedback_quartic_blocks A returns K fee
  refine ⟨B,shape,?_⟩
  intro orders
  have grow (r : ℕ) : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [(shape r).1,(shape (r+1)).1]
    exact physicalOutputGrade_mono r
  have enough (r : ℕ) : (B.block (r+1)).grade ≤ orders r := by dsimp only [orders]; omega
  have least (r : ℕ) : CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3) := by
    intro c s hs i z hz
    exact (observed r c s hs i z hz).lower_grade (by omega)
  have evaluator := useSeries K fee B shape least
  refine ⟨observed,?_⟩
  intro ρ hρ allowed
  have movement := allowed.trans inside
  have sourceSmall := allowed.trans ((min_le_right reserve (min sourceRad weightRad)).trans (min_le_left _ _))
  have weightSmall := allowed.trans ((min_le_right reserve (min sourceRad weightRad)).trans (min_le_right _ _))
  obtain ⟨sourceCap,posSource,quote⟩ := sources ρ hρ sourceSmall B orders grow enough observed
  let firstCap := min metricCap sourceCap
  have firstPos : 0 < firstCap := lt_min hm posSource
  refine ⟨firstCap,firstPos,?_⟩
  intro request β requestPos hβ₀ hβ initial
  have positive : ∀ r, 0 < initial r := weightInitialAllowance_pos requestPos firstPos
  have capped (r : ℕ) : initial r ≤ metricCap := (min_le_right _ firstCap).trans (min_le_left _ _)
  have sourcePaid : initial 0 ≤ sourceCap := (min_le_right _ firstCap).trans (min_le_right _ _)
  refine ⟨positive,?_⟩
  intro T base S q m shapeTol gainPrice gainTol hshape hgain
  refine uniformFeedbackInstallation_for_early_prices output hcb hdb metric guard movement weightSmall capped
    ?_ quote positive sourcePaid hβ₀ hβ (grow 0) (enough 0) (by dsimp only [orders]; omega)
    T base S q m shapeTol gainPrice gainTol hshape hgain
  cases output with
  | components => exact WaveformPricedEvaluator.recorded evaluator
  | priced => exact evaluator
  | withSource | withSlopeJets => exact evaluator

/-- Prepay the physical series and all requested source orders for component solvers. -/
theorem exists_uniform_feedback_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {aDim : ℕ} (R : V →L[ℝ] E aDim) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖R‖*price)*radius < cb/2 ∧ 2*((‖R‖*price)*radius) < db/2 ∧
      ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        let orders := fun r ↦ (B.block (r+1)).grade+3+returns r
        (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request firstCap
        ∃ positive : ∀ r, 0 < initial r,
          ∀ (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
            (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ),
            0 < shapeTol → 0 < gainTol →
            UniformFeedbackInstallation (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
              (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
              T base S q m shapeTol gainPrice gainTol := by
  exact exists_uniform_feedback_endpoint_for (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .components g auxiliary A hA

/-- Prepay the physical series and all requested source orders for reached priced weights. -/
theorem exists_uniform_priced_feedback_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {aDim : ℕ} (R : V →L[ℝ] E aDim) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖R‖*price)*radius < cb/2 ∧ 2*((‖R‖*price)*radius) < db/2 ∧
      ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        let orders := fun r ↦ (B.block (r+1)).grade+3+returns r
        (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request firstCap
        ∃ positive : ∀ r, 0 < initial r,
          ∀ (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
            (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ),
            0 < shapeTol → 0 < gainTol →
            UniformFeedbackPricedInstallation (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
              (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
              T base S q m shapeTol gainPrice gainTol := by
  exact exists_uniform_feedback_endpoint_for (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .priced g auxiliary A hA

/-- The same early prices give the full source, its terminal map regularity,
and the priced continuation on that map at its actual amplitude. -/
theorem exists_uniform_priced_feedback_endpoint_with_source (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {aDim : ℕ} (R : V →L[ℝ] E aDim) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖R‖*price)*radius < cb/2 ∧ 2*((‖R‖*price)*radius) < db/2 ∧
      ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        let orders := fun r ↦ (B.block (r+1)).grade+3+returns r
        (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request firstCap
        ∃ positive : ∀ r, 0 < initial r,
          ∀ (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
            (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ),
            0 < shapeTol → 0 < gainTol →
            UniformFeedbackPricedInstallationWithSource (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
              (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
              T base S q m shapeTol gainPrice gainTol := by
  exact exists_uniform_feedback_endpoint_for (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .withSource g auxiliary A hA

/-- Retain the positive-order reference jets of the performed terminal map at a
price fixed before the physical amplitude and the receiving chart scale. -/
theorem exists_uniform_priced_feedback_endpoint_with_slope_jets (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {aDim : ℕ} (R : V →L[ℝ] E aDim) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖R‖*price)*radius < cb/2 ∧ 2*((‖R‖*price)*radius) < db/2 ∧
      ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        let orders := fun r ↦ (B.block (r+1)).grade+3+returns r
        (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request firstCap
        ∃ positive : ∀ r, 0 < initial r,
          ∀ (T : Labels → TerminalFourierData Reg Res Mode X W) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
            (S : ∀ l, FourPartEntryMaterial (T l) (base l)) (q m : ℕ) (shapeTol gainPrice gainTol : ℝ),
            0 < shapeTol → 0 < gainTol →
            UniformFeedbackPricedInstallationWithSlopeJets (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
              (Leaves:=Leaves) (Pulses:=Pulses) g auxiliary A B orders R cb db L α K fee initial β positive ρ hρ
              T base S q m shapeTol gainPrice gainTol := by
  exact exists_uniform_feedback_endpoint_for (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel)
    (Leaves:=Leaves) (Pulses:=Pulses) .withSlopeJets g auxiliary A hA

end Waveform
end CriticalEmbedding.Endpoint
