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

section AngularOrders

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance runRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance runSquareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) registeredRunChartFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily

open scoped Manifold
open NativeStress
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh}
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)

open Installation.PolarGap
private local instance registeredNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable [DecidableEq «ι»]
variable {atlas rawSmooth core copies}
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open CategoryTheory MeasureTheory
open scoped MeasureTheory
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
open SignedPencils.P04 GlobalEmbedding.Upgrade Topology
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise ComplexOrder
local notation "Height" => CriticalEmbedding.E ((n-2)*(n-1)/2)
local notation "axesₚ" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "dualₚ" => ((axesₚ).map (InnerProductSpace.toDual ℝ (CriticalEmbedding.E n)).toContinuousLinearEquiv.toLinearEquiv)

variable (windows : MixedPriceGeometry atlas)
variable (support : MaterialPhaseCollar atlas windows.window)
  (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
open Installation.FirstJetClass Endpoint.PrimaryGaussianTransport
open scoped Topology
open Endpoint.GaussianPrimary Convergence.RegisteredGridSpectrum
open IsManifold NewBatch01 NewBatch06 Correction.IntegerCarriers
open scoped NNReal

local notation "Pos" => {t : ℝ // 0 < t}

variable {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun _ _ => 1) B}
  {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {chart : «ι» → M}

/-- Fix a cover whose room radii also lie inside the nonzero partition.
This is chosen before either the graph or its widths. -/
theorem registered_haar_room_cover
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {budget : ℕ} (U : PrefixChartCollars atlas budget) :
    ∃ P : FundedPolarChartCover atlas U (referencePolarPatch f),
      ∀ a y, y ∈ Metric.closedBall (atlas.chart (P.chart a) a) (P.radius a) →
        atlas.part (P.chart a) ((atlas.chart (P.chart a)).symm y) ≠ 0 := by
  apply exists_registered_window_cover
  · intro a
    exact isOpen_lt (((smooth_immersion_normal_projection (I:=IM) f href imm).continuous.sub
      continuous_const).norm) continuous_const
  · intro x
    exact ⟨x, by simp [referencePolarPatch]⟩

/-- Fix the angular price and the observation precision from one set of
signed charts. Elect the loss before the orders, the protected request
before the cover, and all chart and mixed entries before the packet.
The receipt and the paid grid refer to the measured-center purchase.
For every realized quadratic tariff the scalar entry is fixed before the
frame, and the invoice then uses the same first reader and anchors. -/
theorem registered_haar_orders
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i))
    (ranged : ∀ i,Set.range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (carry : ∀ i,tsupport (atlas.part i) ⊆ windows.window i)
    (covered : ∀ i, originalCutoffBody atlas chart i ⊆ interior (windows.window i))
    (A δₐ : ℝ) (oneA : 1 ≤ A) (δpos : 0 < δₐ)
    (compare : ChargedAtlasComparisonNear atlas windows δₐ A)
    (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (visits : RegisteredNominalVisits (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) (tensor:=registeredMaterialTensor n)
      (basis₀:=basis₀) (chart:=chart) (met:=registeredStressCoordinateMetric n) (eb:=axesₚ)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k))
    (offer : RegisteredCurvatureOffer (qFrame:=criticalDim n - n) (hh:=hh) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (χ:=χ) (fields:=fields) (registeredMaterialTensor n) dualₚ axesₚ windows support cut hcb hdb) :
    let R := visits.choose
    let hR := visits.choose_spec.choose
    let large := visits.choose_spec.choose_spec.choose
    let original := visits.choose_spec.choose_spec.choose_spec
    let ledger := large.registeredHalf hR
    let shell : ledger.originalOuterShell := ⟨R,hR,large,rfl,HEq.rfl,original.2.1⟩
    let signed := original.2.2.2.2.2.2
    let δ₁ := signed.choose
    let anchored := signed.choose_spec.choose_spec.choose_spec
    let bank := anchored.choose
    let bankSpec := anchored.choose_spec
    let angular := NativeSampledQuadraticReadings.on_early_haar shell windows dualₚ axesₚ
      bank bankSpec.1 (show 2 ≤ n from le_trans (by decide : 2 ≤ 7) h₇)
      A δₐ oneA δpos compare carry charts covered
    let floorPrice := angular.choose
    let angular₁ := angular.choose_spec.choose_spec
    let freq := angular₁.choose
    let freqPos := angular₁.choose_spec.choose
    let angular₂ := angular₁.choose_spec.choose_spec
    let fee := angular₂.choose
    let invTable := angular₂.choose_spec
    let inversePaid := invTable.choose
    let dims := invTable.choose_spec.2
    let dim := dims.choose
    let power := dims.choose_spec.choose
    let relative := bankSpec.2.2.choose_spec.2
    let readers₀ := relative.2.2
    let readers₁ := readers₀.choose_spec.2.2
    let K := readers₁.choose
    let readerPos := readers₁.choose_spec.1
    let bought := readers₁.choose_spec.2.1 δ₁ le_rfl
    let unitSize := readers₁.choose_spec.2.2
    let motionPrice := unitSize.choose_spec.2.2
    let osc := motionPrice.choose
    let oscPos := motionPrice.choose_spec.1
    let whole := motionPrice.choose_spec.2.2
    let kernelPrice := whole.choose_spec.2.2
    let δkernel := kernelPrice.choose
    let kernelPos := kernelPrice.choose_spec.1
    let rank := kernelPrice.choose_spec.2.1
    let recovery := kernelPrice.choose_spec.2.2.1
    let δread := min δkernel (min δ₁ (osc/2))
    let precision := min δread ((1/8)/(1+|K|))
    let precisionPos : 0 < precision := lt_min kernelPrice.choose_spec.2.2.2.1 (by positivity)
    let fit : precision / 2 ≤ δkernel :=
      (half_le_self precisionPos.le).trans ((min_le_left _ _).trans (min_le_left _ _))
    let centers := RegisteredCurvatureOffer.with_measured_centers
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») (hh:=hh) (fields:=fields)
      (tensor:=registeredMaterialTensor n) (spray:=spray) (q:=q) (seed:=seed)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (g₀:=g₀) (g:=g)
      (h₇:=h₇) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (dual:=dualₚ) (axis:=axesₚ) (windows:=windows) (support:=support)
      (cut:=cut) (hcb:=hcb) (hdb:=hdb)
      basis₀ href solve immRef regular ranged outer layer hd hflag hsite fields.1
      chart charts rad geom rot (precision/2) (half_pos precisionPos) δkernel fit rank offer
    let cap₂ := centers.choose
    let early := centers.choose_spec
    let capPos := early.1
    0 < floorPrice ∧ 0 < freq ∧ (∀ J, 0 < inversePaid J) ∧ 0 < dim ∧
    0 < precision ∧ 0 < cap₂ ∧ cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) (precision/2) cap₂ ∧
    ∀ (earlyRates : ℕ → Fin 3 → MixedInverseRates) (detPrice : ℕ → Pos)
      (otherLoss : ℕ → SamplingLosses Unit) (required : ℕ → ℝ)
      (floor : ℕ → ℝ) (rawRate : ℕ → Pos) (conversion : Pos) (trunc₀ initialExtra : ℕ → ℕ),
    let det := fun k (_ : Fin 3) => detPrice k
    let loss := nativeSampledMenuLoss windows dualₚ axesₚ earlyRates det dim power otherLoss required
    let minimum := fun i ↦ max 1 (floor i)
    let booked := offer capPos loss floor rawRate conversion
    let orders := booked.choose
    let extra := fun k ↦ max (initialExtra k) (orders k).moment
    let material := registeredHaarMaterial n orders trunc₀ extra
    let depth := registeredHaarDepth n orders trunc₀ extra
    let requested := depth 1
    let order := nativeProtectedOrder n requested
    let geometry := booked.choose_spec requested
    let collar := geometry.choose
    let charge := geometry.choose_spec.choose
    let chartQuote := geometry.choose_spec.choose_spec.2
    let chartPrice := chartQuote.choose
    let motion := chartQuote.choose_spec.2
    let L := motion.choose
    let exponent := motion.choose_spec.choose
    let guard := motion.choose_spec.choose_spec.choose
    let hg := motion.choose_spec.choose_spec.choose_spec.choose
    let motionSpec := motion.choose_spec.choose_spec.choose_spec.choose_spec
    let costs := motionSpec.2.2.2.2
    let lowCost := costs.choose
    let slopeCost := costs.choose_spec.2.choose
    let highCost := costs.choose_spec.2.choose_spec.choose
    let costSpec := costs.choose_spec.2.choose_spec.choose_spec
    let metric := costSpec.2.choose
    let mpos := costSpec.2.choose_spec.choose
    let metricSpec := costSpec.2.choose_spec.choose_spec
    let offered := early.2.2.2 capPos le_rfl loss floor rawRate conversion requested
    let α : Pos := ⟨exponent,motionSpec.2.1⟩
    let chosen := registered_haar_room_cover href immRef collar
    let cover := chosen.choose
    let menuAt := fun (menu : HistoryMenu Unit Unit) (reserveFloor : HistoryFloor) ↦
      offered.2.2.2.2.2.2.2.2.2.2.2 cover menu reserveFloor
    let atPoints := cover.sampled_charts_at_original_points (ledger:=ledger)
      windows charts covered bank fields.1 hd hflag hsite rawSmooth solve.2.1
    let base := atPoints.choose
    let valueCost := base + δ₁/2
    let rowCost := max (valueCost+δ₁/2) (valueCost+δ₁/2)
    let gate := fun r ↦ atPoints.choose_spec.2 r (material r) α L chartPrice guard K
      (slopeCost r (depth r)) lowCost (highCost r (depth r)) δkernel osc
      (zero_lt_one.trans_le (costSpec.1 r (depth r)).1) readerPos costs.choose_spec.1.le
      (costSpec.1 r (depth r)).2.le kernelPos oscPos bought recovery
    let entry : ℕ → Pos := fun r ↦ ⟨(gate r).2.2.choose,(gate r).2.2.choose_spec.1⟩
    let sheets := ∑ i : «ι», Fintype.card (bank.Label i true)
    let layouts := fun k ↦ finite_radial_moment_layouts sheets bank.momentArityBound (orders k).angle
    let counts := fun k ↦ (layouts k).choose
    let allowances := fun k ↦ (layouts k).choose_spec.2.choose
    let speeds := fun k ↦ (layouts k).choose_spec.2.choose_spec.2.choose
    let angularOrder := dims.choose_spec.choose_spec.2 earlyRates detPrice otherLoss required orders
    let invoice := fun k ↦ native_sampled_mixed_source atlas windows dualₚ axesₚ k
      (material k) (detPrice k) α L rowCost (inversePaid (material k)) freq freqPos.le
      ((registered_haar_depth_spec n orders trunc₀ extra).2 k).2.1
    let chargeAt := fun k ↦ (invoice k).choose_spec.choose_spec.choose
    0 < base ∧ 0 < rowCost ∧ guard ≤ cap₂ ∧ depth 1 ≤ order ∧
    (∀ a y, y ∈ Metric.closedBall (atlas.chart (cover.chart a) a) (cover.radius a) →
      atlas.part (cover.chart a) ((atlas.chart (cover.chart a)).symm y) ≠ 0) ∧
    (∀ k, 0 < counts k ∧ 0 < allowances k ∧ 0 < speeds k) ∧
    (∀ k, (entry k:ℝ) ≤ 1 ∧ 0 ≤ chargeAt k ∧
      0 < inversePaid (material k) ∧ extra k ≤ material k ∧
      max 1 (material k)+513 ≤ depth k) ∧
    ∀ (proposal₀ : HistoryMenu Unit Unit) (reserveFloor : HistoryFloor),
    let proposal : HistoryMenu Unit Unit := fun k past index label ↦
      { proposal₀ k past index label with
        multiplicity := physicalMaterialOverlap (n:=n) M «ι» * sheets
        nodes := counts k }
    let menu : HistoryMenu Unit Unit := fun k past index label ↦
      { proposal k past index label with
        inverse := (invoice k).choose
        kernel := (invoice k).choose_spec.choose
        determinant := fun _ ↦ detPrice k }
    let taken := metricSpec.2.2 menu reserveFloor
    let plan := taken.choose
    let purchased := menuAt menu reserveFloor
    let identifiers := purchased.2.2.2
    let index := identifiers.choose
    let record := identifiers.choose_spec
    let servers := fun k ↦ angularOrder.2 proposal₀ support minimum rawRate conversion reserveFloor
      trunc₀ extra α L (fun _ ↦ rowCost) k plan (index k) (record.1 k)
    let batches := record.2.2.2
    let blocks := batches.choose
    let payment := batches.choose_spec
    let G := max (order+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
    let reserve := payment.2.2.2.2.2
    let limit := reserve.choose
    let hlim := reserve.choose_spec.choose
    plan.InitialMeanPaid ∧
    ObservedQuarticBlockPrices blocks (registeredBlockComparison plan) (registeredBlockVelocity plan) ∧
    (∀ k, CorrectionSourceObservation atlas (blocks.block k)
      (quarticFeedbackOrder (blocks.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    depth 1 + 1 ≤ G ∧
    (∀ k, MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) dualₚ axesₚ
      atlas windows support orders loss minimum rawRate conversion menu reserveFloor k (index k) plan) ∧
    (∀ k, let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
        (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
      let j := quarticFeedbackBase (samplingGrade k) (nativeGridFeedbackDepth n k) 0+3
      let count := 2*nativeGridFeedbackDepth n k+1
      let par := samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) dualₚ axesₚ
        atlas windows plan k
      let target := (orders k).moment
      let degree := (orders k).angle
      RegisteredHermiteBudget ids 7 j count par dim power target (material k) degree ∧
      (9/8:ℝ) < par.β*((target:ℝ)+1) ∧
      registeredFineNeed (M:=M) par + 1 ≤ target ∧
      target ≤ material k ∧ registeredFineNeed (M:=M) par + 1 ≤ depth k ∧
      required k < ((degree+1:ℕ):ℝ)*par.β) ∧
    (∀ (k : ℕ) (positionPrice Bβ mass total : ℝ)
      (visitFee solution : Fin (2*nativeGridFeedbackDepth n k+1+1) → ℝ)
      (old err : Pos) (comparison : ℝ) (prior : Pos) (bound packetTotal : ℝ≥0)
      (control : NativeSampledQuadraticReadings (ledger:=ledger) (parameter:=q)
        (dim:=dim) (target:=(orders k).moment) (material:=material k)
        (degree:=(orders k).angle) (power:=power)
        shell windows dualₚ axesₚ (plan.seed k) (plan.inverse k) (plan.kernel k)
        floorPrice freq α L rowCost (inversePaid (material k)) positionPrice Bβ mass total
        angular.choose_spec.choose freqPos.le
        (samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) dualₚ axesₚ atlas windows plan k)
        visitFee solution old err comparison prior bound packetTotal)
      (laterPacket : Fin 2 → ℝ≥0) (laterOwner : Fin 1 → ℝ≥0) (laterMargin : Fin 2 → Pos),
      let posted := servers k positionPrice Bβ mass total visitFee solution old err comparison
        prior bound packetTotal control laterPacket laterOwner laterMargin chartPrice guard (entry k)
      let packets : Fin 3 → ℝ≥0 := Fin.cases packetTotal laterPacket
      let owners : Fin 2 → ℝ≥0 := Fin.cases bound laterOwner
      let margins : Fin 3 → Pos := Fin.cases ⟨1/80,by norm_num⟩ laterMargin
      let mixed := native_sampled_chosen_second atlas windows dualₚ axesₚ k
        (material k) (detPrice k) α L rowCost (inversePaid (material k)) freq freqPos.le
        ((registered_haar_depth_spec n orders trunc₀ extra).2 k).2.1
        (record.1 k) A δₐ oneA δpos compare carry chart charts covered packets owners margins rfl rfl rfl
      let reserved := min (posted.choose:ℝ) mixed.choose
      0 < reserved ∧ reserved ≤ prior ∧ reserved ≤ (entry k:ℝ) ∧ reserved ≤ mixed.choose ∧
      ∀ (columnHeld : ℝ) (hc : 0 < columnHeld),
      let strength := 2*columnHeld*(valueCost+lowCost)*K
      let strengthPos : 0 < strength := ((gate k).2.2.choose_spec.2.2 columnHeld hc).1
      let meter := kernelPrice.choose_spec.2.2.2.2 strength strengthPos
      let physical := meter.choose
      let margin := meter.choose_spec.2.choose
      let certificate := meter.choose_spec.2.choose_spec
      let ratio : ∃ damping amplitude, ledger.GaussianBounds δ₁ 3 damping amplitude ∧
          bankSpec.2.2.choose = bareAngularStressPrice (registeredMaterialTensor n) amplitude / (R/2) :=
        ⟨relative.2.1.choose,relative.2.1.choose_spec.2.choose,
          relative.2.1.choose_spec.2.choose_spec.2⟩
      let live := posted.choose_spec.2.2 strength physical whole.choose unitSize.choose
        bankSpec.2.2.choose readers₀.choose K osc meter.choose_spec.1 unitSize.choose_spec.1
        bankSpec.2.2.choose_spec.1.le readerPos.le oscPos certificate.2.2.2 ratio
        unitSize.choose_spec.2.1 readers₀.choose_spec.2.1 bought
        (motionPrice.choose_spec.2.1 osc ⟨oscPos.le,le_rfl⟩) δkernel kernelPos rawSmooth
        solve.2.1 recovery
      0 < δread ∧ 0 < physical ∧ 0 < margin ∧ bank.CoordinateMargin physical margin ∧
        ledger.AngularHaarBounds δ₁ strength 3 whole.choose physical) ∧
    ∀ (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
      (gap : ℕ → Fin 3 → Pos) (request₀ : ℕ → Pos),
    let mixedGate := fun k ↦ native_sampled_chosen_second atlas windows dualₚ axesₚ k
      (material k) (detPrice k) α L rowCost (inversePaid (material k)) freq freqPos.le
      ((registered_haar_depth_spec n orders trunc₀ extra).2 k).2.1
      (record.1 k) A δₐ oneA δpos compare carry chart charts covered
      (packet k) (owner k) (gap k) rfl rfl rfl
    let request₁ : ℕ → Pos := fun k ↦
      ⟨min (request₀ k:ℝ) (mixedGate k).choose,
        lt_min (request₀ k).property (mixedGate k).choose_spec.1⟩
    let request := registeredHaarRequest request₁ entry
    let run := reserve.choose_spec.choose_spec.2 packet owner gap request
    let common := fun r ↦ registeredReceiverCap (q:=criticalDim n-n) (registeredMaterialTensor n) dualₚ axesₚ atlas windows support
      plan r (packet r) (owner r) (gap r)
    let commonPos := fun r ↦ (registered_receiver_cap_spec (q:=criticalDim n-n) (registeredMaterialTensor n) dualₚ axesₚ atlas windows support
      plan r (packet r) (owner r) (gap r)).1
    let submit := fun r ↦ min (request r : ℝ) (common r)
    let req := fun r ↦ lt_min (request r).property (commonPos r)
    let accepted := weightInitialAllowance submit limit
    let acceptPos := weightInitialAllowance_pos req hlim
    let ask := weightInitialAllowance accepted metric
    let positive := weightInitialAllowance_pos acceptPos mpos
    let paidRun := nativeFirstGridBudget atlas blocks ask common guard hg
    let paidPos := fun k ↦ (nativeFirstGridBudget_bounds atlas blocks ask common positive commonPos guard hg k).1
    let h := installedQuarticAmplitude atlas blocks paidRun guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks ask common positive commonPos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    let accuracy := run.2
    let fine := accuracy.choose
    let fineData := accuracy.choose_spec.choose_spec
    let fineAmp := installedQuarticAmplitude atlas blocks fine guard hg
    let firstTolerance := nativeFirstMetricPrice atlas (blocks.block 1).grade ⟨1,zero_lt_one⟩ ⟨h,spec.1⟩
    (∀ k, accepted k ≤ (request₀ k:ℝ) ∧ accepted k ≤ (entry k:ℝ) ∧
      accepted k ≤ (mixedGate k).choose) ∧
    weightInitialAllowance paidRun metric = paidRun ∧
    (∀ k, fine k ≤ paidRun k) ∧ (∀ k, 0 < k → fine k = paidRun k) ∧
    weightInitialAllowance fine metric = fine ∧ fineAmp ≤ h ∧ fineAmp/h ≤ (firstTolerance:ℝ) ∧
    let heldQuote := fineData.2.2.2.2.2
    1 ≤ heldQuote.choose ∧
    ∀ (held : ℝ) (largeHeld : heldQuote.choose ≤ held),
    let forFrame := heldQuote.choose_spec.2 held largeHeld
    let paidLower := forFrame.choose_spec.2.choose_spec
    let paidStages := paidLower.choose_spec.2
    let paidColumn := paidStages.choose_spec.2
    let paidFund := paidColumn.choose_spec.2
    let history := paidFund.choose_spec.2
    let selectedFees := history.choose_spec
    let paidBill := selectedFees.choose_spec
    let weighted := paidBill.choose_spec.2
    2 ≤ forFrame.choose ∧ 0 < paidLower.choose ∧ 0 < paidStages.choose ∧
      0 < paidColumn.choose ∧ 0 < paidFund.choose ∧ 0 ≤ paidBill.choose ∧
      0 < weighted.choose ∧
    (let strength := 2*held*(valueCost+lowCost)*K
      0 < strength ∧ ∃ physical > 0, ∃ γ > 0, bank.CoordinateMargin physical γ ∧
        ledger.WholeHaarFloor δ₁ strength 3 physical ∧
        ledger.AngularHaarBounds δ₁ strength 3 whole.choose physical) ∧
    ∀ (ratioCap : ℝ) (hRatio : 0 < ratioCap) (amplitudeCap : ℝ) (hAmp : 0 < amplitudeCap),
    let ratios := weighted.choose_spec.2 ratioCap hRatio amplitudeCap hAmp
    let pulses := ratios.choose_spec.2.2
    let amplitudes := pulses.choose_spec.2
    let feeBound := amplitudes.choose_spec.2.2.2
    ratios.choose ∈ Ioc (0:ℝ) 1 ∧ ratios.choose ≤ ratioCap ∧
      (∀ i, pulses.choose i ∈ Ioc (0:ℝ) 1) ∧
      0 < amplitudes.choose ∧ amplitudes.choose ≤ amplitudeCap ∧ amplitudes.choose ≤ 1 ∧
      0 < feeBound.choose ∧
    ∀ (a : ℝ) (ha : a ∈ Ioo (0:ℝ) amplitudes.choose),
    let launched := feeBound.choose_spec.2 a ha
    let originalMap := launched.choose_spec.2
    let placement := originalMap.choose_spec
    let installed := placement.choose_spec
    let seeds := installed.choose_spec.choose_spec
    let carried := seeds.choose_spec
    launched.choose ∈ Ioc (0:ℝ) (1/4) ∧
    ∀ (bound : ℝ) (hbound : 0 < bound),
    let installedWidths := carried bound hbound
    let widths := installedWidths.choose_spec.2.2.2
    let pulsesAt := widths.choose_spec
    let ends := pulsesAt.choose_spec
    let doors := ends.choose_spec.2
    let installation := doors.choose_spec
    let starts := installation.2.2
    let performed := starts.choose_spec.2.2.2.2.1
    (installedWidths.choose:ℝ) ≤ bound ∧ (ends.choose:ℝ) ≤ bound ∧
    ∀ c : «ι» → Model,
    let observed := performed c installation.2.1
    let executed := registered_run_at_haar_depth (q:=criticalDim n-n)
      (registeredMaterialTensor n) dualₚ axesₚ atlas windows support g plan blocks loss menu
      index packet owner gap L exponent guard hg metric request₁ entry limit paidRun common h start
      _ starts.choose.1 ends.choose _ installed.choose installed.choose_spec.choose
      c installation.2.1 orders trunc₀ extra chartPrice lowCost slopeCost highCost observed.2
    let first := executed.choose
    let paidFirst := executed.choose_spec
    let weights := paidFirst.2.2.2.2
    first.position = 0 ∧ first.amplitude = h^(65/32:ℝ) ∧
      start.move first = (QuarticPacketFamily.ofWeights weights.choose).displacement
        (Real.sqrt start.amplitude) ∧
    ∀ (lateCap lateWidth : ℕ → ℝ) (quota : ∀ i, 2 ≤ i → 0 < lateCap i ∧ 0 < lateWidth i),
    let continuation := weights.choose_spec.2.2 lateCap lateWidth quota
    let tail := continuation.2.choose
    let clipped := fun r ↦ min (min (tail r) (common r)) h
    (∀ k, 0 < tail k ∧ tail k ≤ paidRun k) ∧ tail 0 = paidRun 0 ∧ tail 1 = paidRun 1 ∧
      installedQuarticAmplitude atlas blocks clipped guard hg = h ∧
      finiteExitCap atlas blocks clipped guard hg 0 = h ∧
      finiteExitCap atlas blocks clipped guard hg 1 = h ∧
      ∀ k, finiteExitCap atlas blocks tail guard hg k ≤ (entry k:ℝ) ∧
        finiteExitCap atlas blocks tail guard hg k ≤ (mixedGate k).choose := by
  intro R hR large original ledger shell signed δ₁ anchored bank bankSpec angular floorPrice
    angular₁ freq freqPos angular₂ fee invTable inversePaid dims dim power relative readers₀
    readers₁ K readerPos bought unitSize motionPrice osc oscPos whole kernelPrice δkernel
    kernelPos rank recovery δread precision precisionPos fit centers cap₂ early capPos
  refine ⟨angular.choose_spec.choose,freqPos,invTable.choose_spec.1,
    dims.choose_spec.choose_spec.1,precisionPos,capPos,early.2.1,early.2.2.1,?_⟩
  intro earlyRates detPrice otherLoss required floor rawRate conversion trunc₀ initialExtra
    det loss minimum booked orders extra material depth requested order geometry collar charge
    chartQuote chartPrice motion L exponent guard hg motionSpec costs lowCost slopeCost
    highCost costSpec metric mpos metricSpec offered α chosen cover menuAt atPoints base
    valueCost rowCost gate entry sheets layouts counts allowances speeds angularOrder invoice chargeAt
  have shape := registered_haar_depth_spec n orders trunc₀ extra
  refine ⟨atPoints.choose_spec.1,(gate 0).2.1,motionSpec.2.2.1,shape.1,chosen.choose_spec,
    angularOrder.1,?_,?_⟩
  · intro k
    exact ⟨(gate k).2.2.choose_spec.2.1,(invoice k).choose_spec.choose_spec.choose_spec.1,
      invTable.choose_spec.1 (material k),(shape.2 k).1,(shape.2 k).2.2⟩
  intro proposal₀ reserveFloor proposal menu taken plan purchased identifiers index record
    servers batches blocks payment G reserve limit hlim
  have high : depth 1 + 1 ≤ G :=
    (Nat.add_le_add_right shape.1 1).trans (le_max_left _ _)
  refine ⟨purchased.1,payment.1,payment.2.1,high,record.1,?_,?_,?_⟩
  · intro k ids j count par target degree
    have receipt := record.1 k
    have actual := native_sampled_menu_orders windows dualₚ axesₚ earlyRates det dim power
      otherLoss required support receipt (trunc₀ k)
        (max (extra k) (quarticFeedbackOrder (samplingGrade k) (nativeGridFeedbackDepth n k)))
    have covers : target ≤ material k := (le_max_right _ _).trans (shape.2 k).1
    have need : registeredFineNeed (M:=M) par + 1 ≤ target := actual.2.2.1.2.1.2
    have upper : material k ≤ depth k :=
      (le_max_right _ _).trans ((Nat.le_add_right _ 513).trans (shape.2 k).2.2)
    exact ⟨actual.2.1,actual.2.2.1.1,need,covers,need.trans (covers.trans upper),actual.2.2.2⟩
  · intro k positionPrice Bβ mass total visitFee solution old err comparison prior bound
      packetTotal control laterPacket laterOwner laterMargin posted packets owners margins
      mixed reserved
    refine ⟨lt_min posted.choose.property mixed.choose_spec.1,
      (min_le_left _ _).trans posted.choose_spec.2.1,
      (min_le_left _ _).trans posted.choose_spec.1,min_le_right _ _,?_⟩
    intro columnHeld hc strength strengthPos meter physical margin certificate ratio live
    exact ⟨live.1,meter.choose_spec.1,certificate.1,certificate.2.1,certificate.2.2.2⟩
  intro packet owner gap request₀ mixedGate request₁ request run common commonPos submit req accepted acceptPos
    ask positive paidRun paidPos h spec start accuracy fine fineData fineAmp firstTolerance
  have inRange (k : ℕ) : accepted k ≤ min (request₁ k:ℝ) (entry k:ℝ) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have firstBound (k : ℕ) : accepted k ≤ min (request₀ k:ℝ) (mixedGate k).choose :=
    (inRange k).trans (min_le_left _ _)
  refine ⟨fun k ↦ ⟨(firstBound k).trans (min_le_left _ _),(inRange k).trans (min_le_right _ _),
    (firstBound k).trans (min_le_right _ _)⟩,
    run.1,fineData.1,fineData.2.1,fineData.2.2.1,fineData.2.2.2.1,fineData.2.2.2.2.1,?_⟩
  intro heldQuote
  refine ⟨heldQuote.choose_spec.1,?_⟩
  intro held largeHeld forFrame paidLower paidStages paidColumn paidFund history selectedFees
    paidBill weighted
  refine ⟨forFrame.choose_spec.1,paidLower.choose_spec.1,paidStages.choose_spec.1,
    paidColumn.choose_spec.1,paidFund.choose_spec.1,paidBill.choose_spec.1,
    weighted.choose_spec.1,?_,?_⟩
  · intro strength
    have heldPos : 0 < held := zero_lt_one.trans_le (heldQuote.choose_spec.1.trans largeHeld)
    have positiveFrame : 0 < strength := ((gate 0).2.2.choose_spec.2.2 held heldPos).1
    exact ⟨positiveFrame,kernelPrice.choose_spec.2.2.2.2 strength positiveFrame⟩
  intro ratioCap hRatio amplitudeCap hAmp ratios pulses amplitudes feeBound
  refine ⟨ratios.choose_spec.1,ratios.choose_spec.2.1,pulses.choose_spec.1,
    amplitudes.choose_spec.1,amplitudes.choose_spec.2.1,amplitudes.choose_spec.2.2.1,
    feeBound.choose_spec.1,?_⟩
  intro a ha launched originalMap placement installed seeds carried
  refine ⟨launched.choose_spec.1,?_⟩
  intro bound hbound installedWidths widths pulsesAt ends doors installation starts performed
  refine ⟨installedWidths.choose_spec.1,installation.1,?_⟩
  intro c observed executed first paidFirst weights
  refine ⟨paidFirst.1,paidFirst.2.1,weights.choose_spec.2.1,?_⟩
  intro lateCap lateWidth quota continuation tail clipped
  obtain ⟨bounds,atZero,atOne,_,_,_,_,_,_,amount,zero,one,limits,_⟩ :=
    continuation.2.choose_spec
  exact ⟨bounds,atZero,atOne,amount,zero,one,fun k ↦
    ⟨(limits k).1.trans ((inRange k).trans (min_le_right _ _)),
      (limits k).1.trans ((firstBound k).trans (min_le_right _ _))⟩⟩

#print axioms registered_haar_room_cover
#print axioms registered_haar_orders

end AngularOrders

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
