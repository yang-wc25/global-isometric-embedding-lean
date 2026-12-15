import CriticalEmbedding.Coefficients.NativeRegisteredHaarOrders
import CriticalEmbedding.Coefficients.NativeRegisteredMeasuredCenter
import CriticalEmbedding.Feedback.NativeHarmonicSampledNodeTests

/-!
# Measured observations at the actual reached state

Choose the entry for every observer while the nominal prices and the
room cover are fixed. At a reached obstruction the same tail, center
and terminal history then pay for the scaled reference rows and for
the normal chart on the twice enlarged closed ball.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing Convergence.RegisteredGridSpectrum CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport NewBatch01 NewBatch06 Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Incidence Incidence.OldRows Incidence.OldClassification NativeStress Stress
open SpatialGridPriceBook
open scoped Classical ContDiff Topology BigOperators NNReal MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

universe uM uL

variable {n : ℕ} {M : Type uM} {L : Type uL} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : SliceCoordinates.NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {atlas : BufferedScalarAtlas L n M} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {chart : L → M} {shellRadius : ℝ}
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance measuredRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance measuredSquareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance (priority := 2100) measuredRunFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))
variable {labels : Fin (criticalDim n-n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {ledger : OriginalTerminalTemplates (names:=labels) (atlas:=atlas) (g:=g) (spray:=spray)
    (q:=parameter) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
    (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k ↦ nativeSamplingUnitBall k) shellRadius}
local notation "HaarV" => StressCoordinateModel n
local notation "HaarRaw" => (CriticalEmbedding.E (inv.beforePulse+1) × ReferenceAmbient n)
local notation "HaarOutput" => CriticalEmbedding.E (criticalDim n-n)
local notation "HaarNrm" => normalSpace (I:=𝓘(ℝ,Model)) f
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

open GlobalEmbedding.NormalPolar

/-- The estimate on the positive rows uses the depth of the same
frozen execution. Its sampling parameter is the one billed to the
chosen index. -/
private theorem measured_depth_from_receipt
    (geometry : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model))
    (basis : Module.Basis (Fin n) ℝ Model)
    (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → Pos)
    (dim : ℕ) (power : Pos) (other : ℕ → SamplingLosses Unit) (required : ℕ → ℝ)
    (collar : MaterialPhaseCollar atlas geometry.window)
    {orders : ℕ → SamplingOrders} {minimum : ℕ → ℝ} {rawPrice : ℕ → Pos} {metric : Pos}
    {menu : HistoryMenu Unit Unit} {reserveFloor : HistoryFloor} {k index : ℕ}
    {book : SpatialGridPriceBook}
    (quoted : MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
      atlas geometry collar orders
        (nativeSampledMenuLoss geometry dual basis early det dim power other required)
          minimum rawPrice metric menu reserveFloor k index book)
    (trunc₀ initialExtra : ℕ → ℕ) :
    let extra := fun j ↦ max (initialExtra j) (orders j).moment
    let depth := registeredHaarDepth n orders trunc₀ extra
    let par := samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis atlas geometry book k
    registeredFineNeed (M:=M) par + 1 ≤ depth k := by
  intro extra depth par
  have paid := native_sampled_menu_orders geometry dual basis early det dim power
    other required collar quoted (trunc₀ k)
      (max (extra k) (quarticFeedbackOrder (samplingGrade k) (nativeGridFeedbackDepth n k)))
  have need : registeredFineNeed (M:=M) par + 1 ≤ (orders k).moment := paid.2.2.1.2.1.2
  have large := (registered_haar_depth_spec n orders trunc₀ extra).2 k
  have material : (orders k).moment ≤ registeredHaarMaterial n orders trunc₀ extra k :=
    (le_max_right _ _).trans large.1
  exact need.trans (material.trans
    ((le_max_right _ _).trans ((Nat.le_add_right _ 513).trans large.2.2)))

/-- An installed outcome at the reserved depth either supplies the
original series witness or reaches a state with the same paid sampling
slot, complete observations and graph on all its actual room centers.
The chart thresholds are chosen before the request, frame and base. -/
theorem registered_measured_haar_outcome
    {groupCount : ℕ} {patchIndex : Type*} {patch : patchIndex → Set M}
    {collars : PrefixChartCollars atlas groupCount}
    (rooms : FundedPolarChartCover atlas collars patch)
    (geometry : MixedPriceGeometry atlas)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,Model) (chart i))
    (covered : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius}
    (bank : ledger.Anchors δ₀ positive tiny)
    (smooth : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (weight l))
    (hd : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (d l))
    (hsf : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (ds l))
    (hf : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Fin (inv.beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars inv raw z m ρ θ ds ε))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model))
    (basis : Module.Basis (Fin n) ℝ Model)
    (α : Pos) (weightL chartPrice guard K₁ lowCost δkernel osc : ℝ)
    (hg : 0 < guard) (readerPos : 0 < K₁) (lowPrice : 0 ≤ lowCost)
    (slopeCost highCost : ℕ → ℕ → ℝ)
    (costs : ∀ r d, 1 ≤ slopeCost r d ∧ 0 < highCost r d)
    (kernelPos : 0 < δkernel) (motionPos : 0 < osc)
    (bought : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K₁)
    (recovery : ∀ i, NominalUnitKernelRecoveryAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2)
      (chart i) (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) δkernel δ₀)
    (orders : ℕ → SamplingOrders) (trunc₀ initialExtra : ℕ → ℕ) :
    let extra := fun k ↦ max (initialExtra k) (orders k).moment
    let material := registeredHaarMaterial n orders trunc₀ extra
    let depth := registeredHaarDepth n orders trunc₀ extra
    let slot := rooms.registered_room_centers.choose
    let owner : M → L := fun x ↦ rooms.chart (slot x)
    let purchase := rooms.sampled_charts_at_original_points (ledger:=ledger)
      geometry charted covered bank smooth hd hsf hds hf solved
    let valueCost := purchase.choose + δ₀/2
    let rowCost := max (valueCost+δ₀/2) (valueCost+δ₀/2)
    let gate := fun r ↦ purchase.choose_spec.2 r (material r) α weightL chartPrice guard K₁
      (slopeCost r (depth r)) lowCost (highCost r (depth r)) δkernel osc
      (zero_lt_one.trans_le (costs r (depth r)).1) readerPos lowPrice
      (costs r (depth r)).2.le kernelPos motionPos bought recovery
    let entry : ℕ → Pos := fun r ↦ ⟨(gate r).2.2.choose,(gate r).2.2.choose_spec.1⟩
    let δread := min δkernel (min δ₀ (osc/2))
    let precision := min δread ((1/8)/(1+|K₁|))
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    0 < precision ∧ 0 < rowCost ∧ (∀ r, (entry r:ℝ) ≤ 1) ∧
    ∀ (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → Pos)
      (dim : ℕ) (power : Pos) (other : ℕ → SamplingLosses Unit) (required : ℕ → ℝ),
    let loss := nativeSampledMenuLoss geometry dual basis early det dim power other required
    ∀ (collar : MaterialPhaseCollar atlas geometry.window)
      (minimum : ℕ → ℝ) (rawPrice : ℕ → Pos) (conversion : Pos)
      (menu : HistoryMenu Unit Unit) (reserveFloor : HistoryFloor)
      (plan : SpatialGridPriceBook) (index : ℕ → ℕ),
    (∀ k, MenuReceipt (q:=criticalDim n-n) tensor dual basis atlas geometry collar
      orders loss minimum rawPrice conversion menu reserveFloor k (index k) plan) →
    ∀ (blocks : PhysicalTransferBlocks atlas),
    ObservedQuarticBlockPrices blocks (registeredBlockComparison plan) (registeredBlockVelocity plan) →
    ∀ (packet : ℕ → Fin 3 → ℝ≥0) (owners : ℕ → Fin 2 → ℝ≥0) (margins : ℕ → Fin 3 → Pos)
      (request : ℕ → Pos) (metric limit : ℝ) (paid common : ℕ → ℝ) (h : ℝ) (start : State)
      (F : M → Target) (regular : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ F)
      (s : Pos) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1) (c : L → Model) (hs : (s:ℝ) ≤ 1),
    let accepted := weightInitialAllowance
      (fun k ↦ min (registeredHaarRequest request entry k : ℝ) (common k)) limit
    let par := samplingAt (q:=criticalDim n-n) tensor dual basis atlas geometry plan
    let σ := (s:ℝ)*μ
    let site := fun (r : ℕ) (p : State) ↦ registeredBookSite (q:=criticalDim n-n) tensor
      dual basis atlas geometry plan blocks c s hs g F regular μ hμ unit r p
    ∀ (χ : RetainedSite n (inv.beforePulse+1) → M → ℝ)
      (strength : ℝ) (hStrength : 0 < strength) (u : M → ReferenceAmbient n)
      (height : M → CriticalEmbedding.E (inv.beforePulse+1)) (h₀ : ℝ)
      (hu : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
      (hh : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,CriticalEmbedding.E (inv.beforePulse+1)) ∞ height)
      (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,Model) 𝓘(ℝ,ReferenceAmbient n) u x))
      (door : ProjectionDoor (n:=n) f u)
      (radii : Fin inv.beforePulse → Pos) (slopes : Fin inv.beforePulse → ℝ)
      (pulseWidth : Pos) (pulseSlope : ℝ),
    let baseRecipe := innerPulseRecipe inv raw z m ρ θ ds χ ε strength weight
    let initialGraph := Reference.referenceGraph u height h₀
    let actualColumns := actualGraphColumns baseRecipe f u height h₀ hi door weak
      (fun (i : Fin 4) (x : M) _ ↦ fields.2.2.2.1 i x)
    let past := realize (n:=n) baseRecipe actualColumns initialGraph radii slopes pulseWidth pulseSlope
    ∀ (gap : ∀ j ≤ inv.beforePulse, ProjectionDoor (n:=n) (past j).F (past (j+1)).F),
    let held := 2*strength*(valueCost+lowCost)*K₁
    (∀ (stage : ℕ) (state : State) (budget : ℕ → ℝ) (order : ℕ),
      state.amplitude ≤ finiteExitCap atlas blocks budget guard hg stage →
      ‖state.low atlas c s‖ ≤ guard →
      PhysicalCorrectionOrderAt atlas c s blocks.block g F μ weightL α guard stage order state →
      ∀ x : M, let i := owner x
        let y := (s:ℝ)⁻¹ • (atlas.chart i x-c i)
        let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
        let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
        ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] HaarNrm u)
          (original : Model → HaarOutput →L[ℝ] Target)
          (change : Model → HaarOutput →L[ℝ] HaarOutput),
        let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        let fn := nativePosition ((site stage state).reference ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        let moved := carrierTransportedFrame prior fn original
        let column := (moved y).comp (change y)
        let measured := physicalMaterialShapeRow tensor μ fn moved change
        let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
        let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
        let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
        let frame := completeObservationMap labels (HaarNrm x) (frames x)
        let nominal := (frame.comp (shape mark),
          ((ContinuousLinearMap.compL ℝ HaarV HaarRaw HaarOutput) frame).comp (fast mark))
        ‖column‖ ≤ 1 ∧ (∀ v, strength⁻¹*‖v‖ ≤ ‖column v‖) ∧
        _root_.dist (measured y,fderiv ℝ measured y) nominal < precision/2) →
    ∀ outcome : RegisteredMovingOutcome (q:=criticalDim n-n) tensor dual basis atlas geometry
      collar g plan blocks loss menu index packet owners margins weightL α guard hg metric
      accepted paid common h start F regular s μ hμ unit c hs
      (nativeProtectedOrder n (depth 1)) chartPrice lowCost slopeCost highCost,
    let executed := registered_run_at_haar_depth (q:=criticalDim n-n) tensor dual basis atlas
      geometry collar g plan blocks loss menu index packet owners margins weightL α guard hg metric
      request entry limit paid common h start F regular s μ hμ unit c hs
      orders trunc₀ extra chartPrice lowCost slopeCost highCost outcome
    let first := executed.choose
    let weighted := executed.choose_spec.2.2.2.2
    0 < held ∧
    ∀ (lateCap lateWidth : ℕ → ℝ) (quota : ∀ r, 2 ≤ r → 0 < lateCap r ∧ 0 < lateWidth r),
    let continuation := weighted.choose_spec.2.2 lateCap lateWidth quota
    let tail := continuation.2.choose
    let price := nativeInstalledReferencePrice g atlas
    let K := registeredMenuMove plan
    let fee := registeredMenuError plan
    let width := fun r ↦ (par r).β
    let record := ExecutedQuarticWeights atlas c s hs blocks.block g F σ K fee width
    let clipped := fun r ↦ min (min (tail r) (common r)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let «D» := finiteExitSystem atlas c s hs blocks.block g F σ width cap guard
    (∃ H : AttainedLocalRun «D» cap guard start, H.entry 1 = 1 ∧ H.state 1 = first ∧
        (∀ k, record (stageIndex H.entry k) (H.state k) (H.state (k+1))) ∧
        PrescribedMetricWitness g (installedQuarticSeries F H.state s μ)) ∨
      ∃ (r : ℕ) (p : State) (std : «D».standard r p) (small : p.amplitude ≤ common r),
        0 < r ∧ «D».Reached (prescribedFirstEdge record start first) start r p ∧
        «D».Reached record start r p ∧
        (finiteExitSystem atlas c s hs blocks.block g F σ width (finiteExitCap atlas blocks tail guard hg) guard).Reached
          record start r p ∧
        p.width ≤ p.amplitude ^ (blockExponent r / (65/32:ℝ)) ∧
        (2 ≤ r → p.amplitude ≤ lateCap r ∧ p.width ≤ lateWidth r ∧
          p.width * p.amplitude ^ (blocks.block r).ε ≤ lateWidth r) ∧
        p.amplitude ≤ h^(65/32 : ℝ) ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧
        p.amplitude ≤ finiteExitCap atlas blocks tail guard hg r ∧ p.amplitude ≤ accepted r ∧
        p.amplitude ≤ (request r : ℝ) ∧ p.amplitude ≤ (entry r : ℝ) ∧
        p.amplitude ≤ metric ∧ ‖p.low atlas c s‖ < guard ∧
        PhysicalCorrectionOrderAt atlas c s blocks.block g F μ weightL α guard r
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) r) p ∧
        RegisteredFrozenStage tensor atlas (criticalDim n-n) c s hs g F μ (blocks.block r) r (depth r) p (par r) α
          chartPrice (slopeCost r (depth r)) lowCost (highCost r (depth r)) ∧
        QuarticFeedbackPassRows atlas blocks (nativeGridFeedbackDepth n) c s hs g F μ guard r p ∧
        IncomingReferenceRows atlas blocks.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p ∧
        FirstBlockFeedbackHessianAt atlas blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c s F r p ∧
        (¬ ∃ W, PricedQuarticWeights atlas c s hs blocks.block g F σ r (width r) p (K r) (fee r) W) ∧
        (¬ ∃ actual : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ), Nonempty (FeedbackComponentWeights
          (reachedMixedPhysicalSite atlas blocks c s hs g F regular μ hμ unit r (par r) p actual)
          (blocks.block (r+1)).grade (K r) (fee r))) ∧
        registeredSpatialReading (q:=criticalDim n-n) tensor dual basis atlas geometry plan blocks c s hs g F regular μ hμ unit
          r p collar loss menu (index r) (packet r) (owners r) (margins r) ∧
        (∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Unit),
          let base := registeredBookSite (q:=criticalDim n-n) tensor dual basis atlas geometry plan blocks c s hs g F
            regular μ hμ unit r p
          registeredTaggedReceiver (q:=criticalDim n-n) tensor dual basis plan r base phase wave
            (packet r) (owners r) (margins r) (loss r) (menu r (plan.quoteHistory r) (index r) tag)) ∧
        PhysicalCorrectionOrderAt atlas c s blocks.block g F μ weightL α guard r
          (quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r)) p ∧
        (blocks.block r).ε = blockExponent r/2048 ∧
        (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
        let w := p.width*p.amplitude^(blocks.block r).ε
        (∀ i, let ref := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
          ∀ l, 0 < l → l ≤ registeredFineNeed (M:=M) (par r)+1 →
          ∀ z ∈ atlas.observationSet c s i,
            w^l * ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) ref z‖ ≤ chartPrice+2) ∧
        let hub := site r p
        let t : Pos := ⟨33*hub.amplitude^(blockExponent r/2-blockExponent r/640),
          mul_pos (by norm_num) (Real.rpow_pos_of_pos hub.positive _)⟩
        let flightWidth : Pos := ⟨2*(t:ℝ),mul_pos (by norm_num) t.property⟩
        let Jm := max 1 (material r)
        ∀ x : M, let i := owner x
          ∃ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
          x ∈ originalCutoffBody atlas chart i ∧
          let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
          let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
          ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] HaarNrm u)
            (N : NormalMeanChart HaarV (criticalDim n-n) hub.reference (hub.chart i) hub.σ)
            (y : Model),
          y ∈ N.domain ∧ (hub.chart i).symm y = x ∧
          N.stress = tensor ∧ N.metric = (fun _ => met) ∧
          EqOn N.forcing ((integerFeedbackStressRead tensor) ∘ chartTensorField
            (hub.chart i) hub.demand.val) (Metric.closedBall y t) ∧
          Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior hub i ∧
          ∃ graph : KernelAtlasChart N.row (N.row y).ker y,
          graph.domain ⊆ N.domain ∧ graph.coordinates = (N.row y).ker.orthogonalProjectionOnto ∧
          (∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2) ∧
          let E := Metric.closedBall y (2*(t:ℝ))
          E ⊆ graph.domain ∧ E ⊆ atlas.observationSet c s i ∧
          let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
          let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
          let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
          let frame := completeObservationMap labels (HaarNrm x) (frames x)
          let nominal := (frame.comp (shape mark),
            ((ContinuousLinearMap.compL ℝ HaarV HaarRaw HaarOutput) frame).comp (fast mark))
          (∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < δread) ∧
          (∀ z ∈ E, ∀ u : HaarOutput, held⁻¹*‖u‖ ≤ ‖N.frame z u‖) ∧
          WeightedJetBound Jm flightWidth E N.row rowCost ∧
          WeightedJetBound Jm flightWidth E (fderiv ℝ N.row) rowCost ∧
          WeightedJetBound Jm flightWidth E N.frame 2 := by
  intro extra material depth slot owner purchase valueCost rowCost gate entry δread precision tensor met
  refine ⟨(gate 0).1,(gate 0).2.1,fun k ↦ (gate k).2.2.choose_spec.2.1,?_⟩
  intro early det dim power other required loss collar minimum rawPrice conversion menu reserveFloor
    plan index receipts blocks ticket packet owners margins request metric limit paid common h start
    F regular s μ hμ unit c hs accepted par σ site χ strength hStrength u height h₀ hu hh hi door
    radii slopes pulseWidth pulseSlope baseRecipe initialGraph actualColumns past gap held measured
    outcome executed first weighted
  have build := fun r ↦ (gate r).2.2.choose_spec.2.2 strength hStrength
  refine ⟨(build 0).1,?_⟩
  intro lateCap lateWidth quota continuation tail price K fee width record clipped cap «D»
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,decision⟩ := continuation.2.choose_spec
  rcases decision with success | failed
  · exact Or.inl success
  obtain ⟨r,p,std,small,strict,path,seen,originalPath,narrow,later,advanced,initialAmp,
    atCap,entered,accepted₁,asked,earlyEnough,metric₁,low,source,frozen,pass,incoming,
    hessian,unpriced,missing,reading,tagged⟩ := failed
  have exponent := (ticket.prices r).2.1
  have matched : allQuarticOrders blocks (nativeGridFeedbackDepth n) r =
      quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r) :=
    congrArg (fun k ↦ quarticFeedbackOrder k (nativeGridFeedbackDepth n r))
      (ticket.prices (r+1)).1
  have transport : PhysicalCorrectionOrderAt atlas c s blocks.block g F μ weightL α guard r
      (quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r)) p :=
    Eq.mp (congrArg (fun order ↦ PhysicalCorrectionOrderAt atlas c s blocks.block g F μ
      weightL α guard r order p) matched) source
  refine Or.inr ⟨r,p,std,small,strict,path,seen,originalPath,narrow,later,advanced,initialAmp,
    atCap,entered,accepted₁,asked,earlyEnough,metric₁,low,source,frozen,pass,incoming,
    hessian,unpriced,missing,reading,tagged,transport,exponent,(ticket.prices r).1,?_⟩
  intro w
  refine ⟨?_,?_⟩
  · intro i ref l pl hl z hz
    have high := measured_depth_from_receipt geometry dual basis early det dim power other
      required collar (receipts r) trunc₀ initialExtra
    exact (frozen.choose_spec.2.2.1 i).1 l pl (hl.trans high) z hz
  · intro hub t flightWidth Jm
    have observed := measured r p tail (allQuarticOrders blocks (nativeGridFeedbackDepth n) r)
      entered low.le source
    exact (build r).2 blocks c s hs F regular μ hμ unit
      (allQuarticOrders blocks (nativeGridFeedbackDepth n) r) p earlyEnough source std exponent
      (par r) (depth r) ((registered_haar_depth_spec n orders trunc₀ extra).2 r).2.2 frozen
      χ strength u height h₀ hu hh hi door radii slopes pulseWidth pulseSlope gap observed

#print axioms registered_measured_haar_outcome

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1 SpatialGridPriceBook
section InstalledObservation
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
private local instance measuredOldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance measuredOldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance measuredOldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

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

local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "HaarV" => StressCoordinateModel n
local notation "HaarRaw" => (CriticalEmbedding.E («D».beforePulse+1) × ReferenceAmbient n)
local notation "HaarOutput" => CriticalEmbedding.E (criticalDim n-n)

/-- Use the elected signed templates and the actual curvature offer
through the history and first edge. The graph and prefix measurements
here are those selected by the paid run. The second gate for mixed
returns sees the very same menu and sample count. -/
theorem registered_installed_measured_dichotomy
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
    let angular₁ := angular.choose_spec.choose_spec
    let freq := angular₁.choose
    let freqPos := angular₁.choose_spec.choose
    let angular₂ := angular₁.choose_spec.choose_spec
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
    let invoice := fun k ↦ native_sampled_mixed_source atlas windows dualₚ axesₚ k
      (material k) (detPrice k) α L rowCost (inversePaid (material k)) freq freqPos.le
      ((registered_haar_depth_spec n orders trunc₀ extra).2 k).2.1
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
    let batches := record.2.2.2
    let blocks := batches.choose
    let payment := batches.choose_spec
    let reserve := payment.2.2.2.2.2
    let limit := reserve.choose
    let hlim := reserve.choose_spec.choose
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
    let heldQuote := fineData.2.2.2.2.2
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
    ∀ (ratioCap : ℝ) (hRatio : 0 < ratioCap) (amplitudeCap : ℝ) (hAmp : 0 < amplitudeCap),
    let ratios := weighted.choose_spec.2 ratioCap hRatio amplitudeCap hAmp
    let pulses := ratios.choose_spec.2.2
    let amplitudes := pulses.choose_spec.2
    let feeBound := amplitudes.choose_spec.2.2.2
    ∀ (a : ℝ) (ha : a ∈ Ioo (0:ℝ) amplitudes.choose),
    let launched := feeBound.choose_spec.2 a ha
    let originalMap := launched.choose_spec.2
    let placement := originalMap.choose_spec
    let installed := placement.choose_spec
    let seeds := installed.choose_spec.choose_spec
    let carried := seeds.choose_spec
    ∀ (bound : ℝ) (hbound : 0 < bound),
    let installedWidths := carried bound hbound
    let widths := installedWidths.choose_spec.2.2.2
    let pulsesAt := widths.choose_spec
    let ends := pulsesAt.choose_spec
    let doors := ends.choose_spec.2
    let installation := doors.choose_spec
    let starts := installation.2.2
    let performed := starts.choose_spec.2.2.2.2.1
    let τ := ratios.choose
    let t₀ := pulses.choose
    let e := ends.choose
    let μ := a*totalRatio τ t₀
    let pWidth := pulsesAt.choose
    let F := registeredInstalledTerminal (hh:=hh) (place:=placement.choose) (seed:=seed)
      (q:=q) (spray:=spray) (ratios:=fun i : Fin «D».beforePulse ↦ prefixRatio t₀ i.castSucc)
      (rp:=prefixRatio t₀ (Fin.last «D».beforePulse)) (rt:=totalRatio τ t₀) (strength:=held)
      (width:=widths.choose) (pulseWidth:=pWidth) (terminalWidth:=e) (doors:=doors.choose)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    let reg := starts.choose.1
    let smallEnd := installation.2.1
    let hμ := installed.choose
    let unit := installed.choose_spec.choose
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    let labels := inventoryMeasuredRowNames «D»
    let slot := cover.registered_room_centers.choose
    let atChart := fun x ↦ cover.chart (slot x)
    let baseRecipe := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
    let framePrice := 2*held*(valueCost+lowCost)*K
    0 < framePrice ∧
    ∀ c : «ι» → Model,
    let observed := performed c smallEnd
    let executed := registered_run_at_haar_depth (q:=criticalDim n-n)
      tensor dualₚ axesₚ atlas windows support g plan blocks loss menu
      index packet owner gap L exponent guard hg metric request₁ entry limit paidRun common h start
      F reg e μ hμ unit c smallEnd orders trunc₀ extra chartPrice lowCost slopeCost highCost observed.2
    let first := executed.choose
    let weights := executed.choose_spec.2.2.2.2
    let par := samplingAt (q:=criticalDim n-n) tensor dualₚ axesₚ atlas windows plan
    let σ := (e:ℝ)*μ
    let site := fun (r : ℕ) (p : State) ↦ registeredBookSite (q:=criticalDim n-n) tensor
      dualₚ axesₚ atlas windows plan blocks c e smallEnd g F reg μ hμ unit r p
    ∀ (lateCap lateWidth : ℕ → ℝ) (quota : ∀ r, 2 ≤ r → 0 < lateCap r ∧ 0 < lateWidth r),
    let continuation := weights.choose_spec.2.2 lateCap lateWidth quota
    let tail := continuation.2.choose
    let price := nativeInstalledReferencePrice g atlas
    let menuMoves := registeredMenuMove plan
    let fee := registeredMenuError plan
    let width := fun r ↦ (par r).β
    let executionRecord := ExecutedQuarticWeights atlas c e smallEnd blocks.block g F σ menuMoves fee width
    let clipped := fun r ↦ min (min (tail r) (common r)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let system := finiteExitSystem atlas c e smallEnd blocks.block g F σ width cap guard
    (∃ H : AttainedLocalRun system cap guard start, H.entry 1 = 1 ∧ H.state 1 = first ∧
        (∀ k, executionRecord (stageIndex H.entry k) (H.state k) (H.state (k+1))) ∧
        PrescribedMetricWitness g (installedQuarticSeries F H.state e μ)) ∨
      ∃ (r : ℕ) (p : State) (std : system.standard r p) (small : p.amplitude ≤ common r),
        0 < r ∧ system.Reached (prescribedFirstEdge executionRecord start first) start r p ∧
        system.Reached executionRecord start r p ∧
        (finiteExitSystem atlas c e smallEnd blocks.block g F σ width (finiteExitCap atlas blocks tail guard hg) guard).Reached
          executionRecord start r p ∧
        p.width ≤ p.amplitude ^ (blockExponent r / (65/32:ℝ)) ∧
        (2 ≤ r → p.amplitude ≤ lateCap r ∧ p.width ≤ lateWidth r ∧
          p.width * p.amplitude ^ (blocks.block r).ε ≤ lateWidth r) ∧
        p.amplitude ≤ h^(65/32 : ℝ) ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧
        p.amplitude ≤ finiteExitCap atlas blocks tail guard hg r ∧ p.amplitude ≤ accepted r ∧
        p.amplitude ≤ min (request₀ r:ℝ) (mixedGate r).choose ∧ p.amplitude ≤ (entry r : ℝ) ∧
        p.amplitude ≤ metric ∧ ‖p.low atlas c e‖ < guard ∧
        PhysicalCorrectionOrderAt atlas c e blocks.block g F μ L α guard r
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) r) p ∧
        RegisteredFrozenStage tensor atlas (criticalDim n-n) c e smallEnd g F μ (blocks.block r) r (depth r) p (par r) α
          chartPrice (slopeCost r (depth r)) lowCost (highCost r (depth r)) ∧
        QuarticFeedbackPassRows atlas blocks (nativeGridFeedbackDepth n) c e smallEnd g F μ guard r p ∧
        IncomingReferenceRows atlas blocks.block c e F (fun _ _ ↦ price) (fun _ _ ↦ price) r p ∧
        FirstBlockFeedbackHessianAt atlas blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c e F r p ∧
        (¬ ∃ W, PricedQuarticWeights atlas c e smallEnd blocks.block g F σ r (width r) p (menuMoves r) (fee r) W) ∧
        (¬ ∃ actual : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ), Nonempty (FeedbackComponentWeights
          (reachedMixedPhysicalSite atlas blocks c e smallEnd g F reg μ hμ unit r (par r) p actual)
          (blocks.block (r+1)).grade (menuMoves r) (fee r))) ∧
        registeredSpatialReading (q:=criticalDim n-n) tensor dualₚ axesₚ atlas windows plan blocks c e smallEnd g F reg μ hμ unit
          r p support loss menu (index r) (packet r) (owner r) (gap r) ∧
        (∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Unit),
          let base := registeredBookSite (q:=criticalDim n-n) tensor dualₚ axesₚ atlas windows plan blocks c e smallEnd g F
            reg μ hμ unit r p
          registeredTaggedReceiver (q:=criticalDim n-n) tensor dualₚ axesₚ plan r base phase wave
            (packet r) (owner r) (gap r) (loss r) (menu r (plan.quoteHistory r) (index r) tag)) ∧
        PhysicalCorrectionOrderAt atlas c e blocks.block g F μ L α guard r
          (quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r)) p ∧
        (blocks.block r).ε = blockExponent r/2048 ∧
        (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
        let w := p.width*p.amplitude^(blocks.block r).ε
        (∀ i, let ref := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) e
          ∀ l, 0 < l → l ≤ registeredFineNeed (M:=M) (par r)+1 →
          ∀ z ∈ atlas.observationSet c e i,
            w^l * ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) ref z‖ ≤ chartPrice+2) ∧
        let hub := site r p
        let t : Pos := ⟨33*hub.amplitude^(blockExponent r/2-blockExponent r/640),
          mul_pos (by norm_num) (Real.rpow_pos_of_pos hub.positive _)⟩
        let flightWidth : Pos := ⟨2*(t:ℝ),mul_pos (by norm_num) t.property⟩
        let Jm := max 1 (material r)
        ∀ x : M, let i := atChart x
          ∃ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
          x ∈ originalCutoffBody atlas chart i ∧
          let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
          let time := (pWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
          ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
            (N : NormalMeanChart HaarV (criticalDim n-n) hub.reference (hub.chart i) hub.σ)
            (y : Model),
          y ∈ N.domain ∧ (hub.chart i).symm y = x ∧
          N.stress = tensor ∧ N.metric = (fun _ => met) ∧
          EqOn N.forcing ((integerFeedbackStressRead tensor) ∘ chartTensorField
            (hub.chart i) hub.demand.val) (Metric.closedBall y t) ∧
          Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior hub i ∧
          ∃ graph : KernelAtlasChart N.row (N.row y).ker y,
          graph.domain ⊆ N.domain ∧ graph.coordinates = (N.row y).ker.orthogonalProjectionOnto ∧
          (∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2) ∧
          let E := Metric.closedBall y (2*(t:ℝ))
          E ⊆ graph.domain ∧ E ⊆ atlas.observationSet c e i ∧
          let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
          let shape := nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ ↦ 1) B spray q (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
          let fast := nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ ↦ 1) B spray q (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
          let frame := completeObservationMap labels (Nrm x) (frames x)
          let nominal := (frame.comp (shape mark),
            ((ContinuousLinearMap.compL ℝ HaarV HaarRaw HaarOutput) frame).comp (fast mark))
          (∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < δread) ∧
          (∀ z ∈ E, ∀ u : HaarOutput, framePrice⁻¹*‖u‖ ≤ ‖N.frame z u‖) ∧
          WeightedJetBound Jm flightWidth E N.row rowCost ∧
          WeightedJetBound Jm flightWidth E (fderiv ℝ N.row) rowCost ∧
          WeightedJetBound Jm flightWidth E N.frame 2 := by
  intro R hR large original ledger shell signed δ₁ anchored bank bankSpec angular angular₁ freq
    freqPos angular₂ invTable inversePaid dims dim power relative readers₀ readers₁ K readerPos
    bought unitSize motionPrice osc oscPos whole kernelPrice δkernel kernelPos rank recovery δread
    precision precisionPos fit centers cap₂ early capPos earlyRates detPrice otherLoss required
    floor rawRate conversion trunc₀ initialExtra det loss minimum booked orders extra material
    depth requested order geometry collar charge chartQuote chartPrice motion L exponent guard hg
    motionSpec costs lowCost slopeCost highCost costSpec metric mpos metricSpec offered α chosen
    cover menuAt atPoints base valueCost rowCost gate entry sheets layouts counts invoice proposal₀
    reserveFloor proposal menu taken plan purchased identifiers index record batches blocks payment
    reserve limit hlim packet owner gap request₀ mixedGate request₁ request run common commonPos
    submit req accepted acceptPos ask positive paidRun paidPos h spec start accuracy fine fineData
    heldQuote held largeHeld forFrame paidLower paidStages paidColumn paidFund history selectedFees
    paidBill weighted ratioCap hRatio amplitudeCap hAmp ratios pulses amplitudes feeBound a ha
    launched originalMap placement installed seeds carried bound hbound installedWidths widths
    pulsesAt ends doors installation starts performed τ t₀ e μ pWidth F reg smallEnd hμ unit tensor
    met labels slot atChart baseRecipe framePrice
  have hHeld : 0 < held := zero_lt_one.trans_le (heldQuote.choose_spec.1.trans largeHeld)
  have hdFrame : 0 < framePrice :=
    ((gate 0).2.2.choose_spec.2.2 held hHeld).1
  refine ⟨hdFrame,?_⟩
  intro c
  have fromCover := registered_measured_haar_outcome (ledger:=ledger) cover windows charts covered
    bank fields.1 hd hflag hsite rawSmooth solve.2.1 dualₚ axesₚ α L chartPrice guard K
    lowCost δkernel osc hg readerPos costs.choose_spec.1.le slopeCost highCost costSpec.1
    kernelPos oscPos bought recovery orders trunc₀ initialExtra
  have onRun := fromCover.2.2.2 earlyRates det dim power otherLoss required support
    minimum rawRate conversion menu reserveFloor plan index record.1 blocks payment.1
    packet owner gap request₁ metric limit paidRun common h start F reg e μ hμ unit c smallEnd
  let initialError := starts.choose_spec.2.2.2.2.2.2.2
  let paidPrefix := initialError.choose_spec.2.2
  let roomWindows := paidPrefix.choose_spec.2.2
  have centerRead := roomWindows.choose_spec.2.2.2 c smallEnd
  let slopes := fun i : Fin «D».beforePulse ↦ a*prefixRatio t₀ i.castSucc
  have closed := onRun χ held hHeld originalMap.choose (inventoryHeight «D» height)
    s placement.choose.smooth (inventoryHeight_smooth «D» hh)
    placement.choose.immersive placement.choose.door widths.choose slopes pWidth
    (a*prefixRatio t₀ (Fin.last «D».beforePulse)) doors.choose
    centerRead (performed c smallEnd).2
  exact closed.2

#print axioms registered_installed_measured_dichotomy

end InstalledObservation
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
