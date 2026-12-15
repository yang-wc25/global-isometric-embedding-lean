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
end
