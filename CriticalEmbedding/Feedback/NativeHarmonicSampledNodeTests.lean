import CriticalEmbedding.Coefficients.NativeRegisteredMeasuredCenter
import CriticalEmbedding.Coefficients.NativeRegisteredRoomCenters
import CriticalEmbedding.Coefficients.NativeRegisteredExecutedRun
import CriticalEmbedding.Coefficients.NativeRegisteredInterpolatedRows
import CriticalEmbedding.Feedback.NativeRegisteredMeasuredGram
import CriticalEmbedding.Feedback.NativeHarmonicSampledMixedSource
import CriticalEmbedding.Feedback.NativeHarmonicSampledHaar
import CriticalEmbedding.Feedback.NativeHarmonicRecoveredHaar
import CriticalEmbedding.Coefficients.NativeRegisteredOffsetJets
import CriticalEmbedding.Feedback.FineAngularElection
import CriticalEmbedding.Feedback.RegisteredTickets
import CriticalEmbedding.Feedback.RadialReconstruction

/-!
# Simultaneous node tests on the two fine grids

Use the chosen signed menu throughout. The finite labels bound both
the number of sheets and the old angular arity of each active room.
At the chosen degree this fixes the common number of nodes and its
Haar rejection allowance before a tariff is submitted. The detector
then pays the sum of the three actual inverse gains. The center
comparisons and all frequency tests read the same selected nodes.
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
local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
section Quadratic
open Metric

local notation "X" => CriticalEmbedding.E n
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
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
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

variable {labels : Fin (criticalDim n-n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {ledger : OriginalTerminalTemplates (names:=labels) (atlas:=atlas) (g:=g) (spray:=spray)
    (q:=parameter) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
    (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k ↦ nativeSamplingUnitBall k) shellRadius}

open Convergence.RegisteredGridSpectrum


private theorem sampled_outer_windows (shell : ledger.originalOuterShell) :
    (∀ i side room, (ledger.template i side room).QuadraticWindows) ∧
    (∀ i side room, (ledger.template i side room).ShapePivotRadius (2*shellRadius)) := by
  obtain ⟨R,hR,large,eq,identical,quadratic⟩ := shell
  subst shellRadius
  have same := eq_of_heq identical
  subst ledger
  constructor
  · intro i side room
    exact (large.template i side room).quadraticWindows_smaller (quadratic i side room)
      _ (half_pos hR) (half_le_self hR.le)
  · intro i side room
    rw [show 2*(R/2) = R by ring]
    exact (large.template i side room).shapePivotRadius_smaller (quadratic i side room)
      _ (half_pos hR) (half_le_self hR.le)

/-- The anchors are arguments before the exponent and loss are chosen.
The three inverse purchases use one common determinant test. On entry
the packet rules are provided, with the spectral and cluster tests
evaluated at their genuine two-grid draws. Only the earlier cover
supplies buffered placement. The selected cover uses its own phase
layout and actual velocity windows. -/
theorem NativeSampledQuadraticReadings.on_chosen_nodes
    (shell : ledger.originalOuterShell) (geometry : MixedPriceGeometry atlas)
    (covectors : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius} (bank : ledger.Anchors δ₀ positive tiny)
    (dimensional : 2 ≤ n)
    (A δₐ : ℝ) (one : 1 ≤ A) (δpos : 0 < δₐ) (compare : ChargedAtlasComparisonNear atlas geometry δₐ A)
    (carry : ∀ o, tsupport (atlas.part o) ⊆ geometry.window o)
    (charted : ∀ o, (atlas.chart o).toPartialEquiv = extChartAt 𝓘(ℝ,X) (chart o))
    (covered : ∀ o, originalCutoffBody atlas chart o ⊆ interior (geometry.window o)) :
    ∃ (dim : ℕ) (power : Pos), 0 < dim ∧
    ∀ (earlyRates : ℕ → Fin 3 → MixedInverseRates) (detPrice : ℕ → Pos)
      (otherLoss : ℕ → SamplingLosses Unit) (required : ℕ → ℝ),
    let det := fun k (_ : Fin 3) => detPrice k
    let request := nativeSampledMenuLoss geometry covectors basis earlyRates det dim power otherLoss required
    ∀ (orders : ℕ → SamplingOrders),
    let sheets := ∑ i : L, Fintype.card (bank.Label i true)
    let layouts := fun k => finite_radial_moment_layouts sheets bank.momentArityBound (orders k).angle
    let counts := fun k => (layouts k).choose
    let allowances := fun k => (layouts k).choose_spec.2.choose
    let speeds := fun k => (layouts k).choose_spec.2.choose_spec.2.choose
    (∀ k, 0 < counts k ∧ 0 < allowances k ∧ 0 < speeds k) ∧
    ∀ (proposal₀ : HistoryMenu Unit Unit) (collar : MaterialPhaseCollar atlas geometry.window)
    (minimum : ℕ → ℝ) (rawPrice : ℕ → Pos) (metric : Pos) (reserveFloor : HistoryFloor)
    (trunc₀ extra : ℕ → ℕ) (α : Pos)
    (weightL rowCost inverseCost floor freq : ℝ) (lower : 0 < floor) (high : 0 ≤ freq) (jointFee : ℕ → ℝ≥0),
    let proposal : HistoryMenu Unit Unit := fun k past index label =>
      { proposal₀ k past index label with
        multiplicity := physicalMaterialOverlap (n:=n) M L*sheets
        nodes := counts k }
    let full := fun k => quarticFeedbackOrder (samplingGrade k) (nativeGridFeedbackDepth n k)
    let reserve := fun k => max (extra k) (full k)
    let materialAt := nativeSampledMaterialOrder n orders trunc₀ reserve
    let enough : ∀ k, full k ≤ materialAt k := fun k =>
      (le_max_right (extra k) (full k)).trans (le_max_left (reserve k) _)
    let offer := fun k => native_sampled_mixed_source.{0,0,uM,uM,uL,_,_}
      atlas geometry covectors basis
      k (materialAt k) (detPrice k) α weightL rowCost inverseCost freq high (enough k)
    let menu : HistoryMenu Unit Unit := fun k past index label =>
      { proposal k past index label with
        inverse := (offer k).choose
        kernel := (offer k).choose_spec.choose
        determinant := fun _ => detPrice k }
    let charge := fun k => (offer k).choose_spec.choose_spec.choose
    ∀ (stage : ℕ) (spatial : SpatialGridPriceBook) (index₀ : ℕ),
    MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis
      atlas geometry collar orders request minimum rawPrice metric menu reserveFloor stage index₀ spatial →
    let material := materialAt stage
    let target := (orders stage).moment
    let degree := (orders stage).angle
    ∀ (positionPrice Bβ mass total : ℝ)
    (visitFee solution : Fin (2*nativeGridFeedbackDepth n stage+1+1) → ℝ)
    (old err : Pos) (comparison : ℝ) (limit : Pos) (bound packetTotal : ℝ≥0)
    (control : NativeSampledQuadraticReadings (ledger:=ledger) (parameter:=parameter)
      (dim:=dim) (target:=target) (material:=material) (degree:=degree) (power:=power)
      shell geometry covectors basis (spatial.seed stage) (spatial.inverse stage) (spatial.kernel stage)
      floor freq α weightL rowCost inverseCost positionPrice Bβ mass total lower high
      (samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis atlas geometry spatial stage)
      visitFee solution old err comparison limit bound packetTotal)
    (laterPacket : Fin 2 → ℝ≥0) (laterOwner : Fin 1 → ℝ≥0) (laterMargin : Fin 2 → Pos),
    let packetsDue : Fin 3 → ℝ≥0 := Fin.cases packetTotal laterPacket
    let ownersDue : Fin 2 → ℝ≥0 := Fin.cases bound laterOwner
    let margins : Fin 3 → Pos := Fin.cases ⟨1/80,by norm_num⟩ laterMargin
    let price := menu stage (spatial.quoteHistory stage) index₀ ()
    let rawCost := spatial.seed stage
    let inverse := spatial.inverse stage
    let kernel := spatial.kernel stage
    let par := samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis atlas
      geometry spatial stage
    let grade₀ := Checks.outputGrade (blockExponent (stage+1))
    let initialRates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let costs := rawCost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage grade₀
    let cG := (α:ℝ)^2
    let G₀ := max weightL 1
    let B₁ := rowCost+1
    let invoice := registeredMaterialInversePrice n material rowCost inverseCost
    let depth := nativeGridFeedbackDepth n stage
    let r := 2*depth
    let J := quarticFeedbackBase grade₀ depth 0+3
    let J₀ := quarticFeedbackSourceOrder grade₀ depth 0
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let fees := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)
      floor freq lower high).choose
    let cap := fun m => (OriginalTerminalTemplates.originalOuterShell.registered_profiles_cost
      (parameter:=parameter) (cbk:=ledger) shell m ids fees freq invoice).choose
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    let N := registeredFineMoments par
    let slots := registeredFineSlots ids
    let grade := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J
    let need := grade (r+1+1+1)
    let initial := ∑ q ∈ registeredPrimaryRectangles slots N J (r+1+1) 0,
      registeredVacuumPrice n floor freq q.1 q.2
    let visit := fun i : ℕ => grade (r+1+1-i)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power)) : ℝ)
    let core := fun l => nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart l) tensor g
        (originalCutoffBody atlas chart l)
    let budget := RegisteredHermiteBudget ids 7 J (r+1) par dim power target material degree
    ∀ originalEntry : Pos, ∃ entry : Pos, (entry:ℝ) ≤ originalEntry ∧ (entry:ℝ) ≤ limit ∧
    ∀ (c : L → X) (s : Pos) (small : (s:ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
      (F : M → Target) (regular : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Target) ∞ F)
      (μ low : ℝ) (hp : 0 < μ) (unit : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ entry →
      PhysicalCorrectionOrderAt atlas c s blocks g F μ weightL α low stage (full stage) state →
      PhysicalIterationStandard atlas c s small blocks g F ((s:ℝ)*μ) stage state →
      (blocks stage).ε = blockExponent stage/2048 →
      let site := physicalMixedSite atlas geometry c s small (blocks stage) g F regular μ hp unit
        stage par.β par.beta_pos.le par.fine_width state
        (fun (_ : L) (_ : Letter) (_ : Model) => 0) (fun _ _ => 1)
      let radius := shellRadius*site.amplitude^par.β
    ∀ {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=criticalDim n-n) site (owner y) tensor met
        (nativeRadialLaws (fun (_ : core (owner y)) k ↦ (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : core (owner y)) k ↦ nativeSamplingUnitBall k)) radius y)
      (part : ReachedGaussianPartition rooms),
      ∀ (traces : ∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true),
      (∀ l : ↥part.labels, (rooms l.val).packet.PolynomialGaussianBounds radius floor freq) →
      (∀ phase wave, registeredTaggedReceiver (q:=criticalDim n-n) tensor covectors basis spatial
        stage site phase wave packetsDue ownersDue margins (request stage) price) →
      ∀ {τ : ℝ} (w : Pos), (w:ℝ) = τ/128 →
      (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
      part.PhysicalBumps rooms w →
      (∀ x, (rooms x).radius = τ/4) → (∀ x, part.width x = (rooms x).radius/2) →
      (∀ x, RegisteredMaterialWindow true (rooms x).normal (rooms x).packet.window
        (rooms x).center τ τ material rowCost inverseCost) →
      (∀ x, RegisteredOffsetMap (site.G ∘ ((site.chart (owner x)).symm : X → M))
        need w (rooms x).active cG G₀) →
      (∀ x, ∀ y ∈ (rooms x).normal.domain, Injective (fderiv ℝ
        (site.reference ∘ ((site.chart (owner x)).symm : X → M)) y)) →
      ∀ order : ℕ,
      let x := blockExponent stage+2*par.β
      let spacing : Pos := ⟨Real.sqrt (site.amplitude^x)*site.amplitude^par.β,
        mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
          (Real.rpow_pos_of_pos site.positive _)⟩
      let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
      let C₁ := A*factor
      let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
      let halo := span*site.amplitude^(blockExponent stage/2-par.β)
      let nodeCount := counts stage
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      (∀ i a, part.admitsBand rooms order par x site.amplitude i a) →
      (∀ i : ↥part.labels, ∀ T ⊆ (rooms i.val).packet.window,
        (rooms i.val).packet.JointCoefficientPrice material w T (jointFee stage)) →
      ∃ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
      ∃ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
      (∀ i, RadialMomentStrata (arity i) degree nodeCount (allowances stage) ∧
        Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt nodeCount ≤ speeds stage) ∧
      ∃ packets : ∀ _ : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i spacing,
          RadialFixedMomentPacket (arity v.1) degree nodeCount,
      let Key := Σ _ : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i spacing × Fin nodeCount
      let center := fun a : Key => physicalLatticeSite (spacing:ℝ) a.2.2.1.2.val
      let zone := chargedVisibleClusterZone site.chart (fun a : Key => owner a.2.1.val)
        center (fun a => (rooms a.2.1.val).packet.window) halo
      let ratio := fun a : Key => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
        (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
          (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) ∧
      let own := fun a : Key => owner a.2.1.val
      let ref := fun a k => site.chart (own k) ((site.chart (own a)).symm (center a))
      let sheet := fun a : Key => (traces a.2.1.val).registered_sheet (anchors:=bank) a.2.2.1.1
      ∃ coords : Key → Key → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X,
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k => if a=k then idv else
        if ‖(coords a k).symm.toContinuousLinearMap‖ ≤ chargedReferenceJacobianPrice atlas geometry
          then coords a k else idv
      let frequencyRead := fun a k => if ref a k ∈ (rooms k.2.1.val).packet.window then
        fun t : radialMomentBody (arity k.2.1) =>
          chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
        else fun _ => 0
      let read := fun a k => frequencyRead a k (draw k)
      let clock := fun t : Bool => if t then site.amplitude^(blockExponent stage+2*par.β)
        else site.amplitude^blockExponent stage
      (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key),
        (some sg,letters) ∈ registeredClusterTests zone →
          let word := quarticOccurrenceWord sg letters
          let fast := decide (∃ _k ∈ word.support, true = true)
          ∃ a ∈ word.support, ∃ visible : ref a a ∈ (rooms a.2.1.val).packet.window,
            let frame := (rooms a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
            charge stage*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor covectors basis
              ((rooms a.2.1.val).normal.row (ref a a)) frame
              (∑ k ∈ word.support, ((word k:ℝ)*(clock fast/clock true)) • read a k)).det|) ∧
      let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i spacing)).symm
      let atoms := fun i k => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
        (packets 0 ⟨i,index i k⟩)
      let layout := Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i spacing))),
        Fin 1 × Fin nodeCount
      let ticket := registered_actual_ticket (fun i => part.chargedGridIndex rooms i spacing) nodeCount
      let d₀ : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage+2*par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i spacing)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
      ∀ (fresh revised : Family),
      let prior : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩
      let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms revised (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩
      let countEq : W.weight.count = Fintype.card layout := rfl
      ∀ (src₀ : Fin W.weight.count → FixedGaussianMaterial site)
        (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
      let phase := chargedPhaseRegister src₀ other
      let wave := chargedWaveRegister W.weight.count d₀ later
      let actual := site.withMaterialPhases (chargedPhaseRegister src₀ other) wave
      let geo := fun a : Fin W.weight.count =>
        part.chargedGridPhaseData rooms order spacing d₀ atoms (Fin.cast countEq a)
      let groups := fun a : Fin W.weight.count =>
        part.chargedGridRoom rooms order spacing atoms (Fin.cast countEq a)
      ∀ (original : MixedPrimaryCover actual prior),
      part.ChargedBufferedLayout rooms original src₀ geo groups →
      ∀ (cover : MixedPrimaryCover actual W), ChargedPhaseLayout cover src₀ geo →
      let h := site.amplitude
      let mesh : Pos := ⟨Real.sqrt (h^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let reach := Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/h^par.β))
      (∀ a, original.body a ⊆ Metric.closedBall (geo a).2.1 reach) →
      (∃ chosen : PrimaryFeedbackComponents actual grade₀ 1 1, chosen.selected = W) →
      cover.countRate = original.countRate → cover.loss = original.loss →
      original.countRate = costs.primaryCount.coefficient →
      (original.loss:ℝ) = (costs.primaryCount.loss:ℝ)*(par.β+par.η) →
      (∀ k : Fin 3, ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let width : Pos := ⟨Real.sqrt (h^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ a, ∀ z ∈ site.obs a, actual.observedVelocityWindow W a
          (quarticFeedbackSourceOrder grade₀ depth k) width costs.primary (par.β+par.η) 0 z) →
      ∀ (origins : L → X) (box : Finset (Fin n → ℤ))
        (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
          gridCardinalStencil (nativeChart (site.chart a) (origins a) mesh z) ⊆ box),
      let Cells := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
      let cellIndex := fun c : ↥Cells ↦ c.val.2
      let cellChart := fun c : ↥Cells ↦ c.val.1
      let partition := physicalGridPartition site.atlas site.center site.scale origins mesh box stencil
      let inside : ∀ c, tsupport (partition c) ⊆ (site.chart (cellChart c)).source :=
        fun c ↦ ((physicalGridPartition_spec site.atlas site.center site.scale origins mesh
          box stencil).2.2.2 c).trans (site.atlas.subordinate (cellChart c))
      registeredRoomPalettes site phase wave cover cellChart partition inside
        (fun c ↦ registeredWideWindow site origins mesh (cellChart c) (cellIndex c)) →
      let grid := secondPriceGrid actual W cover cellChart partition inside
      (∀ T : Set M, W.occupiedLetters T ⊆ prior.occupiedLetters
        (returnSourceRegion
          (fun t : ↥Cells => tsupport (physicalGridMask atlas c s origins mesh (cellChart t) (cellIndex t)))
          (fun t => registeredWideWindow site origins mesh (cellChart t) (cellIndex t)) T)) →
      ∀ (normal : MaterialGridMeanData (q:=criticalDim n-n) tensor covectors basis site
        phase wave stage grade₀ initialRates rawCost W W W 0),
      (∃ cut : ↥Cells → M → ℝ, ∀ a : Fin grid.count,
      let cell := mixedGridCell grid.labels a
      let origin := cellChart cell
      let V₀ := (site.chart origin).symm '' ball
        (nativeGridCenter (origins origin) mesh (cellIndex cell)) (materialGridRadius n mesh)
      let mask := physicalGridMask site.atlas site.center site.scale origins mesh origin (cellIndex cell)
      let plateau := cut cell
      ∀ slot : Fin W.weight.count,
      Sum.inl slot.val ∈ (mixedGridLabel grid.labels a).support →
      let key : Key := ⟨0,ticket.symm (Fin.cast countEq slot)⟩
      let l := key.2.1
      let j := key.2.2.1.1
      let c := (src₀ slot).center
      let R := rooms l.val
      let P := R.packet
      let N₁ := R.normal
      let o := owner l.val
      let ob := site.chart o
      let mark := radialMomentCommonRead P.sheet P.arity (arity l) (selected l) (draw key)
      let t := P.key j mark
      RegisteredActualOwnerPrice site (need+1) mesh V₀ mask plateau o ∧
      ∃ anchor ∈ tsupport mask,
      RegisteredActualProjectionWindow site par w o R.center (part.width l.val) P.window V₀ mask anchor ∧
      RegisteredActualSlotMomentBound site par comparison (blockExponent stage+2*par.β)
        c (ob anchor) ∧
      let count := h^(-(4*C₀*(par.β+par.η)))
      let rate := costs.primary
      ∃ (initialBill coefficient mag : ℝ), 0 ≤ mag ∧ mag ≤ h^((n:ℝ)*par.β/2)*mass ∧
      RegisteredActualDoubleRowPrices site (chargedPhaseRegister src₀ other) wave W par
        J₀ (need+1) slot o mask anchor rate ∧
      (∃ room : c ∈ P.window,
        R.RegisteredActualInitialVisits par W src₀ other wave slot mask plateau anchor rate
          J₀ (need+1) J₀ B₁ invoice c d₀ 1 floor freq (h^par.η) lower high j room t
          initialBill comparison coefficient J (r+1) dim power target material degree visit
          (purchasedVisitBill par visitFee solution initial h (registeredPrimaryWidth d₀))
          positionPrice (ledger.originalOuterShell ∧ budget) (need+1) cG G₀ Bβ (min total count) mag ∧
        P.RegisteredActualProfilePrices j c room t (P.registered_visit_basis c room).toBasis
          (h^par.η) ids fees h par.η cap)) →
      nativeSampledSecondResult (q:=criticalDim n-n) tensor covectors basis site phase wave
        stage spatial origins mesh cellIndex cover cellChart partition inside
        packetsDue ownersDue margins normal ∧
      nativeSampledPacketFailure (q:=criticalDim n-n) tensor covectors basis site phase wave
        stage spatial origins mesh cellIndex cover cellChart partition inside
        packetsDue ownersDue margins normal := by
  have gates := sampled_outer_windows (ledger:=ledger) shell
  obtain ⟨ε₀,thin,mₑ,dim,hm,hd,positivePower,buy⟩ :=
    bank.exists_charged_mixed_grid_packets_full_late_gain covectors basis gates.1 gates.2 dimensional
  let power : Pos := ⟨min (1/(2*(mₑ:ℝ))) (1/(4*(n:ℝ))),positivePower⟩
  refine ⟨dim,power,hd,?_⟩
  intro earlyRates detPrice otherLoss required det request orders sheets layouts counts allowances speeds
  have positiveLayouts (k : ℕ) : 0 < counts k ∧ 0 < allowances k ∧ 0 < speeds k :=
    ⟨(layouts k).choose_spec.1,(layouts k).choose_spec.2.choose_spec.1,
      (layouts k).choose_spec.2.choose_spec.2.choose_spec.1⟩
  refine ⟨positiveLayouts,?_⟩
  intro proposal₀ collar minimum rawPrice metric reserveFloor trunc₀ extra α weightL rowCost inverseCost
    floor freq lower high jointFee proposal full reserve materialAt enough offer menu charge stage spatial
    index₀ quoted material target degree positionPrice Bβ mass total visitFee solution old err comparison
    limit bound packetTotal control laterPacket laterOwner laterMargin packetsDue ownersDue margins price
    rawCost inverse kernel par grade₀ initialRates costs cG G₀ B₁ invoice depth r J J₀ ids fees cap tensor
    met N slots grade need initial visit C₀ core budget originalEntry
  let jacobian := chargedReferenceJacobianPrice atlas geometry
  have jacOne : 1 ≤ jacobian := (compact_material_native_transition_price atlas.chart
    atlas.smoothChart geometry.window (fun i => (geometry.closed i).isCompact) geometry.inside
      2).choose_spec.1.trans (le_max_right _ _)
  have gainNN : 0 ≤ charge stage := (offer stage).choose_spec.choose_spec.choose_spec.1
  obtain ⟨single,pair,elect⟩ := buy sheets bank.momentArityBound jacobian (charge stage) jacOne gainNN
  let allowance : ℝ≥0 := ⟨allowances stage,(positiveLayouts stage).2.1.le⟩
  have ordersPaid := native_sampled_menu_orders geometry covectors basis earlyRates det dim power
    otherLoss required collar quoted (trunc₀ stage) (reserve stage)
  let debit := registeredPrimaryReserve ids 7 J (r+1+1)
  let calibrated := registeredCalibratedStart (q:=criticalDim n-n) tensor covectors basis
    geometry stage grade₀ (earlyRates stage) (registeredReservedSeed (det stage) debit) dim power
  have rateEq : par = calibrated := ordersPaid.1
  have entries := (registered_fine_reference_entry_reserved tensor covectors basis geometry
    stage grade₀ sheets (counts stage) (earlyRates stage) (det stage) dim power ε₀ thin
    single pair allowance (show (0:ℝ) < allowances stage from (positiveLayouts stage).2.1)
    A one (criticalDim n-n) debit).2
  obtain ⟨trial,trialPos,_,trials⟩ := entries
  have jacNN := zero_le_one.trans jacOne
  let fee := jointFee stage
  let bill := (fee:ℝ)*jacobian + freq*jacobian^3
  have billNN : 0 ≤ bill := add_nonneg (mul_nonneg fee.property jacNN)
    (mul_nonneg high (pow_nonneg jacNN 3))
  let fixed := (registered_wide_word_entry par A δₐ atlas.radius bill one δpos
    atlas.radius_pos billNN).2.2
  let row := originalChargedGridRowCap par (detPrice stage)
  let common : Pos := ⟨min (originalEntry:ℝ) (min trial (min fixed.choose row)),
    lt_min originalEntry.property (lt_min trialPos (lt_min fixed.choose_spec.1
      (originalChargedGridRowCap_spec par (detPrice stage)).1))⟩
  obtain ⟨entry,below,under,serve⟩ := NativeSampledQuadraticReadings.on_mixed_box
    (ledger:=ledger) (parameter:=parameter) (stage:=stage)
    shell geometry covectors basis orders request minimum rawPrice metric reserveFloor trunc₀ extra
    detPrice α weightL rowCost inverseCost floor freq lower high proposal collar A δₐ one δpos
    compare carry charted covered spatial index₀ quoted (dim:=dim) (power:=power)
    positionPrice Bβ mass total visitFee solution old err comparison limit bound packetTotal control
    laterPacket laterOwner laterMargin common
  refine ⟨entry,below.trans (min_le_left _ _),under,?_⟩
  intro c s small blocks F regular μ low hp unit state entered source std exp site radius owner
    rooms part traces early tagged τ w width scale bumps rad kept materialWindow position immersion
    order x spacing factor C₁ span halo nodeCount cut admitted joint
  have belowAll : site.amplitude ≤ min trial (min fixed.choose row) :=
    entered.trans (below.trans (min_le_right _ _))
  have paidWindow := (le_min_iff.mp (le_min_iff.mp belowAll).2).1
  have paidRow : OriginalChargedRowReturnAt par (detPrice stage) site.amplitude :=
    ⟨(le_min_iff.mp (le_min_iff.mp belowAll).2).2,
      (originalChargedGridRowCap_spec par (detPrice stage)).2.2 site.amplitude site.positive
        (le_min_iff.mp (le_min_iff.mp belowAll).2).2⟩
  have widthPaid : Real.sqrt (site.amplitude^x) ≤ (w:ℝ) := by
    refine (paidRow.registered_width.2.2.2 x (Or.inr rfl)).1.trans_eq ?_
    rw [scale]
    simpa only [show (1+32:ℝ)=33 by norm_num] using paidRow.registered_width.1
  have positiveOrder : 1 ≤ material := (Nat.le_add_left 1 _).trans ordersPaid.2.2.1.2.2.2
  have widths (y : M) : part.width y = 16*(w:ℝ) := by
    rw [kept y,rad y,width]
    ring
  have wide (i : ↥part.labels) : 8*(w:ℝ) ≤ part.width i.val := by
    rw [widths]
    exact mul_le_mul_of_nonneg_right (by norm_num) w.property.le
  have shape (i : ↥part.labels) :
      (rooms i.val).packet.count ≤ sheets ∧
      ∃ arity : Fin (rooms i.val).packet.count → ℕ,
        (rooms i.val).packet.arity = (fun j => arity j+1) ∧ (∀ j, arity j ≤ bank.momentArityBound) := by
    have oldTrace := OriginalRadialRoomTrace.to_unregistered (anchors:=bank) (traces i.val)
    obtain ⟨y,chart₀,P,hx,stamp,kernel₀,frame,signed,_,perm,_,_,_,_,indices,_⟩ := oldTrace
    have count : (rooms i.val).packet.count = P.count := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr perm).symm
    refine ⟨count.le.trans (signed.count_uniform bank hx stamp kernel₀ frame),
      fun j => P.arity (perm.symm j),?_,fun j => signed.arity_le bank hx stamp kernel₀ frame _⟩
    funext j
    simpa only [Equiv.apply_symm_apply] using (indices (perm.symm j)).1
  choose arity selected arityBound using fun i => (shape i).2
  have strata := fun i => (layouts stage).choose_spec.2.choose_spec.2.choose_spec.2
    _ (shape i).1 (arity i) (arityBound i)
  let step := fun _ : Fin 2 => spacing
  let exponents := fun _ : Fin 2 => x
  obtain ⟨_,_,_,observe⟩ := registered_actual_ticket_window (fullBank:=bank)
    rooms part traces order target material sheets degree nodeCount floor par exponents
      (fun _ => Or.inr rfl) step (fun _ => rfl) w scale (fun _ => widthPaid)
      bumps wide small (fun i => (shape i).1) cut floor freq lower early (fun _ => admitted)
      arity selected A δₐ (fee:ℝ) one δpos fee.property high compare carry positiveOrder joint
  obtain ⟨haloNN,haloSmall,large,eqLarge,_,_,_,_,coords,atCenters⟩ := observe paidWindow
  have trialsHere := trials site.amplitude site.positive (le_min_iff.mp belowAll).1
  dsimp only [calibrated] at rateEq
  rw [← rateEq] at trialsHere
  obtain ⟨accepted,_,dependency⟩ := trialsHere
  obtain ⟨packets,outside,passed⟩ := elect stage par (site:=site) accepted owner rooms part traces
    w bumps (fun y => (widths y).le) step degree nodeCount allowance
    (show (0:ℝ) < allowances stage from (positiveLayouts stage).2.1)
    (fun i => (shape i).1) arity selected arityBound (fun i => (strata i).1)
    halo haloNN haloSmall dependency coords (fun _ => true)
  refine ⟨arity,selected,strata,packets,?_⟩
  intro Key center zone ratio draw
  refine ⟨outside,?_⟩
  intro own ref sheet
  refine ⟨coords,?_⟩
  intro idv chartRead frequencyRead read clock
  refine ⟨passed,?_⟩
  intro index atoms layout ticket d₀ Family fresh revised prior W countEq src₀ other later phase wave
    actual geo groups original buffered cover held h mesh reach smallBody
  obtain ⟨matched,comparisons⟩ := atCenters packets other later 0 fresh src₀ original buffered smallBody
  exact serve c s small blocks F regular μ low hp unit state entered source std exp bank rooms part
    traces early tagged w width scale bumps rad kept materialWindow position immersion order spacing
    arity selected packets haloNN outside coords passed fresh revised src₀ other later original buffered
    cover held matched large eqLarge comparisons

#print axioms NativeSampledQuadraticReadings.on_chosen_nodes

private theorem sampled_stage_receipt
    (geometry : MixedPriceGeometry atlas)
    (covectors : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (collar : MaterialPhaseCollar atlas geometry.window)
    {orders : ℕ → SamplingOrders} {request : ℕ → SamplingLosses Unit}
    {minimum : ℕ → ℝ} {rawPrice : ℕ → Pos} {metric : Pos}
    {menu frozen : HistoryMenu Unit Unit} {reserveFloor : HistoryFloor}
    {stage index₀ : ℕ} {spatial : SpatialGridPriceBook}
    (same : menu stage (spatial.quoteHistory stage) index₀ =
      frozen stage (spatial.quoteHistory stage) index₀)
    (quoted : MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis
      atlas geometry collar orders request minimum rawPrice metric menu reserveFloor stage index₀ spatial) :
    MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis
      atlas geometry collar orders request minimum rawPrice metric frozen reserveFloor stage index₀ spatial := by
  simpa only [MenuReceipt,HistoryMenu.tariff,same] using quoted

private theorem sampled_flight_cap {δ₀ : ℝ} (positive : 0 < δ₀) (stage : ℕ) :
    ∃ bound > (0:ℝ), ∀ h > (0:ℝ), h ≤ bound →
      let t := 33*h^(blockExponent stage/2-blockExponent stage/640)
      t ≤ 1/2 ∧ 2*t ≤ δ₀ := by
  let gain := blockExponent stage/2-blockExponent stage/640
  have good : 0 < gain := by
    dsimp only [gain]
    linarith only [blockExponent_pos stage]
  let unit := min (1/66:ℝ) (δ₀/66)
  have up : 0 < unit := lt_min (by norm_num) (div_pos positive (by norm_num))
  refine ⟨unit^gain⁻¹,Real.rpow_pos_of_pos up _,?_⟩
  intro h hp short t
  have b := Real.rpow_le_rpow hp.le short good.le
  rw [Real.rpow_inv_rpow up.le good.ne'] at b
  have h₁ : h^gain ≤ 1/66 := b.trans (min_le_left _ _)
  have h₂ : h^gain ≤ δ₀/66 := b.trans (min_le_right _ _)
  change 33*h^gain ≤ 1/2 ∧ 2*(33*h^gain) ≤ δ₀
  constructor <;> linarith only [h₁,h₂]

private theorem sampled_offset_cap (stage : ℕ) {widthRatio radius : ℝ}
    (ratioPos : 0 < widthRatio) (radiusPos : 0 < radius) :
    ∃ cap > (0:ℝ), ∀ h > (0:ℝ), h ≤ 1 → h ≤ cap →
      h^(blockExponent stage/640) ≤ widthRatio ∧ 2*h^(blockExponent stage/2048) ≤ radius := by
  let e := blockExponent stage/2048
  have good : 0 < e := div_pos (blockExponent_pos stage) (by norm_num)
  let cost := min widthRatio (radius/2)
  have paid : 0 < cost := lt_min ratioPos (half_pos radiusPos)
  refine ⟨cost^e⁻¹,Real.rpow_pos_of_pos paid _,?_⟩
  intro h hp unit short
  have b := Real.rpow_le_rpow hp.le short good.le
  rw [Real.rpow_inv_rpow paid.le good.ne'] at b
  have wide : e ≤ blockExponent stage/640 := by
    dsimp only [e]
    linarith only [blockExponent_pos stage]
  refine ⟨(Real.rpow_le_rpow_of_exponent_ge hp unit wide).trans
    (b.trans (min_le_left _ _)),?_⟩
  change 2*h^e ≤ radius
  have narrow : h^e ≤ radius/2 := b.trans (min_le_right _ _)
  linarith only [narrow]

local notation "HaarV" => StressCoordinateModel n
local notation "HaarRaw" => (CriticalEmbedding.E (inv.beforePulse+1) × ReferenceAmbient n)
local notation "HaarOutput" => CriticalEmbedding.E (criticalDim n-n)
local notation "HaarOld" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,Model) M)
local notation "HaarNrm" => normalSpace (I:=𝓘(ℝ,Model)) f

/-- The whole amplitude threshold is selected before the frame
lower bound and before the local angular floor are known. The reader
and offset costs use only the early tariff and the measured stage. -/
theorem NativeSampledQuadraticReadings.on_early_haar
    (shell : ledger.originalOuterShell) (geometry : MixedPriceGeometry atlas)
    (covectors : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius} (bank : ledger.Anchors δ₀ positive tiny)
    (cash : bank.PrepaidGaussianBounds 3)
    (dimensional : 2 ≤ n)
    (A δₐ : ℝ) (one : 1 ≤ A) (δpos : 0 < δₐ) (compare : ChargedAtlasComparisonNear atlas geometry δₐ A)
    (carry : ∀ o, tsupport (atlas.part o) ⊆ geometry.window o)
    (charted : ∀ o, (atlas.chart o).toPartialEquiv = extChartAt 𝓘(ℝ,X) (chart o))
    (covered : ∀ o, originalCutoffBody atlas chart o ⊆ interior (geometry.window o)) :
    ∃ (floor : ℝ) (lower : 0 < floor) (freq : ℝ) (positiveFreq : 0 < freq),
    ∃ (fee : ℕ → ℝ → ℝ≥0) (inversePaid : ℕ → ℝ), (∀ J, 0 < inversePaid J) ∧
    let high : 0 ≤ freq := positiveFreq.le
    ∃ (dim : ℕ) (power : Pos), 0 < dim ∧
    ∀ (earlyRates : ℕ → Fin 3 → MixedInverseRates) (detPrice : ℕ → Pos)
      (otherLoss : ℕ → SamplingLosses Unit) (required : ℕ → ℝ),
    let det := fun k (_ : Fin 3) => detPrice k
    let request := nativeSampledMenuLoss geometry covectors basis earlyRates det dim power otherLoss required
    ∀ (orders : ℕ → SamplingOrders),
    let sheets := ∑ i : L, Fintype.card (bank.Label i true)
    let layouts := fun k => finite_radial_moment_layouts sheets bank.momentArityBound (orders k).angle
    let counts := fun k => (layouts k).choose
    let allowances := fun k => (layouts k).choose_spec.2.choose
    let speeds := fun k => (layouts k).choose_spec.2.choose_spec.2.choose
    (∀ k, 0 < counts k ∧ 0 < allowances k ∧ 0 < speeds k) ∧
    ∀ (proposal₀ : HistoryMenu Unit Unit) (collar : MaterialPhaseCollar atlas geometry.window)
    (minimum : ℕ → ℝ) (rawPrice : ℕ → Pos) (metric : Pos) (reserveFloor : HistoryFloor)
    (trunc₀ extra : ℕ → ℕ) (α : Pos)
    (weightL : ℝ) (rowTable : ℕ → ℝ),
    let proposal : HistoryMenu Unit Unit := fun k past index label =>
      { proposal₀ k past index label with
        multiplicity := physicalMaterialOverlap (n:=n) M L*sheets
        nodes := counts k }
    let full := fun k => quarticFeedbackOrder (samplingGrade k) (nativeGridFeedbackDepth n k)
    let reserve := fun k => max (extra k) (full k)
    let materialAt := nativeSampledMaterialOrder n orders trunc₀ reserve
    let inverseTable := fun k => inversePaid (materialAt k)
    let jointFee := fun k => fee (materialAt k) (rowTable k)
    let enough : ∀ k, full k ≤ materialAt k := fun k =>
      (le_max_right (extra k) (full k)).trans (le_max_left (reserve k) _)
    let offer := fun k => native_sampled_mixed_source.{0,0,uM,uM,uL,_,_}
      atlas geometry covectors basis
      k (materialAt k) (detPrice k) α weightL (rowTable k) (inverseTable k) freq high (enough k)
    let menu : HistoryMenu Unit Unit := fun k past index label =>
      { proposal k past index label with
        inverse := (offer k).choose
        kernel := (offer k).choose_spec.choose
        determinant := fun _ => detPrice k }
    let charge := fun k => (offer k).choose_spec.choose_spec.choose
    ∀ (stage : ℕ) (spatial : SpatialGridPriceBook) (index₀ : ℕ),
    MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis
      atlas geometry collar orders request minimum rawPrice metric menu reserveFloor stage index₀ spatial →
    let material := materialAt stage
    let rowCost := rowTable stage
    let inverseCost := inverseTable stage
    let target := (orders stage).moment
    let degree := (orders stage).angle
    ∀ (positionPrice Bβ mass total : ℝ)
    (visitFee solution : Fin (2*nativeGridFeedbackDepth n stage+1+1) → ℝ)
    (old err : Pos) (comparison : ℝ) (limit : Pos) (bound packetTotal : ℝ≥0)
    (control : NativeSampledQuadraticReadings (ledger:=ledger) (parameter:=parameter)
      (dim:=dim) (target:=target) (material:=material) (degree:=degree) (power:=power)
      shell geometry covectors basis (spatial.seed stage) (spatial.inverse stage) (spatial.kernel stage)
      floor freq α weightL rowCost inverseCost positionPrice Bβ mass total lower high
      (samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis atlas geometry spatial stage)
      visitFee solution old err comparison limit bound packetTotal)
    (laterPacket : Fin 2 → ℝ≥0) (laterOwner : Fin 1 → ℝ≥0) (laterMargin : Fin 2 → Pos),
    let packetsDue : Fin 3 → ℝ≥0 := Fin.cases packetTotal laterPacket
    let ownersDue : Fin 2 → ℝ≥0 := Fin.cases bound laterOwner
    let margins : Fin 3 → Pos := Fin.cases ⟨1/80,by norm_num⟩ laterMargin
    let price := menu stage (spatial.quoteHistory stage) index₀ ()
    let rawCost := spatial.seed stage
    let inverse := spatial.inverse stage
    let kernel := spatial.kernel stage
    let par := samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis atlas
      geometry spatial stage
    let grade₀ := Checks.outputGrade (blockExponent (stage+1))
    let initialRates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let costs := rawCost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage grade₀
    let cG := (α:ℝ)^2
    let G₀ := max weightL 1
    let B₁ := rowCost+1
    let invoice := registeredMaterialInversePrice n material rowCost inverseCost
    let depth := nativeGridFeedbackDepth n stage
    let r := 2*depth
    let J := quarticFeedbackBase grade₀ depth 0+3
    let J₀ := quarticFeedbackSourceOrder grade₀ depth 0
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let fees := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)
      floor freq lower high).choose
    let cap := fun m => (OriginalTerminalTemplates.originalOuterShell.registered_profiles_cost
      (parameter:=parameter) (cbk:=ledger) shell m ids fees freq invoice).choose
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    let N := registeredFineMoments par
    let slots := registeredFineSlots ids
    let grade := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J
    let need := grade (r+1+1+1)
    let initial := ∑ q ∈ registeredPrimaryRectangles slots N J (r+1+1) 0,
      registeredVacuumPrice n floor freq q.1 q.2
    let visit := fun i : ℕ => grade (r+1+1-i)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power)) : ℝ)
    let core := fun l => nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart l) tensor g
        (originalCutoffBody atlas chart l)
    let budget := RegisteredHermiteBudget ids 7 J (r+1) par dim power target material degree
    ∀ (bill guard : ℝ) (originalEntry : Pos),
    ∃ entry : Pos, (entry:ℝ) ≤ originalEntry ∧ (entry:ℝ) ≤ limit ∧
    ∀ (held physical M₀ U V K₀ K₁ osc : ℝ)
    (hPhysical : 0 < physical) (hUnit : 0 < U) (hV : 0 ≤ V) (hK : 0 ≤ K₁) (ho : 0 < osc)
    (meter : ledger.AngularHaarBounds δ₀ held 3 M₀ physical)
    (relative : ∃ damping amplitude, ledger.GaussianBounds δ₀ 3 damping amplitude ∧
      V = bareAngularStressPrice (registeredMaterialTensor n) amplitude / shellRadius)
    (unitPrice : ∀ i x, ∀ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i → ∀ v : HaarV,
      let q := (originalChartTensorEquiv (registeredMaterialTensor n) hx).symm v
      stressMetricForm g x q q = 1 → ‖v‖ ≤ U)
    (bought₀ : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 0 δ₀ K₀)
    (bought₁ : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K₁)
    (movement : ((‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*K₁)*osc)*V ≤
      (2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U))⁻¹)
    (δkernel : ℝ) (kernelPos : 0 < δkernel)
    (hf : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Fin (inv.beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars inv raw z m ρ θ ds ε))
    (recovery : ∀ i, NominalUnitKernelRecoveryAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter (fun i x ↦ (fields.2.1 i x).2)
      (chart i) (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) δkernel δ₀),
    let δread := min δkernel (min δ₀ (osc/2))
    0 < δread ∧
    ∀ (c : L → X) (s : Pos) (small : (s:ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
      (F : M → Target) (regular : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Target) ∞ F)
      (μ : ℝ) (hp : 0 < μ) (unit : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ entry →
      PhysicalCorrectionOrderAt atlas c s blocks g F μ weightL α guard stage (full stage) state →
      PhysicalIterationStandard atlas c s small blocks g F ((s:ℝ)*μ) stage state →
      (blocks stage).ε = blockExponent stage/2048 →
      (blocks stage).grade = Checks.outputGrade (blockExponent stage) →
      ‖state.low atlas c s‖ ≤ guard →
      let smoothWidth := state.width*state.amplitude^(blocks stage).ε
      (∀ i, let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        ∀ l, 0 < l → l ≤ need+1 → ∀ z ∈ atlas.observationSet c s i,
          smoothWidth^l * ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior z‖ ≤ bill+2) →
      let site := physicalMixedSite atlas geometry c s small (blocks stage) g F regular μ hp unit
        stage par.β par.beta_pos.le par.fine_width state
        (fun (_ : L) (_ : Letter) (_ : Model) => 0) (fun _ _ => 1)
      let radius := shellRadius*site.amplitude^par.β
    (∀ phase wave, registeredTaggedReceiver (q:=criticalDim n-n) tensor covectors basis spatial
      stage site phase wave packetsDue ownersDue margins (request stage) price) →
    ∀ (χ : RetainedSite n (inv.beforePulse+1) → M → ℝ)
      (strength : ℝ) (u : M → ReferenceAmbient n)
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
    ∀ (gap : ∀ j ≤ inv.beforePulse, ProjectionDoor (n:=n) (past j).F (past (j+1)).F)
      (owner : M → L),
    let t : Pos := ⟨33*site.amplitude^(blockExponent stage/2-blockExponent stage/640),
      mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)⟩
    let flightWidth : Pos := ⟨2*(t:ℝ),mul_pos (by norm_num) t.property⟩
    let w : Pos := ⟨(t:ℝ)/128,div_pos t.property (by norm_num)⟩
    let Jm := max 1 material
    (∀ x : M, let i := owner x
      ∃ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i ∧
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
      let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
      ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] HaarNrm u)
        (N : NormalMeanChart HaarV (criticalDim n-n) site.reference (site.chart i) site.σ)
        (y : Model),
      y ∈ N.domain ∧ (site.chart i).symm y = x ∧
      N.stress = tensor ∧ N.metric = (fun _ => met) ∧
      EqOn N.forcing ((integerFeedbackStressRead tensor) ∘ chartTensorField
        (site.chart i) site.demand.val) (Metric.closedBall y t) ∧
      Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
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
      WeightedJetBound Jm flightWidth E N.frame 2) →
      ∃ rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=criticalDim n-n) site (owner y) tensor met
        (nativeRadialLaws (fun (_ : core (owner y)) k ↦ (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : core (owner y)) k ↦ nativeSamplingUnitBall k)) radius y,
      ∃ part : ReachedGaussianPartition rooms,
      ∃ traces : ∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true,
      part.width = (fun x => (rooms x).radius/2) ∧ part.PhysicalBumps rooms w ∧
      (∀ y, (rooms y).radius = (t:ℝ)/4) ∧
      (∀ y, RegisteredMaterialWindow true (rooms y).normal (rooms y).packet.window
        (rooms y).center t t material rowCost inverseCost) ∧
      (∀ y, ∀ T ⊆ (rooms y).packet.window,
        (rooms y).packet.JointCoefficientPrice material w T (jointFee stage)) ∧
      ∀ order : ℕ,
      let x := blockExponent stage+2*par.β
      let spacing : Pos := ⟨Real.sqrt (site.amplitude^x)*site.amplitude^par.β,
        mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
          (Real.rpow_pos_of_pos site.positive _)⟩
      let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
      let C₁ := A*factor
      let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
      let halo := span*site.amplitude^(blockExponent stage/2-par.β)
      let nodeCount := counts stage
      ∃ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
      ∃ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
      (∀ i, RadialMomentStrata (arity i) degree nodeCount (allowances stage) ∧
        Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt nodeCount ≤ speeds stage) ∧
      ∃ packets : ∀ _ : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i spacing,
          RadialFixedMomentPacket (arity v.1) degree nodeCount,
      let Key := Σ _ : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i spacing × Fin nodeCount
      let center := fun a : Key => physicalLatticeSite (spacing:ℝ) a.2.2.1.2.val
      let zone := chargedVisibleClusterZone site.chart (fun a : Key => owner a.2.1.val)
        center (fun a => (rooms a.2.1.val).packet.window) halo
      let ratio := fun a : Key => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
        (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
          (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) ∧
      let own := fun a : Key => owner a.2.1.val
      let ref := fun a k => site.chart (own k) ((site.chart (own a)).symm (center a))
      let sheet := fun a : Key => (traces a.2.1.val).registered_sheet (anchors:=bank) a.2.2.1.1
      ∃ coords : Key → Key → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X,
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k => if a=k then idv else
        if ‖(coords a k).symm.toContinuousLinearMap‖ ≤ chargedReferenceJacobianPrice atlas geometry
          then coords a k else idv
      let frequencyRead := fun a k => if ref a k ∈ (rooms k.2.1.val).packet.window then
        fun t : radialMomentBody (arity k.2.1) =>
          chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
        else fun _ => 0
      let read := fun a k => frequencyRead a k (draw k)
      let clock := fun t : Bool => if t then site.amplitude^(blockExponent stage+2*par.β)
        else site.amplitude^blockExponent stage
      (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key),
        (some sg,letters) ∈ registeredClusterTests zone →
          let word := quarticOccurrenceWord sg letters
          let fast := decide (∃ _k ∈ word.support, true = true)
          ∃ a ∈ word.support, ∃ visible : ref a a ∈ (rooms a.2.1.val).packet.window,
            let frame := (rooms a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
            charge stage*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor covectors basis
              ((rooms a.2.1.val).normal.row (ref a a)) frame
              (∑ k ∈ word.support, ((word k:ℝ)*(clock fast/clock true)) • read a k)).det|) ∧
      let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i spacing)).symm
      let atoms := fun i k => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
        (packets 0 ⟨i,index i k⟩)
      let layout := Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i spacing))),
        Fin 1 × Fin nodeCount
      let ticket := registered_actual_ticket (fun i => part.chargedGridIndex rooms i spacing) nodeCount
      let d₀ : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage+2*par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i spacing)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
      ∀ (fresh revised : Family),
      let prior : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩
      let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms revised (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩
      let countEq : W.weight.count = Fintype.card layout := rfl
      ∀ (src₀ : Fin W.weight.count → FixedGaussianMaterial site)
        (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
      let phase := chargedPhaseRegister src₀ other
      let wave := chargedWaveRegister W.weight.count d₀ later
      let actual := site.withMaterialPhases (chargedPhaseRegister src₀ other) wave
      let geo := fun a : Fin W.weight.count =>
        part.chargedGridPhaseData rooms order spacing d₀ atoms (Fin.cast countEq a)
      let groups := fun a : Fin W.weight.count =>
        part.chargedGridRoom rooms order spacing atoms (Fin.cast countEq a)
      ∀ (original : MixedPrimaryCover actual prior),
      part.ChargedBufferedLayout rooms original src₀ geo groups →
      ∀ (cover : MixedPrimaryCover actual W), ChargedPhaseLayout cover src₀ geo →
      let h := site.amplitude
      let mesh : Pos := ⟨Real.sqrt (h^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let reach := Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/h^par.β))
      (∀ a, original.body a ⊆ Metric.closedBall (geo a).2.1 reach) →
      (∃ chosen : PrimaryFeedbackComponents actual grade₀ 1 1, chosen.selected = W) →
      cover.countRate = original.countRate → cover.loss = original.loss →
      original.countRate = costs.primaryCount.coefficient →
      (original.loss:ℝ) = (costs.primaryCount.loss:ℝ)*(par.β+par.η) →
      (∀ k : Fin 3, ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let width : Pos := ⟨Real.sqrt (h^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ a, ∀ z ∈ site.obs a, actual.observedVelocityWindow W a
          (quarticFeedbackSourceOrder grade₀ depth k) width costs.primary (par.β+par.η) 0 z) →
      ∀ (origins : L → X) (box : Finset (Fin n → ℤ))
        (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
          gridCardinalStencil (nativeChart (site.chart a) (origins a) mesh z) ⊆ box),
      let Cells := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
      let cellIndex := fun c : ↥Cells ↦ c.val.2
      let cellChart := fun c : ↥Cells ↦ c.val.1
      let partition := physicalGridPartition site.atlas site.center site.scale origins mesh box stencil
      let inside : ∀ c, tsupport (partition c) ⊆ (site.chart (cellChart c)).source :=
        fun c ↦ ((physicalGridPartition_spec site.atlas site.center site.scale origins mesh
          box stencil).2.2.2 c).trans (site.atlas.subordinate (cellChart c))
      registeredRoomPalettes site phase wave cover cellChart partition inside
        (fun c ↦ registeredWideWindow site origins mesh (cellChart c) (cellIndex c)) →
      let grid := secondPriceGrid actual W cover cellChart partition inside
      (∀ T : Set M, W.occupiedLetters T ⊆ prior.occupiedLetters
        (returnSourceRegion
          (fun t : ↥Cells => tsupport (physicalGridMask atlas c s origins mesh (cellChart t) (cellIndex t)))
          (fun t => registeredWideWindow site origins mesh (cellChart t) (cellIndex t)) T)) →
      ∀ (normal : MaterialGridMeanData (q:=criticalDim n-n) tensor covectors basis site
        phase wave stage grade₀ initialRates rawCost W W W 0),
      (∃ cut : ↥Cells → M → ℝ, ∀ a : Fin grid.count,
      let cell := mixedGridCell grid.labels a
      let origin := cellChart cell
      let V₀ := (site.chart origin).symm '' ball
        (nativeGridCenter (origins origin) mesh (cellIndex cell)) (materialGridRadius n mesh)
      let mask := physicalGridMask site.atlas site.center site.scale origins mesh origin (cellIndex cell)
      let plateau := cut cell
      ∀ slot : Fin W.weight.count,
      Sum.inl slot.val ∈ (mixedGridLabel grid.labels a).support →
      let key : Key := ⟨0,ticket.symm (Fin.cast countEq slot)⟩
      let l := key.2.1
      let j := key.2.2.1.1
      let c := (src₀ slot).center
      let R := rooms l.val
      let P := R.packet
      let N₁ := R.normal
      let o := owner l.val
      let ob := site.chart o
      let mark := radialMomentCommonRead P.sheet P.arity (arity l) (selected l) (draw key)
      let t := P.key j mark
      RegisteredActualOwnerPrice site (need+1) mesh V₀ mask plateau o ∧
      ∃ anchor ∈ tsupport mask,
      RegisteredActualProjectionWindow site par w o R.center (part.width l.val) P.window V₀ mask anchor ∧
      RegisteredActualSlotMomentBound site par comparison (blockExponent stage+2*par.β)
        c (ob anchor) ∧
      let count := h^(-(4*C₀*(par.β+par.η)))
      let rate := costs.primary
      ∃ (initialBill coefficient mag : ℝ), 0 ≤ mag ∧ mag ≤ h^((n:ℝ)*par.β/2)*mass ∧
      RegisteredActualDoubleRowPrices site (chargedPhaseRegister src₀ other) wave W par
        J₀ (need+1) slot o mask anchor rate ∧
      (∃ room : c ∈ P.window,
        R.RegisteredActualInitialVisits par W src₀ other wave slot mask plateau anchor rate
          J₀ (need+1) J₀ B₁ invoice c d₀ 1 floor freq (h^par.η) lower high j room t
          initialBill comparison coefficient J (r+1) dim power target material degree visit
          (purchasedVisitBill par visitFee solution initial h (registeredPrimaryWidth d₀))
          positionPrice (ledger.originalOuterShell ∧ budget) (need+1) cG G₀ Bβ (min total count) mag ∧
        P.RegisteredActualProfilePrices j c room t (P.registered_visit_basis c room).toBasis
          (h^par.η) ids fees h par.η cap)) →
      nativeSampledSecondResult (q:=criticalDim n-n) tensor covectors basis site phase wave
        stage spatial origins mesh cellIndex cover cellChart partition inside
        packetsDue ownersDue margins normal ∧
      nativeSampledPacketFailure (q:=criticalDim n-n) tensor covectors basis site phase wave
        stage spatial origins mesh cellIndex cover cellChart partition inside
        packetsDue ownersDue margins normal := by
  obtain ⟨floor,lower,freq,positiveFreq,fee,inversePaid,pricePos,roomsPaid⟩ :=
    native_sampled_haar_partition bank cash
  obtain ⟨dim,power,posDim,original⟩ :=
    NativeSampledQuadraticReadings.on_chosen_nodes (ledger:=ledger) shell geometry
      covectors basis bank dimensional A δₐ one δpos compare carry charted covered
  refine ⟨floor,lower,freq,positiveFreq,fee,inversePaid,pricePos,?_⟩
  intro high
  refine ⟨dim,power,posDim,?_⟩
  intro earlyRates detPrice otherLoss required det request orders sheets layouts counts allowances speeds
  obtain ⟨layoutPaid,run⟩ := original earlyRates detPrice otherLoss required orders
  refine ⟨layoutPaid,?_⟩
  intro proposal₀ collar minimum rawPrice metric reserveFloor trunc₀ extra α weightL rowTable
    proposal full reserve materialAt inverseTable jointFee enough offer menu charge stage spatial
    index₀ quoted material rowCost inverseCost target degree positionPrice Bβ mass total visitFee
    solution old err comparison limit bound packetTotal control laterPacket laterOwner laterMargin
    packetsDue ownersDue margins price rawCost inverse kernel par grade₀ initialRates costs cG G₀
    B₁ invoice depth r J J₀ ids fees cap tensor met N slots grade need initial visit C₀ core budget
    bill guard originalEntry
  -- Only this section of the tariff is used by the receipt at stage.
  let fixedOffer := fun k => native_sampled_mixed_source.{0,0,uM,uM,uL,_,_}
    atlas geometry covectors basis k (materialAt k) (detPrice k) α weightL
      rowCost inverseCost freq high (enough k)
  let fixedMenu : HistoryMenu Unit Unit := fun k past index label =>
    { proposal k past index label with
      inverse := (fixedOffer k).choose
      kernel := (fixedOffer k).choose_spec.choose
      determinant := fun _ => detPrice k }
  have same : menu stage (spatial.quoteHistory stage) index₀ =
      fixedMenu stage (spatial.quoteHistory stage) index₀ := rfl
  have atStage := sampled_stage_receipt geometry covectors basis collar
    (menu:=menu) (frozen:=fixedMenu) (stage:=stage) (index₀:=index₀) (spatial:=spatial) same quoted
  obtain ⟨flightCap,posFlight,cover⟩ := sampled_flight_cap positive stage
  obtain ⟨widthRatio,posRatio,_,buyOffset⟩ :=
    registered_offset_jet_ratio atlas (Checks.outputGrade (blockExponent stage))
      (need+1) weightL bill guard
  obtain ⟨offsetCap,posOffset,covers⟩ := sampled_offset_cap stage posRatio atlas.radius_pos
  let shortened : Pos := ⟨min (originalEntry:ℝ) (min flightCap offsetCap),
    lt_min originalEntry.property (lt_min posFlight posOffset)⟩
  obtain ⟨entry,below,under,serve⟩ := run proposal₀ collar minimum rawPrice metric reserveFloor
    trunc₀ extra α weightL rowCost inverseCost floor freq lower high jointFee stage spatial
    index₀ atStage positionPrice Bβ mass total visitFee solution old err comparison limit
    bound packetTotal control laterPacket laterOwner laterMargin shortened
  refine ⟨entry,below.trans (min_le_left _ _),under,?_⟩
  intro held physical M₀ U V K₀ K₁ osc hPhysical hUnit hV hK ho meter relative unitPrice
    bought₀ bought₁ movement δkernel kernelPos hf solved recovery δread
  refine ⟨lt_min kernelPos (lt_min positive (half_pos ho)),?_⟩
  intro c s small blocks F regular μ hp unit state entered source std exp gradeActual
    controlled smoothWidth originalRows site radius tagged
    χ strength u height h₀ hu hh hi door radii slopes pulseWidth pulseSlope baseRecipe
    initialGraph actualColumns past gap owner t flightWidth w Jm reached
  have immersion := registered_sheet_immersion source geometry small regular hp unit par
    (fun (_ : L) (_ : Letter) (_ : Model) => 0) (fun _ _ => 1)
  have fits : site.amplitude ≤ min flightCap offsetCap :=
    entered.trans (below.trans (min_le_right _ _))
  obtain ⟨short,thin⟩ := cover site.amplitude site.positive (fits.trans (min_le_left _ _))
  have chartSite (y : M) : Metric.ball (site.chart (owner y) y) ((t:ℝ)/4) ⊆
      atlas.observationSet c s (owner y) := by
    obtain ⟨_,_,_,chartN,z₀,atZ,back,_,_,_,_,_,_,_,_,_,seen,_⟩ := reached y
    have center := (site.chart (owner y)).right_inv (chartN.inside atZ)
    rw [back] at center
    rw [center]
    exact (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith only [t.property]))).trans seen
  let certified := actualGraphColumns_valid baseRecipe f u height h₀ hu hh hi door weak
    (fun (i : Fin 4) (x : M) _ ↦ fields.2.2.2.1 i x)
    (fun i x ↦ (fields.2.1 i x).2) fields.2.2.2.2.1
  let pulse := incomingPulseMark baseRecipe actualColumns initialGraph (past inv.beforePulse) certified
    (realize_carries baseRecipe actualColumns initialGraph radii slopes pulseWidth pulseSlope
      certified gap inv.beforePulse) pulseWidth
  obtain ⟨rooms,part,kept,bumps,bands,paid⟩ :=
    roomsPaid material rowCost held physical M₀ U V K₀ K₁ osc hPhysical hUnit hV hK ho
      meter relative unitPrice bought₀ bought₁ movement stage par site state.small.le
      owner t rfl short thin (by
        intro x
        let i := owner x
        let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
        let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
        let kernelAt := (materialAmbientKernel inv raw z m ρ sf θ d ds ε δ C code (f:=f)
          (fun (_ : OldLine n) (_ : M×ℝ) ↦ 1) B (materialRawDecode parameter)
          (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x,pulse x) : Set (HaarOld x))
        obtain ⟨hx,member,frames,normal,y,atN,back,stress,metric,force,coreOpen,
          graph,into,coordinates,inclusion,domain,_,nearAt,lowerFrame,row,deriv,frameBound⟩ :=
          reached x
        refine ⟨hx,member,angle,time,kernelAt,frames,normal,y,atN,back,stress,metric,force,
          coreOpen,graph,into,coordinates,inclusion,domain,
          fun z hz ↦ (nearAt z hz).trans_le (min_le_right _ _),?_,
          lowerFrame,row,deriv,frameBound⟩
        let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
        let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
        let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
        let frame := completeObservationMap labels (HaarNrm x) (frames x)
        have center := nearAt y (Metric.mem_closedBall_self (by positivity))
        change max (_root_.dist (normal.row y) (frame.comp (shape mark)))
          (_root_.dist (fderiv ℝ normal.row y)
            (((ContinuousLinearMap.compL ℝ HaarV HaarRaw HaarOutput) frame).comp (fast mark))) <
            δread at center
        have rowNear : ‖normal.row y-frame.comp (shape mark)‖ ≤ δkernel := by
          have first : _root_.dist (normal.row y) (frame.comp (shape mark)) < δread :=
            lt_of_le_of_lt (le_max_left _ _) center
          rw [←dist_eq_norm]
          exact first.le.trans (min_le_left _ _)
        exact native_sampled_kernel_from_history (fields:=fields) (labels:=labels)
          (χ:=χ) (strength:=strength) (u:=u) (height:=height) (h₀:=h₀)
          (hu:=hu) (hh:=hh) (hi:=hi) (door:=door)
          (radii:=radii) (slopes:=slopes) (pulseWidth:=pulseWidth) (pulseSlope:=pulseSlope)
          (gap:=gap) charted hf solved i x hx member s δkernel (recovery i) frames
          (normal.row y) rowNear)
  let traces := fun y => (paid y).2.2.1
  have rad := fun y => (paid y).1
  have rich := fun y => (paid y).2.2.2.2.1
  have joint := fun y => (paid y).2.2.2.2.2
  obtain ⟨fitRatio,fitAtlas⟩ :=
    covers state.amplitude state.positive state.small.le (fits.trans (min_le_right _ _))
  have posWidth : 0 < smoothWidth :=
    mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have smoothBound : smoothWidth ≤ state.amplitude^(blockExponent stage/2048) := by
    dsimp only [smoothWidth]
    rw [exp]
    exact mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) state.width_le_one
  have widthUnit := smoothBound.trans (Real.rpow_le_one state.positive.le state.small.le
    (div_nonneg (blockExponent_pos stage).le (by norm_num)))
  have within : 2*smoothWidth ≤ atlas.radius :=
    (mul_le_mul_of_nonneg_left smoothBound (by norm_num : (0:ℝ) ≤ 2)).trans fitAtlas
  have scale : (w:ℝ) ≤ widthRatio*smoothWidth := by
    obtain ⟨same,_,smallScale,_⟩ := registered_offset_flight_width std exp par
    rw [same] at smallScale
    exact smallScale.trans ((mul_le_mul_of_nonneg_left fitRatio posWidth.le).trans_eq
      (mul_comm _ _))
  have offset (y : M) : RegisteredOffsetMap
      (site.G ∘ ((site.chart (owner y)).symm : X → M)) need w (rooms y).active cG G₀ := by
    have center : site.chart (owner y) y = (rooms y).center := by
      have hit := (site.chart (owner y)).right_inv ((rooms y).normal.inside (rooms y).inside)
      rwa [(rooms y).material] at hit
    have here : (rooms y).active ⊆ atlas.observationSet c s (owner y) := by
      change Metric.ball (rooms y).center (rooms y).radius ⊆ _
      rw [←center,rad y]
      exact chartSite y
    exact buyOffset c s small blocks g F μ (α:ℝ) regular hp unit α.property
      stage (full stage) state gradeActual controlled source posWidth widthUnit within
      (owner y) (originalRows (owner y)) (rooms y).active (fun z hz ↦
        ⟨here hz,(rooms y).normal.inside ((rooms y).packet.inDomain ((rooms y).subset hz))⟩)
      w scale
  refine ⟨rooms,part,traces,kept,bumps,rad,rich,joint,?_⟩
  intro order x spacing factor C₁ span halo nodeCount
  exact serve c s small blocks F regular μ guard hp unit state entered source std exp
    (owner:=owner) rooms part traces (fun i => (paid i.val).2.2.2.1) tagged
    (τ:=(t:ℝ)) w rfl rfl bumps rad (fun y => congrFun kept y) rich offset
    (fun y z hz => immersion (owner y) z ((rooms y).normal.inside hz))
    order (fun i => (paid i.val).2.1) (bands order x (Or.inr rfl))
    (fun i => joint i.val)

#print axioms NativeSampledQuadraticReadings.on_early_haar

/-- The same anchor purchase determines the frequency floor, every
finite reader price and the joint charges before orders or states are
chosen. Each entry of the menu uses its own material order. At the
reached stage only its exact slice is used in the scalar node theorem.
The rooms and partition are built on that state before either draw. -/
theorem NativeSampledQuadraticReadings.on_prepaid_haar
    (shell : ledger.originalOuterShell) (geometry : MixedPriceGeometry atlas)
    (covectors : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius} (bank : ledger.Anchors δ₀ positive tiny)
    (cash : bank.PrepaidGaussianBounds 3)
    (dimensional : 2 ≤ n)
    (A δₐ : ℝ) (one : 1 ≤ A) (δpos : 0 < δₐ) (compare : ChargedAtlasComparisonNear atlas geometry δₐ A)
    (carry : ∀ o, tsupport (atlas.part o) ⊆ geometry.window o)
    (charted : ∀ o, (atlas.chart o).toPartialEquiv = extChartAt 𝓘(ℝ,X) (chart o))
    (covered : ∀ o, originalCutoffBody atlas chart o ⊆ interior (geometry.window o)) :
    ∃ (floor : ℝ) (lower : 0 < floor) (freq : ℝ) (positiveFreq : 0 < freq),
    ∃ (fee : ℕ → ℝ → ℝ≥0) (inversePaid : ℕ → ℝ), (∀ J, 0 < inversePaid J) ∧
    let high : 0 ≤ freq := positiveFreq.le
    ∃ (dim : ℕ) (power : Pos), 0 < dim ∧
    ∀ (earlyRates : ℕ → Fin 3 → MixedInverseRates) (detPrice : ℕ → Pos)
      (otherLoss : ℕ → SamplingLosses Unit) (required : ℕ → ℝ),
    let det := fun k (_ : Fin 3) => detPrice k
    let request := nativeSampledMenuLoss geometry covectors basis earlyRates det dim power otherLoss required
    ∀ (orders : ℕ → SamplingOrders),
    let sheets := ∑ i : L, Fintype.card (bank.Label i true)
    let layouts := fun k => finite_radial_moment_layouts sheets bank.momentArityBound (orders k).angle
    let counts := fun k => (layouts k).choose
    let allowances := fun k => (layouts k).choose_spec.2.choose
    let speeds := fun k => (layouts k).choose_spec.2.choose_spec.2.choose
    (∀ k, 0 < counts k ∧ 0 < allowances k ∧ 0 < speeds k) ∧
    ∀ (proposal₀ : HistoryMenu Unit Unit) (collar : MaterialPhaseCollar atlas geometry.window)
    (minimum : ℕ → ℝ) (rawPrice : ℕ → Pos) (metric : Pos) (reserveFloor : HistoryFloor)
    (trunc₀ extra : ℕ → ℕ) (α : Pos)
    (weightL : ℝ) (rowTable : ℕ → ℝ),
    let proposal : HistoryMenu Unit Unit := fun k past index label =>
      { proposal₀ k past index label with
        multiplicity := physicalMaterialOverlap (n:=n) M L*sheets
        nodes := counts k }
    let full := fun k => quarticFeedbackOrder (samplingGrade k) (nativeGridFeedbackDepth n k)
    let reserve := fun k => max (extra k) (full k)
    let materialAt := nativeSampledMaterialOrder n orders trunc₀ reserve
    let inverseTable := fun k => inversePaid (materialAt k)
    let jointFee := fun k => fee (materialAt k) (rowTable k)
    let enough : ∀ k, full k ≤ materialAt k := fun k =>
      (le_max_right (extra k) (full k)).trans (le_max_left (reserve k) _)
    let offer := fun k => native_sampled_mixed_source.{0,0,uM,uM,uL,_,_}
      atlas geometry covectors basis
      k (materialAt k) (detPrice k) α weightL (rowTable k) (inverseTable k) freq high (enough k)
    let menu : HistoryMenu Unit Unit := fun k past index label =>
      { proposal k past index label with
        inverse := (offer k).choose
        kernel := (offer k).choose_spec.choose
        determinant := fun _ => detPrice k }
    let charge := fun k => (offer k).choose_spec.choose_spec.choose
    ∀ (stage : ℕ) (spatial : SpatialGridPriceBook) (index₀ : ℕ),
    MenuReceipt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis
      atlas geometry collar orders request minimum rawPrice metric menu reserveFloor stage index₀ spatial →
    let material := materialAt stage
    let rowCost := rowTable stage
    let inverseCost := inverseTable stage
    let target := (orders stage).moment
    let degree := (orders stage).angle
    ∀ (positionPrice Bβ mass total : ℝ)
    (visitFee solution : Fin (2*nativeGridFeedbackDepth n stage+1+1) → ℝ)
    (old err : Pos) (comparison : ℝ) (limit : Pos) (bound packetTotal : ℝ≥0)
    (control : NativeSampledQuadraticReadings (ledger:=ledger) (parameter:=parameter)
      (dim:=dim) (target:=target) (material:=material) (degree:=degree) (power:=power)
      shell geometry covectors basis (spatial.seed stage) (spatial.inverse stage) (spatial.kernel stage)
      floor freq α weightL rowCost inverseCost positionPrice Bβ mass total lower high
      (samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis atlas geometry spatial stage)
      visitFee solution old err comparison limit bound packetTotal)
    (laterPacket : Fin 2 → ℝ≥0) (laterOwner : Fin 1 → ℝ≥0) (laterMargin : Fin 2 → Pos),
    let packetsDue : Fin 3 → ℝ≥0 := Fin.cases packetTotal laterPacket
    let ownersDue : Fin 2 → ℝ≥0 := Fin.cases bound laterOwner
    let margins : Fin 3 → Pos := Fin.cases ⟨1/80,by norm_num⟩ laterMargin
    let price := menu stage (spatial.quoteHistory stage) index₀ ()
    let rawCost := spatial.seed stage
    let inverse := spatial.inverse stage
    let kernel := spatial.kernel stage
    let par := samplingAt (q:=criticalDim n-n) (registeredMaterialTensor n) covectors basis atlas
      geometry spatial stage
    let grade₀ := Checks.outputGrade (blockExponent (stage+1))
    let initialRates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let costs := rawCost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage grade₀
    let cG := (α:ℝ)^2
    let G₀ := max weightL 1
    let B₁ := rowCost+1
    let invoice := registeredMaterialInversePrice n material rowCost inverseCost
    let depth := nativeGridFeedbackDepth n stage
    let r := 2*depth
    let J := quarticFeedbackBase grade₀ depth 0+3
    let J₀ := quarticFeedbackSourceOrder grade₀ depth 0
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let fees := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)
      floor freq lower high).choose
    let cap := fun m => (OriginalTerminalTemplates.originalOuterShell.registered_profiles_cost
      (parameter:=parameter) (cbk:=ledger) shell m ids fees freq invoice).choose
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    let N := registeredFineMoments par
    let slots := registeredFineSlots ids
    let grade := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J
    let need := grade (r+1+1+1)
    let initial := ∑ q ∈ registeredPrimaryRectangles slots N J (r+1+1) 0,
      registeredVacuumPrice n floor freq q.1 q.2
    let visit := fun i : ℕ => grade (r+1+1-i)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power)) : ℝ)
    let core := fun l => nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart l) tensor g
        (originalCutoffBody atlas chart l)
    let budget := RegisteredHermiteBudget ids 7 J (r+1) par dim power target material degree
    ∀ (held physical M₀ U V K₀ K₁ osc : ℝ)
    (hPhysical : 0 < physical) (hUnit : 0 < U) (hV : 0 ≤ V) (hK : 0 ≤ K₁) (ho : 0 < osc)
    (meter : ledger.AngularHaarBounds δ₀ held 3 M₀ physical)
    (relative : ∃ damping amplitude, ledger.GaussianBounds δ₀ 3 damping amplitude ∧
      V = bareAngularStressPrice (registeredMaterialTensor n) amplitude / shellRadius)
    (unitPrice : ∀ i x, ∀ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i → ∀ v : HaarV,
      let q := (originalChartTensorEquiv (registeredMaterialTensor n) hx).symm v
      stressMetricForm g x q q = 1 → ‖v‖ ≤ U)
    (bought₀ : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 0 δ₀ K₀)
    (bought₁ : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K₁)
    (movement : ((‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*K₁)*osc)*V ≤
      (2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U))⁻¹)
    (δkernel : ℝ) (kernelPos : 0 < δkernel)
    (hf : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Fin (inv.beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars inv raw z m ρ θ ds ε))
    (recovery : ∀ i, NominalUnitKernelRecoveryAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter (fun i x ↦ (fields.2.1 i x).2)
      (chart i) (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) δkernel δ₀)
    (bill guard : ℝ) (originalEntry : Pos),
    let δread := min δkernel (min δ₀ (osc/2))
    0 < δread ∧
    ∃ entry : Pos, (entry:ℝ) ≤ originalEntry ∧ (entry:ℝ) ≤ limit ∧
    ∀ (c : L → X) (s : Pos) (small : (s:ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
      (F : M → Target) (regular : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Target) ∞ F)
      (μ : ℝ) (hp : 0 < μ) (unit : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ entry →
      PhysicalCorrectionOrderAt atlas c s blocks g F μ weightL α guard stage (full stage) state →
      PhysicalIterationStandard atlas c s small blocks g F ((s:ℝ)*μ) stage state →
      (blocks stage).ε = blockExponent stage/2048 →
      (blocks stage).grade = Checks.outputGrade (blockExponent stage) →
      ‖state.low atlas c s‖ ≤ guard →
      let smoothWidth := state.width*state.amplitude^(blocks stage).ε
      (∀ i, let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        ∀ l, 0 < l → l ≤ need+1 → ∀ z ∈ atlas.observationSet c s i,
          smoothWidth^l * ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior z‖ ≤ bill+2) →
      let site := physicalMixedSite atlas geometry c s small (blocks stage) g F regular μ hp unit
        stage par.β par.beta_pos.le par.fine_width state
        (fun (_ : L) (_ : Letter) (_ : Model) => 0) (fun _ _ => 1)
      let radius := shellRadius*site.amplitude^par.β
    (∀ phase wave, registeredTaggedReceiver (q:=criticalDim n-n) tensor covectors basis spatial
      stage site phase wave packetsDue ownersDue margins (request stage) price) →
    ∀ (χ : RetainedSite n (inv.beforePulse+1) → M → ℝ)
      (strength : ℝ) (u : M → ReferenceAmbient n)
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
    ∀ (gap : ∀ j ≤ inv.beforePulse, ProjectionDoor (n:=n) (past j).F (past (j+1)).F)
      (owner : M → L),
    let t : Pos := ⟨33*site.amplitude^(blockExponent stage/2-blockExponent stage/640),
      mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)⟩
    let flightWidth : Pos := ⟨2*(t:ℝ),mul_pos (by norm_num) t.property⟩
    let w : Pos := ⟨(t:ℝ)/128,div_pos t.property (by norm_num)⟩
    let Jm := max 1 material
    (∀ x : M, let i := owner x
      ∃ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i ∧
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
      let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
      ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] HaarNrm u)
        (N : NormalMeanChart HaarV (criticalDim n-n) site.reference (site.chart i) site.σ)
        (y : Model),
      y ∈ N.domain ∧ (site.chart i).symm y = x ∧
      N.stress = tensor ∧ N.metric = (fun _ => met) ∧
      EqOn N.forcing ((integerFeedbackStressRead tensor) ∘ chartTensorField
        (site.chart i) site.demand.val) (Metric.closedBall y t) ∧
      Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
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
      WeightedJetBound Jm flightWidth E N.frame 2) →
      ∃ rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=criticalDim n-n) site (owner y) tensor met
        (nativeRadialLaws (fun (_ : core (owner y)) k ↦ (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : core (owner y)) k ↦ nativeSamplingUnitBall k)) radius y,
      ∃ part : ReachedGaussianPartition rooms,
      ∃ traces : ∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true,
      part.width = (fun x => (rooms x).radius/2) ∧ part.PhysicalBumps rooms w ∧
      (∀ y, (rooms y).radius = (t:ℝ)/4) ∧
      (∀ y, RegisteredMaterialWindow true (rooms y).normal (rooms y).packet.window
        (rooms y).center t t material rowCost inverseCost) ∧
      (∀ y, ∀ T ⊆ (rooms y).packet.window,
        (rooms y).packet.JointCoefficientPrice material w T (jointFee stage)) ∧
      ∀ order : ℕ,
      let x := blockExponent stage+2*par.β
      let spacing : Pos := ⟨Real.sqrt (site.amplitude^x)*site.amplitude^par.β,
        mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
          (Real.rpow_pos_of_pos site.positive _)⟩
      let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
      let C₁ := A*factor
      let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
      let halo := span*site.amplitude^(blockExponent stage/2-par.β)
      let nodeCount := counts stage
      ∃ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
      ∃ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
      (∀ i, RadialMomentStrata (arity i) degree nodeCount (allowances stage) ∧
        Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt nodeCount ≤ speeds stage) ∧
      ∃ packets : ∀ _ : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i spacing,
          RadialFixedMomentPacket (arity v.1) degree nodeCount,
      let Key := Σ _ : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i spacing × Fin nodeCount
      let center := fun a : Key => physicalLatticeSite (spacing:ℝ) a.2.2.1.2.val
      let zone := chargedVisibleClusterZone site.chart (fun a : Key => owner a.2.1.val)
        center (fun a => (rooms a.2.1.val).packet.window) halo
      let ratio := fun a : Key => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
        (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
          (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) ∧
      let own := fun a : Key => owner a.2.1.val
      let ref := fun a k => site.chart (own k) ((site.chart (own a)).symm (center a))
      let sheet := fun a : Key => (traces a.2.1.val).registered_sheet (anchors:=bank) a.2.2.1.1
      ∃ coords : Key → Key → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X,
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k => if a=k then idv else
        if ‖(coords a k).symm.toContinuousLinearMap‖ ≤ chargedReferenceJacobianPrice atlas geometry
          then coords a k else idv
      let frequencyRead := fun a k => if ref a k ∈ (rooms k.2.1.val).packet.window then
        fun t : radialMomentBody (arity k.2.1) =>
          chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
        else fun _ => 0
      let read := fun a k => frequencyRead a k (draw k)
      let clock := fun t : Bool => if t then site.amplitude^(blockExponent stage+2*par.β)
        else site.amplitude^blockExponent stage
      (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key),
        (some sg,letters) ∈ registeredClusterTests zone →
          let word := quarticOccurrenceWord sg letters
          let fast := decide (∃ _k ∈ word.support, true = true)
          ∃ a ∈ word.support, ∃ visible : ref a a ∈ (rooms a.2.1.val).packet.window,
            let frame := (rooms a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
            charge stage*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor covectors basis
              ((rooms a.2.1.val).normal.row (ref a a)) frame
              (∑ k ∈ word.support, ((word k:ℝ)*(clock fast/clock true)) • read a k)).det|) ∧
      let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i spacing)).symm
      let atoms := fun i k => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
        (packets 0 ⟨i,index i k⟩)
      let layout := Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i spacing))),
        Fin 1 × Fin nodeCount
      let ticket := registered_actual_ticket (fun i => part.chargedGridIndex rooms i spacing) nodeCount
      let d₀ : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage+2*par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i spacing)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
      ∀ (fresh revised : Family),
      let prior : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩
      let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms revised (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩
      let countEq : W.weight.count = Fintype.card layout := rfl
      ∀ (src₀ : Fin W.weight.count → FixedGaussianMaterial site)
        (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
      let phase := chargedPhaseRegister src₀ other
      let wave := chargedWaveRegister W.weight.count d₀ later
      let actual := site.withMaterialPhases (chargedPhaseRegister src₀ other) wave
      let geo := fun a : Fin W.weight.count =>
        part.chargedGridPhaseData rooms order spacing d₀ atoms (Fin.cast countEq a)
      let groups := fun a : Fin W.weight.count =>
        part.chargedGridRoom rooms order spacing atoms (Fin.cast countEq a)
      ∀ (original : MixedPrimaryCover actual prior),
      part.ChargedBufferedLayout rooms original src₀ geo groups →
      ∀ (cover : MixedPrimaryCover actual W), ChargedPhaseLayout cover src₀ geo →
      let h := site.amplitude
      let mesh : Pos := ⟨Real.sqrt (h^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let reach := Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/h^par.β))
      (∀ a, original.body a ⊆ Metric.closedBall (geo a).2.1 reach) →
      (∃ chosen : PrimaryFeedbackComponents actual grade₀ 1 1, chosen.selected = W) →
      cover.countRate = original.countRate → cover.loss = original.loss →
      original.countRate = costs.primaryCount.coefficient →
      (original.loss:ℝ) = (costs.primaryCount.loss:ℝ)*(par.β+par.η) →
      (∀ k : Fin 3, ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let width : Pos := ⟨Real.sqrt (h^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ a, ∀ z ∈ site.obs a, actual.observedVelocityWindow W a
          (quarticFeedbackSourceOrder grade₀ depth k) width costs.primary (par.β+par.η) 0 z) →
      ∀ (origins : L → X) (box : Finset (Fin n → ℤ))
        (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
          gridCardinalStencil (nativeChart (site.chart a) (origins a) mesh z) ⊆ box),
      let Cells := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
      let cellIndex := fun c : ↥Cells ↦ c.val.2
      let cellChart := fun c : ↥Cells ↦ c.val.1
      let partition := physicalGridPartition site.atlas site.center site.scale origins mesh box stencil
      let inside : ∀ c, tsupport (partition c) ⊆ (site.chart (cellChart c)).source :=
        fun c ↦ ((physicalGridPartition_spec site.atlas site.center site.scale origins mesh
          box stencil).2.2.2 c).trans (site.atlas.subordinate (cellChart c))
      registeredRoomPalettes site phase wave cover cellChart partition inside
        (fun c ↦ registeredWideWindow site origins mesh (cellChart c) (cellIndex c)) →
      let grid := secondPriceGrid actual W cover cellChart partition inside
      (∀ T : Set M, W.occupiedLetters T ⊆ prior.occupiedLetters
        (returnSourceRegion
          (fun t : ↥Cells => tsupport (physicalGridMask atlas c s origins mesh (cellChart t) (cellIndex t)))
          (fun t => registeredWideWindow site origins mesh (cellChart t) (cellIndex t)) T)) →
      ∀ (normal : MaterialGridMeanData (q:=criticalDim n-n) tensor covectors basis site
        phase wave stage grade₀ initialRates rawCost W W W 0),
      (∃ cut : ↥Cells → M → ℝ, ∀ a : Fin grid.count,
      let cell := mixedGridCell grid.labels a
      let origin := cellChart cell
      let V₀ := (site.chart origin).symm '' ball
        (nativeGridCenter (origins origin) mesh (cellIndex cell)) (materialGridRadius n mesh)
      let mask := physicalGridMask site.atlas site.center site.scale origins mesh origin (cellIndex cell)
      let plateau := cut cell
      ∀ slot : Fin W.weight.count,
      Sum.inl slot.val ∈ (mixedGridLabel grid.labels a).support →
      let key : Key := ⟨0,ticket.symm (Fin.cast countEq slot)⟩
      let l := key.2.1
      let j := key.2.2.1.1
      let c := (src₀ slot).center
      let R := rooms l.val
      let P := R.packet
      let N₁ := R.normal
      let o := owner l.val
      let ob := site.chart o
      let mark := radialMomentCommonRead P.sheet P.arity (arity l) (selected l) (draw key)
      let t := P.key j mark
      RegisteredActualOwnerPrice site (need+1) mesh V₀ mask plateau o ∧
      ∃ anchor ∈ tsupport mask,
      RegisteredActualProjectionWindow site par w o R.center (part.width l.val) P.window V₀ mask anchor ∧
      RegisteredActualSlotMomentBound site par comparison (blockExponent stage+2*par.β)
        c (ob anchor) ∧
      let count := h^(-(4*C₀*(par.β+par.η)))
      let rate := costs.primary
      ∃ (initialBill coefficient mag : ℝ), 0 ≤ mag ∧ mag ≤ h^((n:ℝ)*par.β/2)*mass ∧
      RegisteredActualDoubleRowPrices site (chargedPhaseRegister src₀ other) wave W par
        J₀ (need+1) slot o mask anchor rate ∧
      (∃ room : c ∈ P.window,
        R.RegisteredActualInitialVisits par W src₀ other wave slot mask plateau anchor rate
          J₀ (need+1) J₀ B₁ invoice c d₀ 1 floor freq (h^par.η) lower high j room t
          initialBill comparison coefficient J (r+1) dim power target material degree visit
          (purchasedVisitBill par visitFee solution initial h (registeredPrimaryWidth d₀))
          positionPrice (ledger.originalOuterShell ∧ budget) (need+1) cG G₀ Bβ (min total count) mag ∧
        P.RegisteredActualProfilePrices j c room t (P.registered_visit_basis c room).toBasis
          (h^par.η) ids fees h par.η cap)) →
      nativeSampledSecondResult (q:=criticalDim n-n) tensor covectors basis site phase wave
        stage spatial origins mesh cellIndex cover cellChart partition inside
        packetsDue ownersDue margins normal ∧
      nativeSampledPacketFailure (q:=criticalDim n-n) tensor covectors basis site phase wave
        stage spatial origins mesh cellIndex cover cellChart partition inside
        packetsDue ownersDue margins normal := by
  obtain ⟨floor,lower,freq,positiveFreq,fee,inversePaid,pricePos,dim,power,posDim,early⟩ :=
    NativeSampledQuadraticReadings.on_early_haar (ledger:=ledger) shell geometry covectors basis
      bank cash dimensional A δₐ one δpos compare carry charted covered
  refine ⟨floor,lower,freq,positiveFreq,fee,inversePaid,pricePos,?_⟩
  intro high
  refine ⟨dim,power,posDim,?_⟩
  intro earlyRates detPrice otherLoss required det request orders sheets layouts counts allowances speeds
  obtain ⟨layoutPaid,run⟩ := early earlyRates detPrice otherLoss required orders
  refine ⟨layoutPaid,?_⟩
  intro proposal₀ collar minimum rawPrice metric reserveFloor trunc₀ extra α weightL rowTable
    proposal full reserve materialAt inverseTable jointFee enough offer menu charge stage spatial
    index₀ quoted material rowCost inverseCost target degree positionPrice Bβ mass total visitFee
    solution old err comparison limit bound packetTotal control laterPacket laterOwner laterMargin
    packetsDue ownersDue margins price rawCost inverse kernel par grade₀ initialRates costs cG G₀
    B₁ invoice depth r J J₀ ids fees cap tensor met N slots grade need initial visit C₀ core budget
    held physical M₀ U V K₀ K₁ osc hPhysical hUnit hV hK ho meter relative unitPrice bought₀ bought₁
    movement δkernel kernelPos hf solved recovery bill guard originalEntry δread
  obtain ⟨entry,below,under,allFrames⟩ :=
    run proposal₀ collar minimum rawPrice metric reserveFloor trunc₀ extra α weightL rowTable stage spatial
      index₀ quoted positionPrice Bβ mass total visitFee solution old err comparison limit bound
      packetTotal control laterPacket laterOwner laterMargin bill guard originalEntry
  obtain ⟨readPositive,serve⟩ := allFrames held physical M₀ U V K₀ K₁ osc hPhysical hUnit hV hK ho
    meter relative unitPrice bought₀ bought₁ movement δkernel kernelPos hf solved recovery
  exact ⟨readPositive,entry,below,under,serve⟩

#print axioms NativeSampledQuadraticReadings.on_prepaid_haar

open GlobalEmbedding.NormalPolar
open scoped MatrixOrder

private theorem sampled_dimension_match (positive : 0 < n) :
    finrank ℝ Target = finrank ℝ Model + finrank ℝ HaarOutput := by
  simp only [finrank_euclideanSpace_fin]
  have bound : n*2 ≤ n*(n+1) := Nat.mul_le_mul_left n (by omega)
  unfold criticalDim
  omega

private theorem sampled_graph_radius {δread K : ℝ}
    (positive : 0 < δread) :
    0 < min δread ((1/8)/(1+|K|)) :=
  lt_min positive (div_pos (by norm_num) (by positivity))

private theorem sampled_graph_at_nominal
    {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart HaarV (criticalDim n-n) F e σ)
    (y : Model) {E : Set Model} (center : y ∈ E) (inside : E ⊆ N.domain)
    {δread K : ℝ}
    (metric : HaarV ≃L[ℝ] StrongDual ℝ HaarV)
    (nominal : (HaarV →L[ℝ] HaarOutput) × (Model →L[ℝ] HaarV →L[ℝ] HaarOutput))
    (close : ∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal <
      min δread ((1/8)/(1+|K|)))
    (reader : FullMetricRowJetPrice metric 1 K (N.row y)) :
    ∃ graph : KernelAtlasChart N.row (N.row y).ker y,
      graph.domain ⊆ N.domain ∧ graph.coordinates = (N.row y).ker.orthogonalProjectionOnto ∧
      (∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2) ∧ E ⊆ graph.domain := by
  have atY := inside center
  obtain ⟨graph,domain,projected,included,_⟩ :=
    exists_normalized_mean_kernel_graph_quantitative N y atY
  refine ⟨graph,by rw [domain]; exact inter_subset_left,projected,included,?_⟩
  have price := normalized_mean_kernel_cost_of_metric_price N y atY metric reader
  have cost : nativeKernelRowCost (N.row y) (N.onto y atY) ≤ 1+|K| :=
    price.trans (add_le_add le_rfl (le_abs_self K))
  have move (z : Model) (hz : z ∈ E) : _root_.dist (N.row z) nominal.1 < (1/8)/(1+|K|) := by
    have pair := close z hz
    change max (_root_.dist (N.row z) nominal.1)
      (_root_.dist (fderiv ℝ N.row z) nominal.2) < _ at pair
    exact (lt_of_le_of_lt (le_max_left _ _) pair).trans_le (min_le_right _ _)
  intro z hz
  rw [domain]
  refine ⟨inside hz,?_⟩
  have delta : ‖N.row z-N.row y‖ < (1/4)/(1+|K|) := by
    rw [←dist_eq_norm]
    have nearY := move y center
    rw [dist_comm] at nearY
    apply (dist_triangle (N.row z) nominal.1 (N.row y)).trans_lt
    have sum := add_lt_add (move z hz) nearY
    rwa [←add_div,show (1:ℝ)/8 + 1/8 = 1/4 by norm_num] at sum
  have h := (lt_div_iff₀ (show 0 < 1+|K| by positivity)).mp delta
  rw [mul_comm] at h
  exact (mul_le_mul_of_nonneg_right cost (norm_nonneg _)).trans_lt h

/-- Construct the chart family used by the prepaid Haar purchase. The
advertised price only uses the radius of the anchor purchase. Neither
the smaller kernel margin nor the later physical state can increase
this price. The comparison table and the original positive derivatives
are read at their actual order, independently of the correction order. -/
theorem FundedPolarChartCover.sampled_charts_from_measurements
    {groupCount : ℕ} {patchIndex : Type*} {patch : patchIndex → Set M}
    {collars : PrefixChartCollars atlas groupCount}
    (rooms : FundedPolarChartCover atlas collars patch)
    (geometry : MixedPriceGeometry atlas)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,Model) (chart i))
    (covered : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius}
    (bank : ledger.Anchors δ₀ positive tiny)
    (stage material : ℕ) (α : Pos)
    (weightL bill guard valueCost firstCost K P low high δkernel osc : ℝ)
    (pP : 0 < P)
    (valuePos : 0 < valueCost) (firstPrice : 0 ≤ firstCost) (readerPos : 0 < K)
    (lowPrice : 0 ≤ low) (highPrice : 0 ≤ high)
    (kernelPos : 0 < δkernel) (motionPos : 0 < osc)
    (bought : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K)
    (recovery : ∀ i, NominalUnitKernelRecoveryAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2)
      (chart i) (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) δkernel δ₀)
    (hf : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Fin (inv.beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars inv raw z m ρ θ ds ε)) :
    let δread := min δkernel (min δ₀ (osc/2))
    let precision := min δread ((1/8)/(1+|K|))
    let rowCost := max (valueCost+δ₀/2) (firstCost+δ₀/2)
    let Jm := max 1 material
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    0 < precision ∧ 0 < rowCost ∧
    ∃ entry > (0:ℝ), entry ≤ 1 ∧
    ∀ columnHeld > (0:ℝ),
    let held := 2*columnHeld*(valueCost+low)*K
    0 < held ∧
    ∀ (blocks : PhysicalTransferBlocks atlas) (c : L → Model) (s : Pos) (small : (s:ℝ) ≤ 1)
      (F : M → Target) (regular : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ F)
      (μ : ℝ) (hp : 0 < μ) (unit : μ ≤ 1) (order : ℕ)
      (state : PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ entry →
      PhysicalCorrectionOrderAt atlas c s blocks.block g F μ weightL α guard stage order state →
      PhysicalIterationStandard atlas c s small blocks.block g F ((s:ℝ)*μ) stage state →
      (blocks.block stage).ε = blockExponent stage/2048 →
    ∀ par : PhysicalFeedbackParameters n stage,
    ∀ priceOrder : ℕ, Jm+513 ≤ priceOrder →
      RegisteredFrozenStage tensor atlas (criticalDim n-n) c s small g F μ
        (blocks.block stage) stage priceOrder state par α bill P low high →
      let site := physicalMixedSite atlas geometry c s small (blocks.block stage) g F regular μ hp unit
        stage par.β par.beta_pos.le par.fine_width state
        (fun (_ : L) (_ : Letter) (_ : Model) => 0) (fun _ _ => 1)
    ∀ (χ : RetainedSite n (inv.beforePulse+1) → M → ℝ)
      (strength : ℝ) (u : M → ReferenceAmbient n)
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
    ∀ (gap : ∀ j ≤ inv.beforePulse, ProjectionDoor (n:=n) (past j).F (past (j+1)).F)
      (slot : M → M) (member : ∀ x, slot x ∈ rooms.centers),
    let owner : M → L := fun x ↦ rooms.chart (slot x)
    let t : Pos := ⟨33*site.amplitude^(blockExponent stage/2-blockExponent stage/640),
      mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)⟩
    let flightWidth : Pos := ⟨2*(t:ℝ),mul_pos (by norm_num) t.property⟩
    (∀ x : M, let i := owner x
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
      let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
      ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] HaarNrm u)
        (y : Model) (original : Model → HaarOutput →L[ℝ] Target)
        (change : Model → HaarOutput →L[ℝ] HaarOutput),
      c i+(s:ℝ) • y ∈ Metric.ball (atlas.chart i (slot x)) (rooms.radius (slot x)/8) ∧
      (site.chart i).symm y = x ∧
      let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
      let fn := nativePosition (site.reference ∘ ((atlas.chart i).symm : Model → M)) (c i) s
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
      ‖column‖ ≤ 1 ∧ (∀ v, columnHeld⁻¹*‖v‖ ≤ ‖column v‖) ∧
      ‖measured y‖ ≤ valueCost ∧ ‖fderiv ℝ measured y‖ ≤ firstCost ∧
      _root_.dist (measured y,fderiv ℝ measured y) nominal < precision/2) →
    ∀ x : M, let i := owner x
      ∃ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i ∧
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
      let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
      ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] HaarNrm u)
        (N : NormalMeanChart HaarV (criticalDim n-n) site.reference (site.chart i) site.σ)
        (y : Model),
      y ∈ N.domain ∧ (site.chart i).symm y = x ∧
      N.stress = tensor ∧ N.metric = (fun _ => met) ∧
      EqOn N.forcing ((integerFeedbackStressRead tensor) ∘ chartTensorField
        (site.chart i) site.demand.val) (Metric.closedBall y t) ∧
      Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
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
  intro δread precision rowCost Jm tensor met
  have hread : 0 < δread := lt_min kernelPos (lt_min positive (half_pos motionPos))
  have hp₀ : 0 < precision := sampled_graph_radius (K:=K) hread
  have tol : precision ≤ δread := min_le_left _ _
  have anchorTol : precision ≤ δ₀ := tol.trans ((min_le_right _ _).trans (min_le_left _ _))
  have kernelTol : precision ≤ δkernel := tol.trans (min_le_left _ _)
  have rowPrice : 0 < rowCost := (add_pos valuePos (half_pos positive)).trans_le (le_max_left _ _)
  let span := min 1 ((α:ℝ)/(4*P))
  have pSpan : 0 < span := lt_min zero_lt_one (div_pos α.property (by positivity))
  obtain ⟨billed,_,priceEq,maxEntry,posEntry,unitEntry,available⟩ :=
    rooms.registered_interpolated_chart (qFrame:=criticalDim n-n)
      tensor g stage Jm (le_max_left _ _) α P valueCost firstCost K low high span precision
      α.property pP.le firstPrice readerPos.le lowPrice highPrice pSpan hp₀
  have pays : billed ≤ rowCost := by
    rw [priceEq]
    have half := div_le_div_of_nonneg_right anchorTol (by norm_num : (0:ℝ) ≤ 2)
    exact max_le_max (add_le_add le_rfl half) (add_le_add le_rfl half)
  refine ⟨hp₀,rowPrice,maxEntry,posEntry,unitEntry,?_⟩
  intro columnHeld heldPos held
  have framePrice : 0 < held := mul_pos
    (mul_pos (mul_pos (by norm_num) heldPos) (add_pos_of_pos_of_nonneg valuePos lowPrice)) readerPos
  refine ⟨framePrice,?_⟩
  intro blocks c s small F regular μ hp unit order state entered source std exp
    par priceOrder highEnough frozen site
    χ strength u height h₀ hu hh hi door radii slopes pulseWidth pulseSlope baseRecipe
    initialGraph actualColumns past gap slot member owner t flightWidth elected x i
  let smoothWidth := state.width*state.amplitude^(blocks.block stage).ε
  let u₀ := smoothWidth*state.amplitude^(blockExponent stage/1024)
  obtain ⟨pw,_,up,_,_,twice,short,buyChart⟩ :=
    available blocks c s small F regular μ weightL guard order state std source exp entered par
  obtain ⟨frames,y,original,action,place,back,columnUnit,columnLower,atValue,atFirst,central⟩ :=
    elected x
  obtain ⟨_,observed,chooseChart⟩ := buyChart (slot x) (member x) y place
  let O := Metric.ball y (4*u₀)
  have centerO : y ∈ O := Metric.mem_ball_self (mul_pos (by norm_num) up)
  have obs : O ⊆ atlas.observationSet c s i :=
    fun z hz ↦ (observed (Metric.ball_subset_closedBall hz)).1
  have into : O ⊆ (site.chart i).target :=
    fun z hz ↦ (observed (Metric.ball_subset_closedBall hz)).2
  let point := c i+(s:ℝ) • y
  have cut : point ∈ tsupport (atlas.cutoff i) := by
    have here := obs centerO
    change y ∈ tsupport (nativeOuterCutoff (atlas.cutoff i) (c i) s) at here
    rwa [nativeOuterCutoff_tsupport] at here
  have old : x ∈ originalCutoffBody atlas chart i := by
    refine ⟨point,cut,?_⟩
    refine Eq.trans ?_ back
    change (extChartAt 𝓘(ℝ,Model) (chart i)).symm point = (atlas.chart i).symm point
    exact (congrArg (fun e : PartialEquiv M Model => e.symm point) (charted i)).symm
  have hx := originalCutoffBody_source atlas chart i
    (by simpa only [←charted i] using atlas.supportCutoff i) old
  let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
  let fn := nativePosition (site.reference ∘ ((atlas.chart i).symm : Model → M)) (c i) s
  let moved := carrierTransportedFrame prior fn original
  let column := (moved y).comp (action y)
  let measured := physicalMaterialShapeRow tensor μ fn moved action
  let normRef := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp column
  let normRow := physicalMaterialShapeRow tensor μ fn normRef
    (fun _ ↦ ContinuousLinearMap.id ℝ HaarOutput)
  let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
  let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
  let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
  let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
    (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
  let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
    (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
  let frame := completeObservationMap labels (HaarNrm x) (frames x)
  let nominal := (frame.comp (shape mark),
    ((ContinuousLinearMap.compL ℝ HaarV HaarRaw HaarOutput) frame).comp (fast mark))
  obtain ⟨reader,ξ,right,left,gram,_⟩ :=
    native_measured_gram_from_history (fields:=fields) (weak:=weak) (labels:=labels)
      (atlas:=atlas) (chart:=chart) (spray:=spray) bank χ strength u height h₀ hu hh hi door
      radii slopes pulseWidth pulseSlope gap charted hf solved i x hx old s δkernel δ₀ precision
      K 1 le_rfl hp₀ anchorTol anchorTol kernelTol (bought i) (recovery i) frames measured y central
  obtain ⟨lower,weighted,frozenRows⟩ :=
    frozen.on_observation_window pw i column columnUnit O obs
  have highSlope : WeightedJetBound (Jm+513) ⟨smoothWidth,pw⟩ O (fderiv ℝ fn) P :=
    ⟨weighted.1,fun k hk z hz ↦ weighted.2 k (hk.trans highEnough) z hz⟩
  have originalPrice (z : Model) (hz : z ∈ O) :
      ‖iteratedFDeriv ℝ 1 normRow z‖ ≤ low ∧
      ∀ k, 0 < k → k ≤ Jm+513 → smoothWidth^k*‖iteratedFDeriv ℝ k normRow z‖ ≤ high :=
    ⟨(frozenRows z hz).1,fun k hk top ↦ (frozenRows z hz).2 k hk (top.trans highEnough)⟩
  obtain ⟨N,affine,_,stress,metric,atRow,_,atFrame,observedD,domain,force,_,nearPair,
    inverse,_,prices⟩ :=
    chooseChart original action lower highSlope originalPrice columnUnit atValue atFirst
      nominal central reader (sampled_dimension_match pos)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ξ right left gram
  let E := Metric.closedBall y (2*(t:ℝ))
  have atY : y ∈ E := Metric.mem_closedBall_self flightWidth.property.le
  have sub : E ⊆ O := Metric.closedBall_subset_ball
    (twice.trans_lt (by linarith only [up] : u₀ < 4*u₀))
  have rawFirst (z : Model) (hz : z ∈ E) : ‖fderiv ℝ normRow z‖ ≤ low := by
    simpa only [norm_iteratedFDeriv_one] using (frozenRows z (sub hz)).1
  have atCost : ‖N.row y‖ ≤ valueCost := by rw [atRow]; exact atValue
  obtain ⟨_,_,_,per,_⟩ := frozen
  have firstBound : WeightedJetBound 1 ⟨1,zero_lt_one⟩ O (fderiv ℝ fn) P :=
    ⟨(per i).2.2.1.1,fun k hk z hz ↦ (per i).2.2.1.2 k hk z (obs hz)⟩
  let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
  let offset := (s:ℝ)⁻¹ • site.reference ((atlas.chart i).symm (c i))
  have centered (z : Model) : fn z = (s:ℝ)⁻¹ •
      (site.reference ∘ ((site.chart i).symm : Model → M)) z-offset := smul_sub (s:ℝ)⁻¹ _ _
  have facts := source.native_source small
  have smooth := (prepaid_physical_chart_immersion site.reference facts.1 facts.2.1
    (site.chart i) (native.maximal i)).1
  have lowFrame := registered_interpolated_frame_lower tensor s μ site.reference (site.chart i)
    fn offset y Metric.isOpen_ball into α.property pP flightWidth.property.le
    (short.trans (min_le_left _ _)) (short.trans (min_le_right _ _)) sub
    valuePos lowPrice heldPos readerPos smooth centered lower firstBound column columnLower
    rawFirst N affine atFrame atCost met inverse
  obtain ⟨graph,within,coordinates,inclusion,contains⟩ :=
    sampled_graph_at_nominal N y atY domain met nominal nearPair (inverse y atY)
  have sourceBall : Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i :=
    ((Metric.closedBall_subset_closedBall (by linarith only [t.property] :
      (t:ℝ)/2 ≤ 2*(t:ℝ))).trans observedD).trans
      (observed_inside_physical_source site chart charted covered i)
  obtain ⟨row,slope,frameBound⟩ := prices flightWidth le_rfl E Set.Subset.rfl
  refine ⟨hx,old,frames,N,y,domain atY,back,stress,metric,force,sourceBall,
    graph,within,coordinates,inclusion,contains,observedD,
    fun z hz ↦ (nearPair z hz).trans_le tol,lowFrame,?_,?_,frameBound⟩
  · exact ⟨row.1.trans pays,fun k hk z hz ↦ (row.2 k hk z hz).trans pays⟩
  · exact ⟨slope.1.trans pays,fun k hk z hz ↦ (slope.2 k hk z hz).trans pays⟩

#print axioms FundedPolarChartCover.sampled_charts_from_measurements

private theorem sampled_measured_pair_priced {Y Z : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    {actual nominal : Y × Z} {precision radius base : ℝ}
    (central : _root_.dist actual nominal < precision/2) (limit : precision ≤ radius)
    (priced : ‖nominal.1‖ ≤ base ∧ ‖nominal.2‖ ≤ base) :
    ‖actual.1‖ ≤ base+radius/2 ∧ ‖actual.2‖ ≤ base+radius/2 := by
  have cap : ‖actual‖ ≤ base+radius/2 := calc
    ‖actual‖ = ‖actual-nominal+nominal‖ := congrArg norm (sub_add_cancel actual nominal).symm
    _ ≤ ‖actual-nominal‖+‖nominal‖ := norm_add_le _ _
    _ ≤ base+radius/2 := by
      rw [←dist_eq_norm, add_comm]
      exact add_le_add (show ‖nominal‖ ≤ base from max_le priced.1 priced.2)
        (central.le.trans (div_le_div_of_nonneg_right limit (by norm_num : (0:ℝ) ≤ 2)))
  exact ⟨(show ‖actual.1‖ ≤ ‖actual‖ from le_max_left _ _).trans cap,
    (show ‖actual.2‖ ≤ ‖actual‖ from le_max_right _ _).trans cap⟩

/-- Pick the original owner once, before the chart scale or failed state.
The complete nominal pair is uniformly priced on the actual compact cutoff
bodies. Its price pays the measured value and derivative at every original
point, so the election only has to compare the pair and bound the column. -/
theorem FundedPolarChartCover.sampled_charts_at_original_points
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
      (terminalSolvedScalars inv raw z m ρ θ ds ε)) :
    let slot := rooms.registered_room_centers.choose
    let owner : M → L := fun x ↦ rooms.chart (slot x)
    ∃ base > (0:ℝ),
    let valueCost := base+δ₀/2
    let rowCost := max (valueCost+δ₀/2) (valueCost+δ₀/2)
    ∀ (stage material : ℕ) (α : Pos)
    (weightL bill guard K P low high δkernel osc : ℝ)
    (pP : 0 < P) (readerPos : 0 < K)
    (lowPrice : 0 ≤ low) (highPrice : 0 ≤ high)
    (kernelPos : 0 < δkernel) (motionPos : 0 < osc)
    (bought : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K)
    (recovery : ∀ i, NominalUnitKernelRecoveryAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2)
      (chart i) (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) δkernel δ₀),
    let δread := min δkernel (min δ₀ (osc/2))
    let precision := min δread ((1/8)/(1+|K|))
    let Jm := max 1 material
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    0 < precision ∧ 0 < rowCost ∧
    ∃ entry > (0:ℝ), entry ≤ 1 ∧
    ∀ columnHeld > (0:ℝ),
    let held := 2*columnHeld*(valueCost+low)*K
    0 < held ∧
    ∀ (blocks : PhysicalTransferBlocks atlas) (c : L → Model) (s : Pos) (small : (s:ℝ) ≤ 1)
      (F : M → Target) (regular : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ F)
      (μ : ℝ) (hp : 0 < μ) (unit : μ ≤ 1) (order : ℕ)
      (state : PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ entry →
      PhysicalCorrectionOrderAt atlas c s blocks.block g F μ weightL α guard stage order state →
      PhysicalIterationStandard atlas c s small blocks.block g F ((s:ℝ)*μ) stage state →
      (blocks.block stage).ε = blockExponent stage/2048 →
    ∀ par : PhysicalFeedbackParameters n stage,
    ∀ priceOrder : ℕ, Jm+513 ≤ priceOrder →
      RegisteredFrozenStage tensor atlas (criticalDim n-n) c s small g F μ
        (blocks.block stage) stage priceOrder state par α bill P low high →
      let site := physicalMixedSite atlas geometry c s small (blocks.block stage) g F regular μ hp unit
        stage par.β par.beta_pos.le par.fine_width state
        (fun (_ : L) (_ : Letter) (_ : Model) => 0) (fun _ _ => 1)
    ∀ (χ : RetainedSite n (inv.beforePulse+1) → M → ℝ)
      (strength : ℝ) (u : M → ReferenceAmbient n)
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
    let t : Pos := ⟨33*site.amplitude^(blockExponent stage/2-blockExponent stage/640),
      mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)⟩
    let flightWidth : Pos := ⟨2*(t:ℝ),mul_pos (by norm_num) t.property⟩
    (∀ x : M, let i := owner x
      let y := (s:ℝ)⁻¹ • (atlas.chart i x-c i)
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
      let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
      ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] HaarNrm u)
        (original : Model → HaarOutput →L[ℝ] Target)
        (change : Model → HaarOutput →L[ℝ] HaarOutput),
      let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
      let fn := nativePosition (site.reference ∘ ((atlas.chart i).symm : Model → M)) (c i) s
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
      ‖column‖ ≤ 1 ∧ (∀ v, columnHeld⁻¹*‖v‖ ≤ ‖column v‖) ∧
      _root_.dist (measured y,fderiv ℝ measured y) nominal < precision/2) →
    ∀ x : M, let i := owner x
      ∃ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i ∧
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (s:ℝ) x
      let time := (pulseWidth:ℝ)⁻¹*baseRecipe.pulsePhase x
      ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] HaarNrm u)
        (N : NormalMeanChart HaarV (criticalDim n-n) site.reference (site.chart i) site.σ)
        (y : Model),
      y ∈ N.domain ∧ (site.chart i).symm y = x ∧
      N.stress = tensor ∧ N.metric = (fun _ => met) ∧
      EqOn N.forcing ((integerFeedbackStressRead tensor) ∘ chartTensorField
        (site.chart i) site.demand.val) (Metric.closedBall y t) ∧
      Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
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
  intro slot owner
  have trusted := rooms.registered_room_centers.choose_spec
  have member : ∀ x, slot x ∈ rooms.centers := trusted.1
  have physical := trusted.2.1
  have late := trusted.2.2
  have cut (i : L) : tsupport (atlas.cutoff i) ⊆
      (extChartAt 𝓘(ℝ,Model) (chart i)).target := by
    simpa only [←charted i] using atlas.supportCutoff i
  let body := originalCutoffBody atlas chart
  have inside (i : L) : body i ⊆ (extChartAt 𝓘(ℝ,Model) (chart i)).source :=
    originalCutoffBody_source atlas chart i (cut i)
  obtain ⟨base,bp,buy⟩ := nominalPacket_complete_first_price basis₀ inv raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2)
    (registeredMaterialTensor n) chart body
    (fun i ↦ originalCutoffBody_compact atlas chart i (cut i)) inside smooth hf hd hsf hds solved
  refine ⟨base,bp,?_⟩
  intro valueCost rowCost stage material α weightL bill guard K P low high δkernel osc
    pP readerPos lowPrice highPrice kernelPos motionPos bought recovery
    δread precision Jm tensor met
  have valuePos : 0 < valueCost := add_pos bp (half_pos positive)
  obtain ⟨precise,rowPositive,entry,entryPos,unitEntry,acquired⟩ :=
    rooms.sampled_charts_from_measurements (ledger:=ledger) geometry charted covered bank
      stage material α weightL bill guard valueCost valueCost K P low high δkernel osc
      pP valuePos valuePos.le readerPos lowPrice highPrice kernelPos motionPos bought recovery hf solved
  refine ⟨precise,rowPositive,entry,entryPos,unitEntry,?_⟩
  intro columnHeld heldPos held
  obtain ⟨framePos,read⟩ := acquired columnHeld heldPos
  refine ⟨framePos,?_⟩
  intro blocks c s small F regular μ hp unit order state entered source std exp
    par priceOrder highEnough frozen site
    χ strength u height h₀ hu hh hi door radii slopes pulseWidth pulseSlope baseRecipe
    initialGraph actualColumns past gap t flightWidth elected
  refine read blocks c s small F regular μ hp unit order state entered source std exp
    par priceOrder highEnough frozen χ strength u height h₀ hu hh hi door radii slopes
    pulseWidth pulseSlope gap slot member ?_
  intro x i angle time
  let y := (s:ℝ)⁻¹ • (atlas.chart i x-c i)
  obtain ⟨frames,original,action,columnUnit,columnLower,central⟩ := elected x
  obtain ⟨_,_,_,back,placement,_⟩ := late c s small x
  have active : x ∈ body i := by
    refine ⟨atlas.chart i x,subset_tsupport _ ((physical x).2.2.1.trans_ne one_ne_zero),?_⟩
    exact (congrArg (fun e : PartialEquiv M Model ↦ e.symm (atlas.chart i x)) (charted i)).symm.trans
      ((atlas.chart i).left_inv (physical x).1)
  have nominalBound := buy s i x active time labels (frames x)
  have limit : precision ≤ δ₀ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have both := sampled_measured_pair_priced central limit nominalBound
  exact ⟨frames,y,original,action,placement,back,columnUnit,columnLower,both.1,both.2,central⟩

#print axioms FundedPolarChartCover.sampled_charts_at_original_points

end Quadratic
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.FirstJetClass GlobalEmbedding.NormalPolar
open Incidence.ActualCopies DirectedMasterFunding CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance sampledRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sampledSqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation:max "Model" => CriticalEmbedding.E n
local notation:max "IM" => 𝓘(ℝ,Model)
local notation:max "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation:max "Amb" => ReferenceAmbient n
local notation:max "Arr" => FourColumnFamily n Amb
private local instance sampledOldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance sampledOldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance sampledOldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation:max "Nrm" => normalSpace (I := IM) f
open CategoryTheory
open scoped Manifold
local notation:max "Label" => Fin (4*n)
local notation:max "Raw" => (Label → FourEnergy →L[ℝ] Amb)
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation:max "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation:max "orderₚ" => (materialPulseInterval 4).2.1.le
local notation:max "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation:max "Site" => RetainedSite n («D».beforePulse+1)
local notation:max "Q" => ((n-2)*(n-1)/2)
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse

variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation:max "H₁" => Hdebit ε ratios rp rt strength
local notation:max "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation:max "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : Placed)

local notation:max "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation:max "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation:max "physicalHeight" => inventoryHeight «D» height
local notation:max "initial" => referenceGraph u physicalHeight s
local notation:max "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation:max "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
local notation:max "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation:max "αp" => (A*rp)
local notation:max "αt" => (A*rt)
local notation:max "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Scale) (pulseWidth : Scale)
local notation:max "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤bCount,ProjectionDoor (n := n) (st j).F (st (j+1)).F)
local notation:max "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation:max "prior" => st bCount
local notation:max "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation:max "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation:max "table" => Th time
local notation:max "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))
variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Scale)
local notation:max "ψ" => originalPaidCopyWeight core copies
local notation:max "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation:max "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation:max "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation:max "paid" => criticalHistoryColumns «D» h₇ columns
local notation:max "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation:max "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation:max "Target" => CriticalEmbedding.E (criticalDim n)

variable {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation:max "Cells" => physicalTerminalLabels H₁
local notation:max "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation:max "pull" i:arg => ((atlas.chart i).symm : Model → M)
variable {atlas}
variable (U : PrefixChartCollars atlas bCount)
variable (fund cap τ : ℝ)
open SignedPencils.P04 Installation.TerminalShapeBudget
private local instance sampledNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation:max "Rnormal" => Fin ((2*n-1)-n)
variable (names : Fin (criticalDim n-n) ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
open Installation.PulseStageMetricBudget
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable (blocks : PhysicalTransferBlocks atlas)
local notation:max "State" => PhysicalIterationState (n:=n) (M:=M)
open MeasureTheory Endpoint.PrimaryGaussianTransport Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped NNReal MeasureTheory
local notation "SampleV" => StressCoordinateModel n
local notation "SampleOut" => CriticalEmbedding.E (criticalDim n-n)
local notation "SampleRaw" => (CriticalEmbedding.E (bCount+1) × Amb)

include hh in
/-- The actual initial installation provides both the metric comparison
and the two positive rows at the reference. Use the very same installed
map in the smoothed pair, the frozen observations and the Haar chart.
The amplitude gate below is the precomputed gate of the fixed owners.
It has no argument for a strength or a completed installation. -/
theorem sampled_charts_from_funded_columns
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geometry : MixedPriceGeometry atlas)
    (covered : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    {shellRadius : ℝ}
    {ledger : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
      (fun _ _ k ↦ nativeSamplingUnitBall k) shellRadius}
    {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius}
    (bank : ledger.Anchors δ₀ positive tiny)
    (stage material : ℕ) (α₀ : Scale)
    (weightL bill guard K P low high δkernel osc : ℝ)
    (pP : 0 < P) (readerPos : 0 < K)
    (lowPrice : 0 ≤ low) (highPrice : 0 ≤ high)
    (kernelPos : 0 < δkernel) (motionPos : 0 < osc)
    (bought : ∀ i, NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight radius₁ B spray q (fun h x ↦ (fields.2.1 h x).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K)
    (recovery : ∀ i, NominalUnitKernelRecoveryAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight radius₁ B spray q (fun h x ↦ (fields.2.1 h x).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) δkernel δ₀)
    (rank : ∀ i, NominalFullRowRankAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight radius₁ B spray q (fun h x ↦ (fields.2.1 h x).2) (chart i) (registeredMaterialTensor n) g
      (originalCutoffBody atlas chart i) (criticalDim n-n) δkernel)
    (μpos : 0 < αt) (μone : αt ≤ 1)
    (posGuard : 0 < guard) (analytic : ℕ → ℝ) (pAnalytic : ∀ k, 0 < analytic k)
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks)
      (analytic:=analytic) (hα:=pAnalytic) (guard:=guard) (hg:=posGuard)
      (fun x ↦ s • height x) cb db Fout terminalWidth αt)
    {G : ℕ} (two : 2 ≤ G)
    (referenceRows : ∀ (centers : «ι» → Model) (i : «ι») (y : Model),
      y ∈ atlas.observationSet centers terminalWidth i →
      ∀ j : ℕ, 1 ≤ j → j ≤ G → ‖iteratedFDeriv ℝ (j+1)
        (nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth) y‖ ≤ 1/2) :
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    let slot := rooms.registered_room_centers.choose
    let owner := fun x ↦ rooms.chart (slot x)
    let purchase := rooms.sampled_charts_at_original_points (ledger:=ledger) geometry
      charts covered bank smoothWeight hd hflag hsite rawSmooth solve.2.1
    let valueCost := purchase.choose+δ₀/2
    let rowCost := max (valueCost+δ₀/2) (valueCost+δ₀/2)
    let gate := purchase.choose_spec.2 stage material α₀ weightL bill guard K P low high
      δkernel osc pP readerPos lowPrice highPrice kernelPos motionPos bought recovery
    let entry := gate.2.2.choose
    let held := 2*strength*(valueCost+low)*K
    let δread := min δkernel (min δ₀ (osc/2))
    let precision := min δread ((1/8)/(1+|K|))
    let tol := precision/2
    0 < entry ∧ entry ≤ 1 ∧ 0 < rowCost ∧ 0 < held ∧ 0 < tol ∧
    ∀ (cap₂ : ℝ), guard ≤ cap₂ →
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas tensor tol cap₂ →
    ∀ (starts : «ι» → Model → Local)
    (laws : ∀ a ∈ rooms.centers, ∀ center : Model, let i := rooms.chart a
      let start := starts i center
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
        i a center start ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
        i a center start ∧
      OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
        tensor i a center start tol),
    let cut (i : «ι») : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i ↦ fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x ↦ (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (cut i))
      (originalCutoffBody_source atlas chart i (cut i))
    (∀ a ∈ rooms.centers, let i := rooms.chart a
      completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates i).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href immRef chart charts a)*(rates i).2) ≤ tol/4) →
    ∀ (centers : «ι» → Model) (small : (terminalWidth:ℝ) ≤ 1),
    ∀ (state : State) (budget : ℕ → ℝ) (order : ℕ),
      state.amplitude ≤ entry →
      state.amplitude ≤ finiteExitCap atlas blocks budget guard posGuard stage →
      ‖state.low atlas centers terminalWidth‖ ≤ guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt
        weightL α₀ guard stage order state →
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      (blocks.block stage).ε = blockExponent stage/2048 →
    let Jm := max 1 material
    ∀ (par : PhysicalFeedbackParameters n stage) (priceOrder : ℕ), Jm+513 ≤ priceOrder →
      RegisteredFrozenStage tensor atlas (criticalDim n-n) centers terminalWidth small g Fout αt
        (blocks.block stage) stage priceOrder state par α₀ bill P low high →
    let site := physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage)
      g Fout installed.1 αt μpos μone stage par.β par.beta_pos.le par.fine_width state
      (fun (_ : «ι») (_ : ℕ ⊕ ℕ) (_ : Model) ↦ 0) (fun _ _ ↦ 1)
    let t : Scale := ⟨33*site.amplitude^(blockExponent stage/2-blockExponent stage/640),
      mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)⟩
    let flightWidth : Scale := ⟨2*(t:ℝ),mul_pos (by norm_num) t.property⟩
    ∀ x : M, let i := owner x
      ∃ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i ∧
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (terminalWidth:ℝ) x
      let pulseTime := (pulseWidth:ℝ)⁻¹*innerData.pulsePhase x
      ∃ (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
        (N : NormalMeanChart SampleV (criticalDim n-n) site.reference (site.chart i) site.σ)
        (y : Model),
      y ∈ N.domain ∧ (site.chart i).symm y = x ∧
      N.stress = tensor ∧ N.metric = (fun _ => met) ∧
      EqOn N.forcing ((integerFeedbackStressRead tensor) ∘ chartTensorField
        (site.chart i) site.demand.val) (Metric.closedBall y t) ∧
      Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
      ∃ graph : KernelAtlasChart N.row (N.row y).ker y,
      graph.domain ⊆ N.domain ∧ graph.coordinates = (N.row y).ker.orthogonalProjectionOnto ∧
      (∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2) ∧
      let E := Metric.closedBall y (2*(t:ℝ))
      E ⊆ graph.domain ∧ E ⊆ atlas.observationSet centers terminalWidth i ∧
      let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,pulseTime)
      let shape := nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ ↦ 1) B spray q (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
      let fast := nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ ↦ 1) B spray q (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
      let frame := completeObservationMap names (Nrm x) (frames x)
      let nominal := (frame.comp (shape mark),
        ((ContinuousLinearMap.compL ℝ SampleV SampleRaw SampleOut) frame).comp (fast mark))
      (∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < δread) ∧
      (∀ z ∈ E, ∀ u : SampleOut, held⁻¹*‖u‖ ≤ ‖N.frame z u‖) ∧
      WeightedJetBound Jm flightWidth E N.row rowCost ∧
      WeightedJetBound Jm flightWidth E (fderiv ℝ N.row) rowCost ∧
      WeightedJetBound Jm flightWidth E N.frame 2 := by
  intro tensor met slot owner purchase valueCost rowCost gate entry held δread precision tol
  have precise : 0 < precision := gate.1
  have fit : tol ≤ δkernel :=
    (half_le_self precise.le).trans ((min_le_left _ _).trans (min_le_left _ _))
  have used := gate.2.2.choose_spec
  obtain ⟨framePrice,build⟩ := used.2.2 strength (zero_lt_one.trans_le hs)
  refine ⟨used.1,used.2.1,gate.2.1,framePrice,half_pos precise,?_⟩
  intro cap₂ guarded early starts laws cut rates charges centers small state budget order
    paidEntry reached paidLow source std exp Jm par priceOrder highEnough frozen site t flightWidth
  obtain ⟨_,_,_,metric,_⟩ := installed.2.2.2.2 centers
  have reference : NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout := by
    intro i y hy
    exact ⟨referenceRows centers i y hy 1 le_rfl ((by decide : 1 ≤ 2).trans two),
      referenceRows centers i y hy 2 (by decide) two⟩
  have measured := registered_measured_at_room_centers
    (place:=place) (hh:=hh) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (U:=U) (cap:=cap) (fund:=fund) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=tensor) (blocks:=blocks)
    basis₀ href solve hs rangeχ marked immRef rad geom rot hd hflag hsite smoothWeight
    chart charts tol δkernel fit rank starts laws μpos μone cap₂ guard posGuard guarded early
    installed.1 metric charges centers small reference stage state budget weightL α₀ order
    reached paidLow source
  exact build blocks centers terminalWidth small Fout installed.1 αt μpos μone order state
    paidEntry source std exp par priceOrder highEnough frozen
    χ strength u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door width α pulseWidth αp doors measured

#print axioms sampled_charts_from_funded_columns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
