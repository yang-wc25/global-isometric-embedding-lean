import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Coefficients.NativeChargedPrimaryReceivers
import CriticalEmbedding.Coefficients.NativeChargedLatticeLetters
import CriticalEmbedding.Coefficients.NativePhysicalHermiteOperators
import CriticalEmbedding.Coefficients.NativePureOrdinaryRows
import CriticalEmbedding.Coefficients.NativePureOrdinarySchwartzPrice
import CriticalEmbedding.Coefficients.NativeMovingTaylorCore
import CriticalEmbedding.Coefficients.NativeFullOffsetRemainder
import CriticalEmbedding.Coefficients.NativeBandGaussianPlans
import CriticalEmbedding.Coefficients.NativeSpatialJetReading
import CriticalEmbedding.Coefficients.NativeIntegratedObservationRemainder
import CriticalEmbedding.Coefficients.NativeIntegratedGramReadings
import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom
import CriticalEmbedding.Coefficients.NativeReachedGaussianTables
import CriticalEmbedding.Convergence.PhysicalChargedDouble
import CriticalEmbedding.Feedback.GroundParameterMenu
import CriticalEmbedding.Feedback.MeasuredMaterialGeometry
import CriticalEmbedding.Endpoint.RegisteredReturnCovectors
import CriticalEmbedding.Coefficients.NativeSpatialAmplitudeMoments
import CriticalEmbedding.Coefficients.PhysicalHermiteWhitening
import CriticalEmbedding.Coefficients.PhysicalHermitePrimitive
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Correction.Phase1.OccupationDivisionChecks
import CriticalEmbedding.Correction.Phase1.HermiteTensorSpan
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase
import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaIncidence
import CriticalEmbedding.NewBatch07.Sublevel.UniformRadialSublevel
import CriticalEmbedding.NewBatch07.Sublevel.AffineDensity
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Sum

/-! Smoothed terminal stress jets on one elected critical-dimensional
installation, with the positive terminal width and material centers
that generated its measured jet tables. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => IM.prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B q y i => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e ratios p t cost => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B spray q pulse => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse


variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=H₁.family a x v w)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : Placed)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1


local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Scale) (pulseWidth : Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤bCount,ProjectionDoor (n := n) (st j).F (st (j+1)).F)
local notation "rows" => historyDebit (n := n) innerData columns initial width α pulseWidth αp
local notation "slope" => historySlope α αp
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "table" => Th time
local notation "zeroValue" x v w => (formalTrigMean ((table).residualGram H₁ A x v w) +
  ∑ i∈H₁.axes,formalTrigMean ((table).masterGram H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (st j).F)
local notation "errs" => ActualMetricHistory.stageError moves rows slope

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "pull" i => ((atlas.chart i).symm : Model → M)
local notation "chartBill" i => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i win fund rad => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i win fund rad => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "grade" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry entrySpec.1 entrySpec.2.1
local notation "Prefix" a => nativePrefixGramError innerData paid physical width α pulseWidth αp (atlas.chart a)
local notation "receipt" i U charge hist c₀ c₁ held =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := materialRawDecode q)
    (atlas := atlas) i grade U (fun _ => charge) hist c₀ c₁ held

variable {atlas}
variable (U : PrefixChartCollars atlas bCount)
local notation "ord" t => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t => prefixRatio t (Fin.last bCount)
local notation "termR" τ t => totalRatio τ t


local notation "debit" held τ t => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation "col" held u p => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε


open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame≃Fin bCount⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held u pl =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names
local notation "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation "ballAt" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "initialBall" a => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)


open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare Model)

/-- Keep the extreme widths and funded centers together with the
first-table estimate and the joint demand/shape state at every block. -/
def OriginalSmoothedShapeHistory (radius L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u pl,∀ bound>(0:ℝ),∃ base : Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Scale) (p e : Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalRefinedShapeStates (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
              material blocks analytic guard hg starts L₀ α₀ radius

theorem OriginalMeasuredShapeHistory.smoothed
    (radius L₀ α₀ ax R : ℝ) (shapeOrder G : ℕ) (charge fund B₀ low P column bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (μpos : 0<A*totalRatio τ t) (μone : A*totalRatio τ t≤1) (cap₂ : ℝ) (priced : guard≤cap₂)
    (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas material radius cap₂)
    (source : OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (rooms:=rooms) (names:=names)
      material radius L₀ α₀ ax R shapeOrder G charge fund B₀ low P column bill hist fees held τ t A fee η u pl) :
    OriginalSmoothedShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (rooms:=rooms) (names:=names)
      material radius L₀ α₀ shapeOrder G charge fund bill hist fees held τ t A fee η u pl := by
  obtain ⟨seeds,bases⟩ := source
  refine ⟨seeds,?_⟩
  intro bound positive
  obtain ⟨base,limited,unit,rawTables,width,p,e,payment,doors,entrance,heightOk,first,analyticAt,
    axisAt,err,init,fixed,oldCap,oldBound,reads,starts,receipts,shape⟩ := bases bound positive
  refine ⟨base,limited,unit,rawTables,width,p,e,payment,doors,entrance,heightOk,first,
    oldCap,oldBound,starts,receipts,?_⟩
  exact original_refined_shape_states (seeds:=seeds) (doors:=doors) (seed:=seed) (spray:=spray)
    (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (cap:=oldCap) (fund:=fund)
    (τ:=τ) (terminalWidth:=e) material blocks analytic hα guard hg starts L₀ α₀ radius cap₂
    μpos μone priced early heightOk entrance first analyticAt shape

/-- A single early tolerance controls the smoothed native stress jet
of every state entered by the original quartic schedule. -/
theorem elect_original_smoothed_shape_history (tolerance : ℝ) (hTolerance : 0<tolerance)
    (shapeOrder : ℕ) (hShape : 1≤shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ fund>(0:ℝ),∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,0≤bill ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalSmoothedShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α shapeOrder G charge fund bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,elect⟩ :=
    elect_original_measured_shape_history (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      material tolerance hTolerance shapeOrder hShape unitCutoff refSmooth refImm regular ranged
      hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,?_⟩
  intro room positive cap compare velocity
  obtain ⟨chosen,quartic,mc,mcPos,metric,atRequest⟩ := elect room positive cap compare velocity
  refine ⟨chosen,quartic,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨U,rooms,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨U,rooms,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨ax,hx,R,hR,B₀,low,hl,P,hP,column,hc,fund,hf,hist,fees,bill,hb,pick⟩ := atHeld held large
  refine ⟨fund,hf,hist,fees,bill,hb,?_⟩
  intro tcap htcap acap hacap
  obtain ⟨τ,hτ,below,t,ht,maxA,maxPos,within,fee,hfee,atA⟩ := pick tcap htcap (min acap 1) (lt_min hacap zero_lt_one)
  refine ⟨τ,hτ,below,t,ht,maxA,maxPos,within.trans (min_le_left _ _),fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,stored⟩ := atA A hA
  have posμ : 0<A*totalRatio τ t := mul_pos hA.1 (mul_pos hτ.1 (Finset.prod_pos fun j _ => (ht j).1))
  have unitRate : totalRatio τ t≤1 :=
    (mul_le_of_le_one_right hτ.1.le (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2
  have unitμ := (mul_le_of_le_one_right hA.1.le unitRate).trans ((hA.2.le.trans within).trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,?_⟩
  exact OriginalMeasuredShapeHistory.smoothed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=positive) (U:=U) (rooms:=rooms) (names:=names)
    material tolerance L α ax R shapeOrder G charge fund B₀ low P column bill hist fees held τ t A fee η u pl
    posμ unitμ cap₂ (cap.trans guarded) smoothTwo stored


/-- The actual last map of the selected history, in the literal critical
Euclidean target. This definition retains the same pulse and terminal
widths and the same projection doors as its correction certificates. -/
def originalMeasuredTerminalMap : M → Target := Fout

section SignedMetricHistory

open Module CriticalEmbedding.SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)

local notation "signedShell" basis₀ chart i =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) tensor g (originalCutoffBody atlas chart i)


section NormalMeanConsumer

local notation "Stateₙ" => PhysicalIterationState (n:=n) (M:=M)

variable (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)
variable (fund cap τ : ℝ)

local notation "measuredRow" a₀ c₀ w₀ small₀ j₀ p₀ =>
  originalSmoothedPolarOperator (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) tensor blocks a₀ c₀ w₀ small₀ j₀ p₀

/-- One physical comparison state has a normal-mean chart with the actual
row, its complete first derivative, and the original smoothed tensor.
Its local payment covers every true unit kernel stress in a closed ball. -/
def OriginalNormalMeanState
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : Stateₙ) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model) : Prop :=
  let i := rooms.chart a
  let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  let e := native.chart i
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let current := installedPosition Fout state.position σ
  let demand := originalTransferDemand g current σ state.amplitude
  let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
    native.cutoff state.position demand
  let comparison := installedPosition Fout pair.1 σ
  let row := measuredRow a centers start small stage state
  let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
  ∃ N : NormalMeanChart Fibre qFrame comparison e σ,
    e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
    N.row y=row y ∧ fderiv ℝ N.row y=fderiv ℝ row y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
    OriginalNormalMeanRooms (names:=names) (place:=place) (doors:=doors) (hh:=hh)
      (width:=width) (pulseWidth:=pulseWidth) (g:=g) (atlas:=atlas)
      (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i x hx N y ∧
    FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i N y
      (fun z₀ => centers i+(terminalWidth:ℝ) • z₀) forcing

/-- The slot, budget, terminal map and native charts are those of one
signed iteration. The normal chart and its finite local payments are
constructed after reaching a state, without changing its earlier prices. -/
def OriginalNormalMeanIteration
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (request : ℕ→ℝ) (room : ℝ) (roomPos : 0<room)
    (starts : «ι»→Model→Local) (L₀ α₀ : ℝ) : Prop :=
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
    (∀ j,0<budget j ∧ budget j≤request j) ∧ budget 0=request 0 ∧
    installedQuarticAmplitude atlas blocks budget room roomPos=
      installedQuarticAmplitude atlas blocks request room roomPos ∧
    EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room roomPos ∧
    ∀ x : M,∃ y : Model,
      let a := slot x
      let i := rooms.chart a
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
      ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : Stateₙ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request room roomPos →
        state.amplitude≤finiteExitCap atlas blocks budget room roomPos stage →
        ‖state.low atlas centers terminalWidth‖≤room →
        PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state ∧
        OriginalNormalMeanState (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
          (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
          (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
          (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
          tensor basis₀ metric coords chart law support r a centers (starts i (centers i))
          small stage state x hx y

include hh in
/-- Convert the entire full-rank iteration, rather than an independently
chosen pointwise geometry. Both hypotheses on the amplitude, the low
bound and the standard-class certificate stay exactly those of the source. -/
theorem OriginalSignedIteration.normal_mean_iteration
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (request : ℕ→ℝ) (room : ℝ) (roomPos : 0<room)
    (starts : «ι»→Model→Local) (L₀ α₀ : ℝ)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (source : OriginalSignedIteration (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r request room roomPos starts L₀ α₀ true) :
    OriginalNormalMeanIteration (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r request room roomPos starts L₀ α₀ := by
  obtain ⟨slot,member,states⟩ := source
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨small,budget,bounds,zero,same,reference,atPoint⟩ := states centers
  refine ⟨small,budget,bounds,zero,same,reference,?_⟩
  intro x
  obtain ⟨y,coordinates,hx,atState⟩ := atPoint x
  refine ⟨y,coordinates,hx,?_⟩
  intro stage state standard amplitude entered low
  obtain ⟨analyticHere,ranked⟩ := atState stage state standard amplitude entered low
  refine ⟨analyticHere,?_⟩
  exact reached_finite_normal_mean_prices_all (names:=names) (rooms:=rooms)
    (width:=width) (pulseWidth:=pulseWidth) (hh:=hh) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (doors:=doors) (blocks:=blocks) (tensor:=tensor) basis₀ metric positive coords chart preferred
    law support r (slot x) centers (starts (rooms.chart (slot x)) (centers (rooms.chart (slot x))))
    small stage state L₀ α₀ room smooth analyticHere x hx y coordinates ranked.1 ranked.2

end NormalMeanConsumer

/-- The metric start and every signed comparison state share one literal
terminal map. The fixed seed and last-width ceiling precede all requests
for a smaller base width. -/
def OriginalSignedMetricHistory
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (requireRank : Bool := false) : Prop :=
  0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧
  ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ bound>(0:ℝ),
    ∃ base : Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u
        (A*totalRatio τ t) entry grade base ∧
      ∃ (width : Fin bCount→Scale) (p e : Scale),(∀ k,(width k:ℝ)≤base) ∧
        (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
        let trajectory := realize (n:=n) (recipe held) (col held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F e (A*totalRatio τ t) ∧
          OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
          ∃ savedCap : ℝ,savedCap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι»→Model→Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (∀ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalSignedIteration (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
              tensor basis₀ metric coords chart law support r analytic guard hg starts L₀ α₀ requireRank


include hh in
/-- Every smaller-width request keeps the same purchased seed and one
terminal map. Its embedded metric entrance and actual normal-mean
iteration are obtained from that map, with its original funded windows. -/
theorem OriginalSignedMetricHistory.normal_mean_starts
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (source : OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl true) :
    0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ bound>(0:ℝ),
      ∃ (width : Fin bCount→Scale) (p e : Scale),(∀ k,(width k:ℝ)≤bound) ∧
        (p:ℝ)≤bound ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
        let trajectory := realize (n:=n) (recipe held) (col held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F e (A*totalRatio τ t) ∧
          ∃ savedCap : ℝ,savedCap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι»→Model→Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (∀ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalNormalMeanIteration (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks) (names:=names) (rooms:=rooms)
              tensor basis₀ metric coords chart law support r analytic guard hg starts L₀ α₀ := by
  obtain ⟨μpos,μone,seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound boundPos
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,installed,first,savedCap,savedBound,starts,windows,nodes⟩ := buy bound boundPos
  refine ⟨width,p,e,(fun k => (widthBound k).trans within),pulseBound.trans within,
    terminalBound,ratio,terminalLast,runDoors,installed,savedCap,savedBound,starts,windows,?_⟩
  exact OriginalSignedIteration.normal_mean_iteration
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks) (names:=names) (rooms:=rooms)
    tensor basis₀ metric positive coords chart preferred law support r analytic guard hg starts
    L₀ α₀ installed.1 nodes


include hh in
/-- Spend the already selected absolute width once. The correction
entrance, retained height, reference windows and signed iteration all
come from the projection doors and starts of this same terminal run. -/
theorem PricedMeasuredTerminalHistory.signed_metric_history
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (L₀ α₀ cap₂ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ)
    (charge fund upper lower stages column bill : ℝ) (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (heldLarge : 1≤held) (μpos : 0<A*totalRatio τ t) (μone : A*totalRatio τ t≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (source : PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol
      tol L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl := by
  obtain ⟨seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound positive
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,allFees,run⟩ := buy bound positive
  obtain ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,nodes⟩ :=
    MeasuredTerminalRun.signed_iteration_with_height
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=t) (pl:=pl) (chosenSeeds:=seeds) (tensor:=tensor)
      (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ)
      (charge:=charge) (fund:=fund) (width:=width) (pulseWidth:=p) (terminalWidth:=e)
      basis₀ metric coords href solve heldLarge rangeχ marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance supports mass analytic hα guard hg
      L₀ α₀ cap₂ axisPrice initialPrice shapeOrder G upper lower stages column bill hist fees
      base μpos μone guarded early run allFees
  have installed := OriginalInstalledHeight.measured_embedded_start
    (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    entrance heightOk hdist
  refine ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,?_,first,savedCap,savedBound,starts,windows,nodes⟩
  simpa only [originalMeasuredTerminalMap] using installed

include hh in
/-- The same terminal map carries its embedded metric start and full
physical row rank at every protected smoothed iteration state. The rank
allowance is paid before the common width; no frame or map is reselected. -/
theorem PricedMeasuredTerminalHistory.full_rank_signed_metric_history
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (L₀ α₀ cap₂ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ)
    (charge fund upper lower stages column bill : ℝ) (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (heldLarge : 1≤held) (μpos : 0<A*totalRatio τ t) (μone : A*totalRatio τ t≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (source : PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol
      tol L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl true := by
  obtain ⟨seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound positive
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,allFees,run⟩ := buy bound positive
  obtain ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,nodes⟩ :=
    MeasuredTerminalRun.full_rank_signed_iteration
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=t) (pl:=pl) (chosenSeeds:=seeds) (tensor:=tensor)
      (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ)
      (charge:=charge) (fund:=fund) (width:=width) (pulseWidth:=p) (terminalWidth:=e)
      basis₀ metric coords href solve heldLarge rangeχ marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance rankBought supports mass analytic hα guard hg
      L₀ α₀ cap₂ axisPrice initialPrice shapeOrder G upper lower stages column bill hist fees
      base μpos μone guarded early run allFees
  have installed := OriginalInstalledHeight.measured_embedded_start
    (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    entrance heightOk hdist
  refine ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,?_,first,savedCap,savedBound,starts,windows,nodes⟩
  simpa only [originalMeasuredTerminalMap] using installed


/-- A single paid program yields arbitrary smaller terminal widths, while
the final map supplies the metric entrance and the full signed row geometry
for every protected correction state. All choices precede the amplitudes. -/
def OriginalFullRankMetricProgram
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (shapeOrder : ℕ) : Prop :=
  ∃ L₀ α₀ radius : ℝ,0<L₀ ∧ 0<α₀ ∧ 0<radius ∧ radius≤1 ∧
    ∀ room : ℝ,∀ roomPos : 0<room,room≤radius → ∀ comparison velocity : ℕ→ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
    ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ→ℝ,∀ req : ∀ j,0<request j,
      let initial := weightInitialAllowance request mc
      let hp := weightInitialAllowance_pos req mcPos
      let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ regions : FundedPolarChartCover atlas collar (referencePolarPatch f),
      ∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ fund>(0:ℝ),∃ hist : «ι»→HistoryPrices,∃ fees : «ι»→FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
      ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ ∃ t : Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧ ∃ fee>(0:ℝ),
      ∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M→Amb,
      ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
        OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
          (hα:=hp) (guard:=room) (hg:=roomPos) (U:=collar) (names:=names) (rooms:=regions)
          tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
          hist fees held τ t A fee η u pl true

include hh in
/-- Consume the actual purchased width histories. The upper amplitude is
capped before selecting its value, so the same terminal amplitude is positive
and at most one without choosing a different graph or installation. -/
theorem MeasuredShapePurchase.full_rank_signed_metric_program
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (tolPos : 0<tol) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor tol shapeOrder) :
    OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis₀ metric coords chart law support r shapeOrder := by
  obtain ⟨_,cap₂,pos₂,one₂,early,L₀,α₀,radius,hL,hα,hr,unit,guarded,elect⟩ :=
    MeasuredShapePurchase.purchase_terminal_widths_observed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol tolPos tol shapeOrder purchase
  refine ⟨L₀,α₀,radius,hL,hα,hr,unit,?_⟩
  intro room roomPos cap comparison velocity
  obtain ⟨chosen,quartic,mc,mcPos,metricPaid,atRequest⟩ := elect room roomPos cap comparison velocity
  refine ⟨chosen,quartic,mc,mcPos,metricPaid,?_⟩
  intro request req
  let initial := weightInitialAllowance request mc
  let hp := weightInitialAllowance_pos req mcPos
  let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨axis,haxis,initialPrice,hfirst,upper,lower,hl,stages,hstages,column,hcolumn,
    fund,hfund,hist,fees,bill,hbill,pick⟩ := atHeld held large
  refine ⟨fund,hfund,hist,fees,bill,hbill,?_⟩
  intro ratioCap hRatio amplitudeCap hAmplitude
  obtain ⟨τ,hτ,below,_,t,ht,maxA,hmax,within,fee,hfee,atA⟩ :=
    pick ratioCap hRatio (min amplitudeCap 1) (lt_min hAmplitude zero_lt_one)
  have maxOne : maxA≤1 := within.trans (min_le_right _ _)
  refine ⟨τ,hτ,below,t,ht,maxA,hmax,within.trans (min_le_left _ _),maxOne,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,paid⟩ := atA A hA
  have positiveRatio : 0<totalRatio τ t := by
    change 0<τ*(∏ i,t i)
    exact mul_pos hτ.1 (Finset.prod_pos fun i _ => (ht i).1)
  have unitRatio : totalRatio τ t≤1 := by
    change τ*(∏ i,t i)≤1
    exact (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2
  have μpos : 0<A*totalRatio τ t := mul_pos hA.1 positiveRatio
  have μone : A*totalRatio τ t≤1 :=
    (mul_le_of_le_one_right hA.1.le unitRatio).trans (hA.2.le.trans maxOne)
  refine ⟨η,hη,u,pl,?_⟩
  exact PricedMeasuredTerminalHistory.full_rank_signed_metric_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=chosen) (analytic:=initial) (hα:=hp) (guard:=room) (hg:=roomPos)
    (U:=collar) (names:=names) (rooms:=regions) tensor basis₀ metric coords href imm solve rangeχ
    marked rad geom rot hd hflag hsite smooth chart charts law support r tol fits book allowance
    rankBought supports mass hdist L₀ α₀ cap₂ axis initialPrice shapeOrder G charge fund upper lower
    stages column bill hist fees held τ t A fee η u pl (hmin.trans large) μpos μone (cap.trans guarded) early paid


open scoped Matrix.Norms.Elementwise

include hh in
/-- The original preferred Gaussian election supplies the orbit book, the
kernel recovery and full row rank at one common positive tolerance. Haar
measure and the compact unit sampling balls are fixed here, before any
terminal width or amplitude. No late normal frame is an extra input. -/
theorem PreferredMeasuredGaussianProgram.full_rank_metric_program
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ v : Fibre,v≠0→0<metric v v) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ r>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
        OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
          tensor basis₀ metric coords chart
          (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
          (fun _ _ k => nativeSamplingUnitBall k) r shapeOrder := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  obtain ⟨r,rPos,tol,tolPos,fits,book,allowance,rankBought⟩ :=
    FiniteGaussianChartRooms.original_rank_recovery_and_sampling
      (tensor:=tensor) (names:=names) (spray:=live) (q:=p) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chart charts
      chartRooms geom fields.1 rawSmooth hd hflag hsite solve.2.1 metric positive coords
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ _ => inferInstance)
      (fun _ _ k => nativeSamplingUnitBall k) (fun _ _ k => nativeSamplingUnitBall_compact k)
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,rPos,?_⟩
  intro shapeOrder high
  exact MeasuredShapePurchase.full_rank_signed_metric_program
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names)
    tensor basis₀ metric coords href imm solve rangeχ marked rad geom rotation hd hflag hsite fields.1
    chart charts (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k => nativeSamplingUnitBall k) r tol tolPos fits book allowance rankBought
    (fun _ _ k => nativeSamplingUnitBall_compact k)
    (fun _ _ k => nativeSamplingUnitBall_pos k volume) hdist shapeOrder (purchase tol tolPos shapeOrder high)


include hh in
/-- The critical register fixes the material tensor, output names and
positive coordinate metric. The complete original matrix rows and the
signed metric histories are properties of the same returned rotation. -/
theorem RegisteredPreferredGaussianProgram.full_rank_metric_program
    (basis₀ : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (program : RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
        (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) (c : M)
        (src : x∈(extChartAt IM c).source),
        OriginalCriticalPacketRows (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
          (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (B:=B') (q:=p) (spray:=live) pulse x angle frame src) ∧
      ∃ r>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
        OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
          (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) basis₀
          (registeredStressCoordinateMetric n) basis₀ chart
          (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
          (fun _ _ k => nativeSamplingUnitBall k) r shapeOrder := by
  have preferred := RegisteredPreferredGaussianProgram.to_preferred
    (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) chart charts imm program
  obtain ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,rPos,menus⟩ :=
    PreferredMeasuredGaussianProgram.full_rank_metric_program
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n)
      basis₀ (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
      basis₀ href imm solve rangeχ marked rad geom hd hflag hsite chart charts hdist preferred
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_,r,rPos,menus⟩
  intro pulse x angle frame center src
  exact ElectedPulseGeometry.complete_registered_rows (spray:=live) imm rad geom rotation
    pulse x angle frame src

end SignedMetricHistory

#print axioms OriginalSignedIteration.normal_mean_iteration
#print axioms OriginalSignedMetricHistory.normal_mean_starts
#print axioms PricedMeasuredTerminalHistory.signed_metric_history
#print axioms PricedMeasuredTerminalHistory.full_rank_signed_metric_history
#print axioms MeasuredShapePurchase.full_rank_signed_metric_program
#print axioms PreferredMeasuredGaussianProgram.full_rank_metric_program
#print axioms RegisteredPreferredGaussianProgram.full_rank_metric_program


/-- The endpoint reserve is chosen before the physical blocks. The caller
then supplies the exact observed family already used by the installation;
the endpoint does not elect a second family with merely equal prices. -/
def ObservedFixedQuarticEndpoint (metric auxiliary : Reference.Draft.Metric n M)
    (A₀ : BufferedScalarAtlas «ι» n M) (price₀ : ℝ) : Prop :=
  ∀ {a : ℕ} (P : Target→L[ℝ] CriticalEmbedding.E a) {cb₀ db₀ : ℝ},0<cb₀ → 0<db₀ →
    ∃ reserve : ℝ,0<reserve ∧ (‖P‖*price₀)*reserve<cb₀ ∧
      2*((‖P‖*price₀)*reserve)<db₀ ∧
      ∀ comparison velocity : ℕ→ℝ≥0,∀ chosen : PhysicalTransferBlocks A₀,
        ObservedQuarticBlockPrices chosen comparison velocity →
        ∀ (room : ℝ) (roomPos : 0<room),room≤reserve →
        ∀ (budget β : ℕ→ℝ),(∀ j,0<budget j) → (∀ j,0≤β j) →
          (∀ j,2*β j≤blockExponent j/4096) →
        ∀ (F : M→Target),ContMDiff IM 𝓘(ℝ,Target) ∞ F →
        ∀ (centers : «ι»→Model) (scale : Scale) (small : (scale:ℝ)≤1)
          (amplitude : ℝ),0<amplitude → amplitude≤1 →
        ∀ (initial : ℝ) (positive : 0<initial) (unit : initial<1),
          let σ := (scale:ℝ)*amplitude
          let cap := finiteExitCap A₀ chosen budget room roomPos
          let first := PhysicalIterationState.first (n:=n) (M:=M) initial positive unit
          PhysicalIterationStandard A₀ centers scale small chosen.block metric F σ 0 first →
          initial≤cap 0 →
          QuarticReturnAvailable A₀ centers scale small chosen.block metric F σ β cap room →
          letI : RiemannianBundle (TangentSpace IM : M→Type _) := ⟨auxiliary.toRiemannianMetric⟩
          Reference.Draft.heightMargins (P ∘ F)
            (fun x y : M => (riemannianEDist IM x y).toReal) cb₀ db₀ →
          FixedScaleQuarticResult A₀ chosen.block metric F centers scale small amplitude
            β cap room initial positive unit

/-- The local physical series theorem applies to the observed family that
was retained by the width purchase. Its finite producer and displayed
limit use exactly that family and the installed starting map. -/
theorem exists_observed_fixed_quartic_endpoint
    (metric auxiliary : Reference.Draft.Metric n M) (A₀ : BufferedScalarAtlas «ι» n M)
    (cutoff : ∀ i y,|A₀.cutoff i y|≤1) :
    ∃ price₀ : ℝ,0<price₀ ∧ ObservedFixedQuarticEndpoint metric auxiliary A₀ price₀ := by
  obtain ⟨price₀,positive₀,uniform⟩ :=
    exists_uniform_local_physical_pair_series metric auxiliary A₀
  refine ⟨price₀,positive₀,?_⟩
  intro a P cb₀ db₀ positiveCb positiveDb
  obtain ⟨reserve,reservePos,chord,value,use⟩ := uniform P positiveCb positiveDb
  refine ⟨reserve,reservePos,chord,value,?_⟩
  intro comparison velocity chosen observed
  have grades := fun j => (observed.prices j).1
  have eps := fun j => (observed.prices j).2.1
  intro room roomPos inReserve budget β budgetPos betaPos betaSmall F smooth centers scale small
    amplitude amplitudePos amplitudeOne initial positive unit σ cap first standard entered producer
  letI : RiemannianBundle (TangentSpace IM : M→Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  let system := finiteExitSystem A₀ centers scale small chosen.block metric F σ β cap room
  let adjusted := physicalUniformThreshold A₀ chosen.block budget room roomPos
  have continuation := finiteExitContinuation_of_quartic A₀ cutoff chosen grades eps
    centers scale small (observed.observe centers scale small) metric F smooth σ
    (mul_pos scale.property amplitudePos).ne' budget β budgetPos betaPos betaSmall room roomPos producer
  have edges (j : ℕ) (p q : PhysicalIterationState (n:=n) (M:=M)) (op : system.raw j p q) :
      Nonempty (LocalPhysicalPairEdge A₀ (chosen.block j) metric F ((scale:ℝ) • p.position)
        ((scale:ℝ) • q.position) ((scale:ℝ) • p.move q) j centers scale small amplitude
        p.amplitude (chosen.block j).velocityPrice (β j)) := by
    have increasing : (chosen.block j).grade≤(chosen.block (j+1)).grade := by
      rw [grades j,grades (j+1)]
      exact physicalOutputGrade_mono j
    have paid := physicalPairBounds_of_finite_step A₀ metric centers scale small chosen.block F smooth
      amplitude amplitudePos β cap room j p q increasing op
    exact ⟨physicalPairEdge_of_finite_return op grades (eps j) (betaPos j) (betaSmall j) paid.1 paid.2⟩
  have zero : system.position first=system.reference :=
    PhysicalIterationState.first_low A₀ centers scale initial positive unit
  have smoothZero : ContMDiff IM 𝓘(ℝ,Target) ∞ ((scale:ℝ) • first.position) := by
    change ContMDiff IM 𝓘(ℝ,Target) ∞ ((scale:ℝ) • (0:M→Target))
    rw [smul_zero]
    exact contMDiff_const
  have height₀ : Reference.Draft.heightMargins
      (fun x => P (installedPosition F ((scale:ℝ) • first.position) amplitude x))
      (fun x y : M => (riemannianEDist IM x y).toReal) cb₀ db₀ := by
    have projected : (fun x : M => P (installedPosition F ((scale:ℝ) • first.position) amplitude x)) =
        (P:Target→CriticalEmbedding.E a) ∘ F := by
      funext x
      simp only [first,PhysicalIterationState.first,Pi.smul_apply,Pi.zero_apply,
        smul_zero,installedPosition,add_zero,Function.comp_apply]
    rw [projected]
    exact height
  obtain ⟨run,limit⟩ := use chosen (PhysicalIterationState (n:=n) (M:=M))
    (A₀.JetSpace centers scale 0 3 Target) room roomPos inReserve system adjusted β
    (fun j => (physicalUniformThreshold_spec A₀ chosen.block budget room roomPos budgetPos j).1)
    betaPos betaSmall centers scale small amplitude amplitudePos amplitudeOne first standard positive unit
    entered zero continuation F (fun p => (scale:ℝ) • p.position) (fun _ p q => (scale:ℝ) • p.move q)
    smooth smoothZero edges height₀
  refine ⟨run,?_⟩
  rwa [physicalSeries_first_eq_installedQuarticSeries run F scale amplitude] at limit

#print axioms exists_observed_fixed_quartic_endpoint


/-- The installed metric entrance may be reused after the analytic tail
has been reduced. Equality at grade zero preserves the original initial
amplitude, while the endpoint receives the exact observed block family. -/
theorem ObservedFixedQuarticEndpoint.embedded_starts
    {price₀ : ℝ} (endpoint : ObservedFixedQuarticEndpoint g g atlas price₀)
    (height₀ : M→CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) (positiveCb : 0<cb₀) (positiveDb : 0<db₀) :
    ∃ reserve : ℝ,0<reserve ∧ (‖criticalHeightReadout n h₇‖*price₀)*reserve<cb₀/2 ∧
      2*((‖criticalHeightReadout n h₇‖*price₀)*reserve)<db₀/2 ∧
      ∀ comparison velocity : ℕ→ℝ≥0,∀ chosen : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices chosen comparison velocity →
        ∀ (room : ℝ) (roomPos : 0<room),room≤reserve →
        ∀ (initial : ℕ→ℝ) (initialPos : ∀ j,0<initial j) (β : ℕ→ℝ),
          (∀ j,0≤β j) → (∀ j,2*β j≤blockExponent j/4096) →
        ∀ (F : M→Target) (scale : Scale) (amplitude : ℝ),0<amplitude → amplitude≤1 →
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial) (hα:=initialPos)
            (guard:=room) (hg:=roomPos) height₀ cb₀ db₀ F scale amplitude →
        ∀ (centers : «ι»→Model) (small : (scale:ℝ)≤1) (budget : ℕ→ℝ),
          (∀ j,0<budget j) → budget 0=initial 0 →
          let h := installedQuarticAmplitude atlas chosen initial room roomPos
          let seed₀ := installedQuarticAmplitude_spec atlas chosen initial initialPos room roomPos
          let cap₀ := finiteExitCap atlas chosen budget room roomPos
          QuarticReturnAvailable atlas centers scale small chosen.block g F
            ((scale:ℝ)*amplitude) β cap₀ room →
          FixedScaleQuarticResult atlas chosen.block g F centers scale small amplitude β cap₀
            room h seed₀.1 seed₀.2.1 := by
  obtain ⟨reserve,positive,chord,value,use⟩ :=
    endpoint (criticalHeightReadout n h₇) (half_pos positiveCb) (half_pos positiveDb)
  refine ⟨reserve,positive,chord,value,?_⟩
  intro comparison velocity chosen observed room roomPos fits initial initialPos β betaPos betaSmall
    F scale amplitude amplitudePos amplitudeOne installed centers small budget budgetPos sameZero h seed₀ cap₀ producer
  obtain ⟨smooth,closed,height,finite,entrances⟩ := installed
  obtain ⟨oldSmall,table,entered,elliptic,zero,low⟩ := entrances centers
  have standard : PhysicalIterationStandard atlas centers scale small chosen.block g F
      ((scale:ℝ)*amplitude) 0 (PhysicalIterationState.first h seed₀.1 seed₀.2.1) := entered.1
  have paid : h≤cap₀ 0 := by
    change h≤finiteExitCap atlas chosen budget room roomPos 0
    rw [finiteExitCap_congr_at atlas chosen budget initial room roomPos 0 sameZero]
    exact entered.2.2.2.1
  exact use comparison velocity chosen observed room roomPos fits budget β budgetPos betaPos betaSmall
    F smooth centers scale small amplitude amplitudePos amplitudeOne h seed₀.1 seed₀.2.1
    standard paid producer height

#print axioms ObservedFixedQuarticEndpoint.embedded_starts

section ActualMixedSource
open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal
/-- The closed carrier windows are fixed using only the original cutoff atlas.
In particular their transition prices can be read before any native origins,
terminal radius, reached comparison state or source placement. -/
theorem exists_original_mixed_price_geometry (chart : «ι»→M)
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    ∃ G : MixedPriceGeometry atlas,∀ i,originalCutoffBody atlas chart i⊆interior (G.window i) := by
  classical
  have valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←preferred i] using atlas.supportCutoff i
  have each (i : «ι») : ∃ K : Set M,IsCompact K ∧ originalCutoffBody atlas chart i⊆interior K ∧
      K⊆(atlas.chart i).source := by
    apply exists_compact_between (originalCutoffBody_compact atlas chart i (valid i)) (atlas.chart i).open_source
    simpa only [preferred i] using originalCutoffBody_source atlas chart i (valid i)
  choose K compact interiorK covered using each
  exact ⟨⟨K,fun i => (compact i).isClosed,covered⟩,interiorK⟩

variable {Sg : Type} [NormedAddCommGroup Sg] [InnerProductSpace ℝ Sg] [FiniteDimensional ℝ Sg]
  (jt : Sg≃ₗ[ℝ] SymmetricSquare Model)
  (base : Basis (Fin n) ℝ Model) (metric : Sg≃L[ℝ] StrongDual ℝ Sg) (xy : Basis (Fin n) ℝ Model)
  (chart : «ι»→M)
local notation "unitS" i => nominalUnitChartCore base «D» raw z m ρ sf θ d ds ε δ C code weight
  (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)
variable (law : (i : «ι») → (unitS i) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (i : «ι») → (unitS i) → ∀ k,Set (NativeMarkSource 96 k))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)

/-- The base point of a terminal stress core is the material point of the
reached comparison, even if the compact nominal shell was originally
described as the image of the uncharted global stress kernel. -/
theorem original_normal_mean_core_member
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (r : ℝ)
    (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Sg qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (hits : OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) jt base metric xy chart law support r i x hx N y) :
    x∈originalCutoffBody atlas chart i := by
  have cut : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←preferred i] using atlas.supportCutoff i
  have into := originalCutoffBody_source atlas chart i cut
  obtain ⟨_,v,ker,unit⟩ := actual_full_row_unit_stress base «D» jt g x hx names (N.row y) (N.onto y hy)
  obtain ⟨old,_,_,_,signs⟩ := hits v ker unit
  obtain ⟨R,wR,_⟩ := signs 1 (Or.inl rfl)
  obtain ⟨p,_,_,foot,a,t,_,_,_,_,eq⟩ := R.subset wR
  have chartEq := congrArg (fun v => v.1.1) eq
  change extChartAt IM (chart i) p.val.2.1.proj=extChartAt IM (chart i) x at chartEq
  have same := (extChartAt IM (chart i)).injOn (into foot) hx chartEq
  exact same ▸ foot

variable (fund cap τ : ℝ)
local notation "obsState" r a centers start small stage state x hx y =>
  OriginalNormalMeanState (hh:=hh) (seed:=seed) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    jt base metric xy chart law support r a centers start small stage state x hx y

/-- On the actual mixed site of the given transfer state, the populated label
has an interior source buffer, and its normalized stress room produces the
whole physical material table. The phase and wavelength are those supplied
to that same mixed site. -/
theorem OriginalNormalMeanState.original_prepared_spatial_tables
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.PreparedSpatialTables (site:=site) (i:=i) := by
  intro i site forcing
  obtain ⟨N,mat,hy,stress,met,_,_,_,hits,pay⟩ := reached
  have old := original_normal_mean_core_member (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
    (fields:=fields) (spray:=spray) jt base metric xy chart law support preferred r i x hx N y hy hits
  have useSite : y∈CenteredGaussianMenu.sourceInterior site i :=
    source_interior_of_interior_window site i y (N.inside hy) (mat.symm ▸ buys i old)
  have coord : centers i+(terminalWidth:ℝ) • y=extChartAt IM (chart i) x :=
    atPoint.trans (congrArg (fun p : PartialEquiv M Model => p x) (preferred i))
  obtain ⟨P,atRadius,same,sign⟩ := FullNormalMeanLocalPayment.material_haar_room_at_radius (names:=names)
    (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) jt base metric xy chart i N law support
    gpos stress (haar i) (compact i) (mass i) r y (fun t => centers i+(terminalWidth:ℝ) • t)
    forcing x hx coord pay
  refine ⟨N,mat,hy,stress,met,useSite,P,atRadius,same,sign,?_⟩
  exact P.prepare_spatial_tables (site:=site) (i:=i) sign useSite

theorem OriginalNormalMeanState.original_spatial_tables_at_radius
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain ⟨N,mat,hy,stress,met,inside,P,radius,same,sign,source⟩ :=
    OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N,mat,hy,stress,met,inside,P,radius,same,sign,?_⟩
  exact P.tables_of_prepared (site:=_) (i:=rooms.chart a) _ _ source


/-- Forget the radius identity while keeping the same chart, menu and source. -/
theorem OriginalNormalMeanState.original_spatial_tables
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain ⟨N,mat,hy,stress,met,inside,P,_,same,sign,source⟩ :=
    OriginalNormalMeanState.original_spatial_tables_at_radius (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N,mat,hy,stress,met,inside,P,same,sign,source⟩

/-- Evaluate the purchased iteration at one of its own states. The chart
slot and reference budget are selected just once. Every material point has
a complete physical source on that same site, with its original angular
sampling radius, before the partition or Taylor order is supplied. -/
theorem OriginalNormalMeanIteration.reached_spatial_program
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v:Sg,v≠0→0<metric v v) (haar : ∀ i w k,(law i w k).IsAddHaarMeasure)
    (compact : ∀ i w k,IsCompact (support i w k)) (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (request : ℕ→ℝ) (room : ℝ) (posRoom : 0<room) (starts : «ι»→Model→Local) (L₀ α₀ : ℝ)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (iteration : OriginalNormalMeanIteration (hh:=hh) (seed:=seed) (place:=place) (doors:=doors)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      jt base metric xy chart law support r request room posRoom starts L₀ α₀) :
    ∃ slot : M→M,(∀ x,slot x∈rooms.centers) ∧ ∀ centers : «ι»→Model,
    ∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤request k) ∧ budget 0=request 0 ∧
      installedQuarticAmplitude atlas blocks budget room posRoom =
        installedQuarticAmplitude atlas blocks request room posRoom ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room posRoom ∧
      ∀ stage (state:Stateₙ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request room posRoom →
        state.amplitude≤finiteExitCap atlas blocks budget room posRoom stage →
        ‖state.low atlas centers terminalWidth‖≤room →
        ∀ (fine:ℝ) (hn:0≤fine) (hf:2*fine≤blockExponent stage/4096)
          (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
          smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
        (∀ _ : M,PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state) ∧
        Nonempty (∀ x : M,OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
          jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
  classical
  obtain ⟨slot,retained,each⟩ := iteration
  refine ⟨slot,retained,?_⟩
  intro centers
  obtain ⟨small,budget,positive,zero,amplitude,reference,read⟩ := each centers
  refine ⟨small,budget,positive,zero,amplitude,reference,?_⟩
  intro stage state standard admitted entry low fine hn hf phase wavelength site
  have localRooms (x : M) :
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state ∧
      Nonempty (OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
        jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
    let i := rooms.chart (slot x)
    obtain ⟨y,atPoint,hx,test⟩ := read x
    obtain ⟨analytic,reached⟩ := test stage state standard admitted entry low
    obtain ⟨N,mat,hy,tensor,met,_,P,sample,demand,_,a,ha,sub,signed,source,⟨W⟩⟩ :=
      OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
        (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
        jt base metric xy chart law support preferred geom buys gpos haar compact mass r (slot x)
        centers (starts i (centers i)) small stage state x hx y atPoint smoothF slopePos slopeOne
        fine hn hf phase wavelength reached
    exact ⟨analytic,⟨{center:=y,normal:=N,material:=mat,inside:=hy,tensor_eq:=tensor,metric_eq:=met,
      packet:=P,sample_eq:=sample,forcing:=demand,radius:=a,positive:=ha,subset:=sub,signed:=signed,
      source:=source,haar:=fun j=>haar i (P.sheet j) (P.arity j),
      compact:=fun j=>compact i (P.sheet j) (P.arity j),ground:=W}⟩⟩
  exact ⟨fun x=>(localRooms x).1,⟨fun x=>(localRooms x).2.some⟩⟩

end ActualMixedSource







#print axioms ReachedGaussianPartition.admitsBand_on_feedback_balls
#print axioms exists_reached_gaussian_partition_with_width
#print axioms ReachedGaussianPartition.fixed_source_positive_band_remainder
#print axioms ReachedGaussianPartition.admitsBand_of_fixed_threshold
#print axioms ReachedGaussianPartition.admitted_positive_band_remainder
#print axioms ReachedGaussianTarget.admitted_plan_rows
#print axioms ReachedGaussianTarget.admitted_plan_rows_at_floor
#print axioms ReachedGaussianTarget.coefficient_sheet_damping
#print axioms power_spatial_jet_on_slab_at_floor
#print axioms ReachedGaussianTarget.coefficient_material_slab
#print axioms ReachedGaussianPartition.band_plan_admission
#print axioms ReachedGaussianPartition.band_stage_offset_buffer
#print axioms ReachedGaussianTarget.coefficient_full_width_jet_price
#print axioms ReachedGaussianPartition.positive_band_observation_remainder
#print axioms ReachedGaussianPartition.positiveBandMean_eq
section PurchasedFlightSource
open scoped NNReal
open CriticalEmbedding.NewBatch09 Endpoint GaussianPrimary MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Upgrade
  Convergence Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare Model} {basis₀:Basis (Fin n) ℝ Model} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ Model} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation "preparedᶠ" i y start => alignNativeWindow ({start with t:=τ,eOld:=cap}:Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "fundedᶠ" i y start => workAt i (preparedᶠ i y start) (fun _=>fund) (fun _=>pulseWidth)
local notation "roomBaseᶠ" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "frameᶠ" a i w => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) (w).point
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)
local notation "stampᶠ" c e x => ((extChartAt IM c) x,centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x,
  nominalPulseRepresentative ((pulseWidth:ℝ)⁻¹*innerData.pulsePhase x))
local notation "kernelᶠ" e x => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
  (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,speed x)


/-- The unnormalised Haar mass of one purchased angular anchor. -/
def OriginalTerminalTemplates.Anchors.anchorSheetMass {i:«ι»} (key:anchors.Label i true) : ℝ :=
  let adr:=anchors.frozen key
  let sheet:=adr.haarSheet (registry:=book)
  let arity:=adr.haarArity (registry:=book)
  (laws i sheet arity).real (bodies i sheet arity)

/-- The bound is chosen before the active subset, its observations and all
band widths. It includes the inverse masses used in the unused factors of
the common product law. -/
def OriginalTerminalTemplates.Anchors.productMassBase : ℝ :=
  1+∑i:«ι»,∑l:anchors.Label i true,max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹

def OriginalTerminalTemplates.Anchors.productMassFee : ℝ :=
  anchors.productMassBase^(∑i:«ι»,Fintype.card (anchors.Label i true))

theorem OriginalTerminalTemplates.Anchors.productMassBase_spec :
    1≤anchors.productMassBase ∧ ∀i,∀l:anchors.Label i true,
      anchors.anchorSheetMass l≤anchors.productMassBase ∧ (anchors.anchorSheetMass l)⁻¹≤anchors.productMassBase := by
  classical
  let weight:=fun (i:«ι») (l:anchors.Label i true)=>max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹
  have nn (i:«ι») (l:anchors.Label i true) : 0≤weight i l :=
    (ENNReal.toReal_nonneg : 0≤anchors.anchorSheetMass l).trans (le_max_left _ _)
  have each (i:«ι») : 0≤∑l,weight i l := Finset.sum_nonneg (fun l _=>nn i l)
  have total:0≤∑i:«ι»,∑l,weight i l:=Finset.sum_nonneg (fun i _=>each i)
  have cap:anchors.productMassBase=1+∑i:«ι»,∑l,weight i l:=rfl
  rw [cap]
  refine ⟨by linarith,?_⟩
  intro i l
  have one:=Finset.single_le_sum (f:=weight i) (fun l _=>nn i l) (Finset.mem_univ l)
  have two:=Finset.single_le_sum (f:=fun i=>∑l,weight i l) (fun i _=>each i) (Finset.mem_univ i)
  have bd:weight i l≤1+∑i:«ι»,∑l,weight i l:=by linarith
  exact ⟨(le_max_left _ _).trans bd,(le_max_right _ _).trans bd⟩

theorem OriginalTerminalTemplates.Anchors.productMassFee_one : 1≤anchors.productMassFee :=
  one_le_pow₀ anchors.productMassBase_spec.1

/-- Both the law used by the physical offset integral and the scalar
multiplying the selected intensity are controlled by the same finite book. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source)
    (stamp:HeldChartMark Model (n/20)) (ker:Set (Old x))
    (frame:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
    {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {y:Model}
    {N:NormalMeanChart Vg qFrame F e σ} {packet:MaterialHaarRoom (laws i) (bodies i) N y}
    {angularScale:ℝ} (menu:anchors.HaarMenu hx stamp ker frame packet angularScale)
    (haar:∀j,(laws i (packet.sheet j) (packet.arity j)).IsAddHaarMeasure)
    (compact:∀j,IsCompact (bodies i (packet.sheet j) (packet.arity j))) :
    (compactMaterialHaar packet.commonBody packet.commonHaar).real univ≤anchors.productMassFee ∧
      ∀j,(packet.density j:ℝ)≤anchors.productMassFee := by
  classical
  let mass:=fun j:Fin packet.count=>(laws i (packet.sheet j) (packet.arity j)).real
    (bodies i (packet.sheet j) (packet.arity j))
  have equal (j:Fin packet.count) : mass j=anchors.anchorSheetMass (menu.index j).val:=by
    dsimp only [mass,OriginalTerminalTemplates.Anchors.anchorSheetMass]
    rw [menu.sheet_eq j,menu.arity_eq j]
  let base:=anchors.productMassBase
  have cap:=anchors.productMassBase_spec
  have bf (s:Finset (Fin packet.count)) (f:Fin packet.count→ℝ) (pos:∀j,0≤f j) (bd:∀j,f j≤base) :
      ∏j∈s,f j≤anchors.productMassFee:=by
    calc
      _ ≤ ∏_j∈s,base := Finset.prod_le_prod (fun j _=>pos j) (fun j _=>bd j)
      _ = base^s.card := by simp
      _ ≤ _ := pow_le_pow_right₀ cap.1 ((Finset.card_le_univ s).trans (by
        simpa only [Fintype.card_fin] using menu.count_uniform anchors hx stamp ker frame))
  obtain ⟨whole,scales⟩:=packet.product_masses haar compact
  refine ⟨whole.le.trans (bf Finset.univ mass (fun _=>ENNReal.toReal_nonneg) (fun j=>?_)),?_⟩
  · exact (equal j).le.trans (cap.2 i (menu.index j).val).1
  · intro j
    apply (scales j).le.trans (bf (Finset.univ.erase j) (fun k=>(mass k)⁻¹)
      (fun _=>inv_nonneg.mpr ENNReal.toReal_nonneg) (fun k=>?_))
    rw [equal k]
    exact (cap.2 i (menu.index k).val).2

include hh rawSmooth in
/-- Buy one source program at the coarser flight radius. Its original
chart, full Haar menu, low-order kernel and spatial estimates serve
both physical wavelengths. The amplitude ceiling and the raw jet fee
are fixed before the incoming state or any material label is given. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_flight_program (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (keepFloor:Bool:=false) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:stateᶠ) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m₁ returns) state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := fundedᶠ i (centers i) start
      let V := w₀.point ⁻¹' roomBaseᶠ a
      let w := workingShapeWindow w₀ V V
      let frame := frameᶠ a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ xm:M,∀ hx:xm∈(extChartAt IM (chart i)).source,
      centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target →
      (extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm →
      OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
        (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
        (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) →
      let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ i a (centers i) y
      let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
      _root_.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
      let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (laws i) (bodies i) r xm,
        R.center=y ∧ R.radius=t/4 ∧ R.packet.window=Metric.ball y t ∧
        R.normal.row y=field y ∧ fderiv ℝ R.normal.row y=fderiv ℝ field y ∧
        Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site i ∧
        (∀ (x:ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          8*state.amplitude^(x/2-par.β)≤R.radius) ∧
        ∃ menu:anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
          (kernelᶠ terminalWidth xm : Set (Old xm)) (seeds.basis a) R.packet,
          Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
          ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
            (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
          W.domain=R.packet.window ∧ (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
            WeightedJetBound J bslow Z (R.packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
          R.packet.PolynomialGaussianBounds r rate gaussianValue ∧
          (∀ (bslow:{u:ℝ//0<u}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
            R.packet.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
              (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) ∧
          ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀l,(R.packet.density l:ℝ)≤anchors.productMassFee) ∧
          R.active⊆site.obs i ∧ ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
            R.packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
              ⟨Real.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              scalar (unit:ℝ) (keepFloor:=keepFloor)) ∧ R.ground.cut=physicalGroundCutoff n := by
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,chooseRaw⟩:=anchors.first_gaussian_material_and_coefficient_prices (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,hpJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,use⟩:=
    chooseRaw stage m₁ K δread tol η b hη ηle hb enough hhalf hread bought
  have thresh:=fixedSourceThreshold_spec (by norm_num:0≤(32:ℝ)) par.eta_pos hb
  refine ⟨pJ,hpJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow
  refine ⟨oneSlow,unit,min entry (fixedSourceThreshold 32 par.η b),lt_min he thresh.1,?_⟩
  intro a ha centers start small state low standard highOrder exp paid i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast «near» phase wavelength site t source
  have budget:=le_min_iff.mp paid
  let coarse:=blockExponent stage
  obtain ⟨ht,N,aff,stress,metN,val,der,P,window,original,graph,menu,receipt,W,observed,same,sign,rawJet,damping,joint,pricePlan⟩:=
    use a ha centers start small state low standard highOrder exp budget.1 columns normals y hy
      xm hx atChart atPoint nodes «near» par coarse par.η (Or.inl rfl) par.eta_pos.le (by linarith only [par.eta_pos])
  have size:(1+b)*Real.sqrt (state.amplitude^(coarse-2*par.β-2*par.η))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  rw [size] at ht window observed rawJet joint
  have chartBack:(site.chart i).symm y=xm:=by
    change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y)=xm
    exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y)) (charts i)).trans atPoint
  have sourceBall:Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
    observed_flight_ball_source site chart charts buy i ht observed
  let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
    menu.radius original (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window sourceBall
    (fun z hz=>sign z (by rwa [same]))
  have cash:state.amplitude^par.η*32≤b:=by
    simpa only [one_mul,pow_one] using
      thresh.2.2 state.amplitude 1 state.positive budget.2 one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have prices (x:ℝ) (band:x=coarse ∨ x=coarse+2*par.β):8*state.amplitude^(x/2-par.β)≤t/4:=by
    have cmp:coarse≤x:=by rcases band with h|h <;> rw [h] <;> linarith only [par.beta_pos]
    have smaller:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show coarse/2-par.β≤x/2-par.β by linarith)
    have prod:state.amplitude^(coarse/2-par.β-par.η)*state.amplitude^par.η=state.amplitude^(coarse/2-par.β):=by
      rw [←Real.rpow_add state.positive]
      congr 1
      ring
    have scaled:=mul_le_mul_of_nonneg_left cash
      (Real.rpow_nonneg state.positive.le (coarse/2-par.β-par.η))
    rw [←mul_assoc,prod] at scaled
    change 8*state.amplitude^(x/2-par.β)≤(1+b)*state.amplitude^(coarse/2-par.β-par.η)/4
    nlinarith only [scaled,smaller,Real.rpow_nonneg state.positive.le (coarse/2-par.β-par.η)]
  have collar:Metric.closedBall y (2*(t/4))⊆CenteredGaussianMenu.sourceInterior site i:=by
    rwa [show 2*(t/4)=t/2 by ring]
  have activeObs:room.active⊆site.obs i:=by
    intro z hz
    have inside:z∈Metric.closedBall y (2*t):=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
    exact (observed inside).1
  have earlyAt : P.PolynomialGaussianBounds r rate gaussianValue :=
    (congrArg (fun radius=>P.PolynomialGaussianBounds radius rate gaussianValue) menu.radius).mp damping
  exact ⟨room,rfl,rfl,window,val,der,collar,prices,menu,receipt,W,same,rawJet,earlyAt,joint,
    menu.product_mass_bounds anchors hx _ _ _ room.haar room.compact,activeObs,
    pricePlan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wavelength,rfl⟩

include hh rawSmooth in
/-- On the reached measured run, choose all original rooms once and form
one finite square partition. Every angular label of both frequency bands
uses that partition, and every retained template keeps its spatial fee. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_partition (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (keepFloor:Bool:=false) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
      (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot:M→M,(∀ xm,slot xm∈rooms.centers) ∧ ∀ centers:«ι»→Model,
      ∃ small:(terminalWidth:ℝ)≤1,∃ caps:ℕ→ℝ,
      (∀k,0<caps k ∧ caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state:stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
        ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
        let own:=fun xm:M=>rooms.chart (slot xm)
        ∃ centersOn:M→Model,∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun xm=>(R xm).radius/2) ∧
          E₀.PhysicalBumps R (t/128) ∧
          (∀J₀ o,∃positive:0<t/128,∀i:↥E₀.labels,
            WeightedJetBound J₀ (⟨t/128,positive⟩:{s:ℝ//0<s}) (site.obs o)
              ((E₀.amplitude R i) ∘ ((site.chart o).symm:Model→M))
              (materialNativeAmplitudePrice atlas geometry J₀)) ∧
          (∀ (H₁:ReachedGaussianTarget R E₀) (order k:ℕ) (scalar₀:ℝ) (i:↥E₀.labels)
              (v:{s:ℝ//0<s}),(v:ℝ)≤2*t → ∀Z⊆(E₀.equation R i).domain,∀ targetFee:ℝ,
              WeightedJetBound J v Z (H₁.chartRead i) targetFee → ∀l:Fin (R i.val).packet.count,
              WeightedJetBound J v Z (H₁.densityRead R E₀ order k scalar₀ i l)
                (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ Vg) n
                   (∑j:«ι»,Fintype.card (anchors.Label j true))
                   (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1)
                   (γ/2) (half_pos hγ) J*slow^J)*max ‖if k=0 then scalar₀ else 0‖ targetFee)) ∧
          (∀ xm,(R xm).center=centersOn xm ∧ (R xm).radius=t/4 ∧ (R xm).packet.window=Metric.ball (centersOn xm) t ∧
              (R xm).ground.cut=physicalGroundCutoff n) ∧
          (∀(order:ℕ) (x:ℝ),(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            Real.sqrt (state.amplitude^x)≤1 ∧ ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
          (((blocks.block stage).grade=Checks.outputGrade (blockExponent stage)) →
            ∀ (order:ℕ) (i:↥E₀.labels),let N:=E₀.equation R i;let A:=E₀.cover R i;let G:=E₀.gaussian R order i
              let v:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              ForcingJet J v N.domain (N.domain∩site.obs (own i.val))
                (N.materialMeanDifference A (E₀.table R order i) site.demand scalar 0) (unit:ℝ) ∧
              ∀ (a:Fin (R i.val).packet.count) (z:N.domain),
                0<(E₀.sharedTargets R order scalar 0).intensities R E₀ 0 scalar i z
                  (G.labels z a).1 (G.labels z a).2) ∧
          ∀xm:M,let a:=slot xm;let i:=own xm;let y:=centersOn xm
            let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names)
              (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a (centers i) y
            let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
              (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
            ∃ hx:xm∈(extChartAt IM (chart i)).source,
              ∃ menu:anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
                (kernelᶠ terminalWidth xm:Set (Old xm)) (seeds.basis a) (R xm).packet,
                Nonempty (menu.WindowReceipt anchors hx _ _ _
                  (integerFeedbackStressRead j₀ ∘ chartTensorField (site.chart i) site.demand.val)) ∧
                ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                  (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                W.domain=(R xm).packet.window ∧ (∀ bslow:{u:ℝ//0<u},(bslow:ℝ)≤2*t →
                  ∀ Z⊆W.domain,WeightedJetBound J bslow Z
                    ((R xm).packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                (R xm).packet.PolynomialGaussianBounds r rate gaussianValue ∧
                (∀ (bslow:{u:ℝ//0<u}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  (R xm).packet.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
                    (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) ∧
                ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
                  ∀l,((R xm).packet.density l:ℝ)≤anchors.productMassFee) ∧
                (R xm).active⊆site.obs i ∧ ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
                  (R xm).packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
                    ⟨Real.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                    scalar (unit:ℝ) (keepFloor:=keepFloor)) := by
  classical
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,chooseFirst⟩:=anchors.first_spatial_flight_program (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices geometry buy slopePos slopeOne
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each⟩:=
    chooseFirst stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  refine ⟨pJ,posJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow
  let exponent:=blockExponent stage/2-par.β-par.η
  have exponentPos:0<exponent:=by
    have coarse:=gaussian_flight_exponent par (x:=blockExponent stage) (loss:=par.η) (Or.inl rfl)
      (by linarith only [par.eta_pos] : par.η≤2*par.η)
    dsimp [exponent]
    linarith only [coarse,blockExponent_pos stage]
  have guardFee:=fixedSourceThreshold_spec (by positivity : 0≤1+b) exponentPos (by norm_num:0<(128:ℝ))
  refine ⟨oneSlow,unit,min entry (fixedSourceThreshold (1+b) exponent 128),lt_min he guardFee.1,?_⟩
  intro starts request guard hg initials signed
  obtain ⟨slot,hslot,states⟩:=signed
  refine ⟨slot,fun xm=>(hslot xm).1,?_⟩
  intro centers
  obtain ⟨small,caps,capsPos,capsZero,firstBudget,reference,points⟩:=states centers
  refine ⟨small,caps,capsPos,capsZero,firstBudget,reference,?_⟩
  intro state standard amplitude withinBudget low highOrder exp paid phase wavelength site t own
  have under:state.amplitude≤entry:=paid.trans (min_le_left _ _)
  have tpos:0<t:=mul_pos (by positivity) (Real.rpow_pos_of_pos state.positive _)
  have t_le:t≤128:=by
    have limit:=guardFee.2.2 state.amplitude 1 state.positive (paid.trans (min_le_right _ _))
      one_pos le_rfl 1 le_rfl (1+b) (by positivity) le_rfl
    change (1+b)*state.amplitude^exponent≤128
    simpa only [pow_one,one_mul,mul_one,mul_comm] using limit
  choose y coord hx reached using points
  let get (xm:M) :=
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(hslot xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner:centers i+(terminalWidth:ℝ) • y xm∈roomBaseᶠ a:=by
      rw [coord xm]
      exact (hslot xm).2
    have info:=reached xm stage state standard amplitude withinBudget low
    have cols:=initials a member (centers i)
    each a member centers (starts i (centers i)) small state guard standard highOrder exp under
      cols.2 cols.1 (y xm) inner xm (hx xm) target back info.2.1.2 info.2.2 phase wavelength
  let R:=fun xm:M=>(get xm).choose
  have report (xm:M):=(get xm).choose_spec
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R (t/128)
    (by positivity) (by linarith only [t_le]) (fun x=>by rw [(report x).2.1]; ring)
  refine ⟨y,R,E₀,kept,bumps,?_,?_,?_,?_,?_,?_⟩
  · intro J₀ o
    exact E₀.physical_amplitude_observer R (t/128) bumps small J₀ o (site.obs o)
      (observed_inside_physical_source site chart charts buy o)
  · intro H₁ order k scalar₀ i v fits Z inRoom targetFee target
    obtain ⟨_,_,_,_,_,_,_,menu,_,W,equals,rawPrice,_,_,_,_,_,_⟩:=report i.val
    let slots:=menu.slots anchors (hx i.val) _ _ _
    have legal:(E₀.equation R i).domain⊆W.domain:=by rw [equals]; exact (R i.val).subset
    have count: Fintype.card menu.active≤∑j:«ι»,Fintype.card (anchors.Label j true):=by
      have eqn:Fintype.card (Fin (Fintype.card ↥menu.active))=Fintype.card (Fin (R i.val).packet.count):=
        Fintype.card_congr slots
      simp only [Fintype.card_fin] at eqn
      exact eqn.le.trans (menu.count_uniform anchors (hx i.val) _ _ _)
    exact H₁.densityRead_paid R E₀ order k scalar₀ i slots _ count _ (γ/2) (half_pos hγ) J v Z
      inRoom slow targetFee oneSlow (fun z hz=>W.cost z (legal hz))
      (fun z hz a u hu=>W.margin z (legal hz) a u hu) (rawPrice v fits Z (inRoom.trans legal)) target
  · intro xm
    obtain ⟨center,rad,win,_,_,_,_,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report xm
    exact ⟨center,rad,win,cut⟩
  · intro order x band
    have lower:0<x:=by rcases band with h|h <;> rw [h] <;> linarith only [blockExponent_pos stage,par.beta_pos]
    have done:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    refine ⟨done,?_⟩
    intro i a
    have full:∀j:↥E₀.labels,Metric.closedBall (R j.val).center (2*(R j.val).radius)⊆
        CenteredGaussianMenu.sourceInterior site (own j.val):=fun j=>(report j.val).2.2.2.2.2.1
    obtain ⟨capEq,cut,_⟩:=E₀.band_geometry_on_original_balls R order kept full i a
    have price:=((report i.val).2.2.2.2.2.2.1) x band
    have dLe:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      apply Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      linarith only [par.beta_pos]
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨done,dLe.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro grade order i N A G v
    obtain ⟨center,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report i.val
    let part:=materialChartPart (site.chart (own i.val)) (E₀.part i)
    have strictPrice:(R i.val).packet.PhysicalMeanPrice (menu.slots anchors (hx i.val) _ _ _) site (own i.val) J v scalar (unit:ℝ):=by
      have bought:=pricePlan grade
      cases keepFloor with
      | false => exact bought
      | true =>
        intro h N' eqN subset labels _ _ _ _ _ obs A' G' pol' matched
        obtain ⟨f,c,fee'⟩:=bought h N' eqN subset labels obs A' G' pol' matched
        exact ⟨f,fun z hz a hs=>zero_lt_one.trans_le (c z hz a hs),fee'⟩
    have actual:=(R i.val).divided_material_price part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (menu.slots anchors (hx i.val) _ _ _) order J v scalar (unit:ℝ) strictPrice
    refine ⟨actual.1,?_⟩
    intro a z
    change 0<(A z).selected 0 scalar (N.readGlobalMeanTensor (E₀.sharedTargets R order scalar 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact actual.2.1 z (obs z.property) a rfl
  · intro xm a i yy old fast
    obtain ⟨center,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report xm
    exact ⟨hx xm,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan⟩

include hh rawSmooth in
/-- Buy one stage price and a positive entry amplitude before any
realized state. The resulting atlas, physical tensor targets, and
positive intensity polynomials use the same Haar menus for both bands. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_positive_stages (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (ratePos:0<rate) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      let count:=∑j:«ι»,Fintype.card (anchors.Label j true)
      let bound:=max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1
      let joint:=(J.factorial:ℝ)*jointFee*(1+((J:ℝ)+1)*
        max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J
      ∃ tensorPrice≥0,
      let fee:=physicalSolvedSourcePrices atlas geometry j₀ J count
        (‖integerFeedbackStressRead j₀‖*tensorPrice) anchors.productMassFee joint rate gaussianValue
        bound (γ/2) slow scalar ratePos (half_pos hγ)
      ∃ entry>0,∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
      (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot:M→M,(∀ xm,slot xm∈rooms.centers) ∧ ∀ centers:«ι»→Model,
      ∃ small:(terminalWidth:ℝ)≤1,∃ caps:ℕ→ℝ,
      (∀k,0<caps k ∧ caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state:stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
        ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
        let own:=fun xm:M=>rooms.chart (slot xm)
        ∃ centersOn:M→Model,∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met
          (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun xm=>(R xm).radius/2) ∧
          E₀.PhysicalBumps R (t/128) ∧ (∀xm,(R xm).center=centersOn xm ∧ (R xm).radius=t/4) ∧
          (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
          ∃ wpos:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,wpos⟩
          ∀order:ℕ,let targets:=E₀.sharedTargets R order scalar
          let G:=E₀.gaussian R order
          (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
            WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (targets k).chartRead i z) (fee k).1 ∧
            ∀a,WeightedJetBound (J-k) w O
              (fun z=>(w:ℝ)^k • (targets k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
          ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
            ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
            (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(targets k.val).intensities R E₀ k.val scalar i z
              ((G i).labels z a).1 ((G i).labels z a).2) := by
  classical
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,program⟩:=
    anchors.first_spatial_partition (keepFloor:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
      hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
      hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
      geometry buy slopePos slopeOne
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each⟩:=
    program stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  refine ⟨pJ,posJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow count bound joint
  obtain ⟨tensorPrice,tp,tensorLaw⟩:=exists_physicalMixedSite_demand_forcingJet_bound
    (κ:=ℕ⊕ℕ) atlas (blocks.block stage).grade J
  refine ⟨tensorPrice,tp,?_⟩
  intro fee
  have finances:=physicalObserverEntry_spec par b atlas.radius hb.le atlas.radius_pos
  have pde:=physicalSharedDensityEntry_spec par b atlas.radius fee J hb.le atlas.radius_pos
  refine ⟨min entry (physicalSharedDensityEntry par b atlas.radius fee J),
    lt_min he pde.1,?_⟩
  intro starts request guard hg initial run
  obtain ⟨slot,member,centersLaw⟩:=each starts request guard hg initial run
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨small,caps,cp,cz,amount,reference,states⟩:=centersLaw centers
  refine ⟨small,caps,cp,cz,amount,reference,?_⟩
  intro state standard amp exit low high exp inEntry phase wavelength site t own
  have oldEntry:=inEntry.trans (min_le_left _ _)
  have inPDE:state.amplitude≤physicalSharedDensityEntry par b atlas.radius fee J:=inEntry.trans (min_le_right _ _)
  have obsEntry:=(pde.2 _ state.positive inPDE).1
  have tailEntry:=inPDE.trans (min_le_right _ _)
  obtain ⟨y,R,E₀,kept,bumps,amplitude,sheets,geometry₀,bandAdmitted,strict,phys⟩:=
    states state standard amp exit low high exp oldEntry phase wavelength
  refine ⟨y,R,E₀,kept,bumps,fun xm=>⟨(geometry₀ xm).1,(geometry₀ xm).2.1⟩,
    fun order x band=>(bandAdmitted order x band).2,bumps.choose,?_⟩
  intro w order stages G
  let hx:=fun xm:M=>(phys xm).choose
  let menu:=fun xm:M=>(phys xm).choose_spec.choose
  let W:=fun xm:M=>(phys xm).choose_spec.choose_spec.2.choose
  have wr (xm:M):=(phys xm).choose_spec.choose_spec.2.choose_spec
  let slots:=fun i:↥E₀.labels=>(menu i.val).slots anchors (hx i.val) _ _ _
  let mN:=fun i:↥E₀.labels=>Fintype.card ↥((menu i.val).active)
  let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
  have within:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [bumps.choose]
  have wOne:(w:ℝ)≤1:=bumps.choose_spec.1
  have inWindow (i:↥E₀.labels):O i⊆(R i.val).packet.window:=(R i.val).subset
  have legal (i:↥E₀.labels):O i⊆(W i.val).domain:=by rw [(wr i.val).1]; exact inWindow i
  have nBound (i:↥E₀.labels):mN i≤count:=by
    have c:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at c
    exact c.le.trans ((menu i.val).count_uniform anchors (hx i.val) _ _ _)
  have report (i:↥E₀.labels):=(wr i.val).2
  have arms:=finances.2 state.amplitude state.positive state.small.le obsEntry state.incomingExponent
    (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have source:∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice:=
    tensorLaw geometry centers terminalWidth small (blocks.block stage) rfl g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wavelength standard.1 arms.2 w arms.1
  have observed (i:↥E₀.labels):O i⊆site.obs (own i.val):=(report i).2.2.2.2.1
  have leading:=E₀.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have computed:=E₀.paid_shared_source_jets R order J scalar (‖integerFeedbackStressRead j₀‖*tensorPrice)
    w w le_rfl wOne bumps small count rate gaussianValue anchors.productMassFee joint bound (γ/2) slow
    ratePos anchors.productMassFee_one (half_pos hγ) oneSlow mN slots nBound
    (fun i=>(geometry₀ i.val).2.2.2) (fun i=>(report i).2.1)
    (fun i=>(report i).2.2.2.1.1) (fun i=>(report i).2.2.2.1.2)
    (fun i z hz=>(W i.val).cost z (legal i hz))
    (fun i z hz a u hu=>(W i.val).margin z (legal i hz) a u hu)
    (fun i=>(report i).1 w within (O i) (legal i))
    (fun i Z subset=>(report i).2.2.1 w within wOne Z (by rw [(wr i.val).1]; exact subset)) leading
  have paid:∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (stages k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i) (fun z=>(w:ℝ)^k •
        (stages k).densityRead R E₀ order k scalar i a z) (fee k).2:=computed
  refine ⟨paid,?_⟩
  intro grade p plen
  have floorOne (i:↥E₀.labels) a (z:(E₀.equation R i).domain):
      1≤(stages 0).intensities R E₀ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2:=by
    let part:=materialChartPart (site.chart (own i.val)) (E₀.part i)
    have primitive:=(R i.val).divided_material_price_with_floor part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (slots i) order J _ scalar (unit:ℝ) ((report i).2.2.2.2.2 grade)
    let N:=E₀.equation R i
    let A:=E₀.cover R i
    change 1≤(A z).selected 0 scalar (N.readGlobalMeanTensor (stages 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E₀.fixed_positive_density_from_paid_jets R order p stage scalar 1 one_pos par b hb.le w
    state.amplitude state.positive rfl (fun s=>J-(s.val+1)) (fun s=>(fee (s.val+1)).2)
    (physicalSharedTailPrice J fee) (physicalSharedTailPrice_prefix J fee plen)
    floorOne (fun s i a=>(paid _ ((Nat.succ_le_of_lt s.isLt).trans plen) i).2 a) tailEntry

end PurchasedFlightSource

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
#print axioms ReachedGaussianPartition.physical_amplitude_observer
#print axioms exists_reached_gaussian_partition_on_flight
#print axioms ReachedGaussianTarget.densityRead_in_moving_coordinates
#print axioms ReachedGaussianTarget.densityRead_paid_in_moving_coordinates
#print axioms ReachedGaussianTarget.densityRead_paid
#print axioms fixed_width_masked_slot_price
#print axioms ReachedGaussianPartition.selected_mask_prices
#print axioms physicalDemandJetFee_at_entry
#print axioms ReachedGaussianPartition.shared_density_at_prepaid_entry
#print axioms physicalSharedDensityEntry_spec
#print axioms ReachedGaussianPartition.paid_shared_source_jets
#print axioms ReachedGaussianTarget.normalized_sheet_price
#print axioms ReachedGaussianPartition.feedback_from_native_densities
#print axioms ReachedGaussianPartition.feedback_from_observed_rows
#print axioms ReachedGaussianTarget.paid_native_tensor
#print axioms ReachedGaussianTarget.paid_physical_position
#print axioms ReachedGaussianTarget.paid_contribution_slot
#print axioms ReachedGaussianTarget.paid_taylor_row
#print axioms ReachedGaussianTarget.paid_masked_position
#print axioms ReachedGaussianTarget.paid_integrated_source_from_center
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_positive_stages
#print axioms ReachedGaussianPartition.fixed_positive_density_from_paid_jets
#print axioms ReachedGaussianPartition.initial_from_physical_demand
#print axioms physicalObserverEntry_spec
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_partition
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_flight_program

#print axioms ReachedGaussianPartition.attained_fixed_density_threshold
#print axioms ReachedGaussianPartition.positive_at_fixed_source_threshold
#print axioms ReachedGaussianPartition.attained_previous_prices
#print axioms ReachedGaussianPartition.intensity_polynomial_response
#print axioms ReachedGaussianPartition.sharedTargets_plan_remainder
#print axioms physical_band_room_hermitian_regular
#print axioms ReachedGaussianTarget.truncated_contribution
#print axioms material_table_masked_coefficient
#print axioms material_table_gram_coefficient
#print axioms materialPlanHermitianRead_slots
#print axioms physical_band_plan_hermitian_remainder
#print axioms power_masked_hermitian_remainder
#print axioms power_integrated_observation_remainder
#print axioms physical_band_observation_remainder
#print axioms power_spatial_jet_full_remainder
#print axioms power_cut_packet_mixed
#print axioms cutTranslatedPacketSlot_masked
#print axioms power_integrated_spatial_remainder
#print axioms physical_band_integrated_remainder
#print axioms powerGaussian_table_operator
#print axioms physical_band_cutoff_fits
#print axioms ReachedGaussianPartition.physical_diagonal_placement
#print axioms ReachedGaussianPartition.triangular_physical_leading
#print axioms ReachedGaussianPartition.triangular_positive_band
#print axioms ReachedGaussianPartition.finite_positive_band_observer_price
#print axioms ReachedGaussianPartition.powered_center_off
#print axioms ReachedGaussianPartition.powered_lattice_primary_atoms
#print axioms originalLatticeWeight_hermitian
#print axioms originalLatticeWeight_registered_zero
#print axioms originalLatticeWeight_mixed_formalMean
#print axioms originalLatticeWeight_grid_mean
#print axioms ReachedGaussianPartition.powered_lattice_weight
#print axioms ReachedGaussianPartition.powered_lattice_observer_read
#print axioms physical_band_growing_material
#print axioms ReachedGaussianPartition.sharedTargets_positive_of_initial
#print axioms ReachedGaussianPartition.sharedTargets_band_positions
#print axioms cutTranslatedPacketSlot_tail
#print axioms original_spatial_full_offset_remainder
#print axioms original_integrated_spatial_remainder
#print axioms positive_original_material_tube
#print axioms positive_original_slot_price
#print axioms original_spatial_taylor_on_cutoff
#print axioms gaussian_amplitude_observer_jets
#print axioms ReachedGaussianPartition.sharedTargets_observations

#print axioms nativePositionCoefficient_moving_read

#print axioms positionMassRead_moving_coefficient
#print axioms moving_native_coefficient
#print axioms ReachedGaussianPartition.place_common_tensor
#print axioms ReachedGaussianPartition.sharedTargets_positive
#print axioms ReachedGaussianPartition.sharedTargets_primaries
#print axioms ReachedGaussianPartition.sharedTargets_zero
#print axioms ReachedGaussianPartition.sharedTargets_succ
#print axioms ReachedGaussianTarget.paid_ground_slot
#print axioms ground_parameter_slot_prices
#print axioms OriginalSpatialSiteRoom.gaussian_unit_with_prices
#print axioms ReachedGaussianTarget.coefficient_original_parameters
#print axioms ReachedGaussianTarget.paid_integrated_source
#print axioms ReachedGaussianTarget.admitted_source_envelope
#print axioms ReachedGaussianPartition.sharedTargets_placed
#print axioms ReachedGaussianTarget.contribution_slot
#print axioms materialPatchTensor_regular
#print axioms materialAmplitudeCorrection_regular
#print axioms mixed_divided_strain_observer
#print axioms OriginalSpatialSiteRoom.divided_template_readings
#print axioms OriginalSpatialSiteRoom.divided_table_reads
#print axioms OriginalSpatialSiteRoom.divided_stage_coefficients
#print axioms OriginalSpatialSiteRoom.recursive_intensities
#print axioms OriginalSpatialSiteRoom.positive_grade_price
#print axioms OriginalSpatialSiteRoom.initialCoefficient
#print axioms OriginalSpatialSiteRoom.geometry_prices
#print axioms OriginalSpatialSiteRoom.positive_intensity
#print axioms OriginalSpatialSiteRoom.gaussian_unit
#print axioms exists_reached_gaussian_partition
#print axioms ReachedGaussianPartition.amplitude_data
#print axioms ReachedGaussianPartition.place_tables
#print axioms ReachedGaussianPartition.place_positive_tables
#print axioms ReachedGaussianPartition.charged_site_fixed_moment_error
#print axioms groundFixedWidthSlot_prices
#print axioms ReachedGaussianPartition.unit_fixed_moment_slot
#print axioms ReachedGaussianPartition.occupied_material_cells
#print axioms OriginalNormalMeanIteration.reached_spatial_program
#print axioms exists_original_mixed_price_geometry
#print axioms OriginalNormalMeanState.original_spatial_tables
#print axioms MaterialHaarRoom.elected_spatial_tables
#print axioms MaterialHaarRoom.spatial_table_selected_field
#print axioms MaterialHaarRoom.spatial_table_placed
#print axioms MaterialHaarRoom.spatialEnergy

#print axioms materialProductLaw_project
#print axioms MaterialHaarRoom.common_column

section FirstPhysicalPurchases

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary

/-- Only the positive-order density entries through the paid order occur in
the physical tail. Bounds on other entries of either table are unnecessary. -/
theorem physicalSharedTailPrice_of_majorant (J:ℕ) (late early:ℕ→ℝ×ℝ)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|) :
    physicalSharedTailPrice J late≤physicalSharedTailPrice J early := by
  unfold physicalSharedTailPrice
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro s _
  exact majorant (s.val+1) (Nat.succ_pos _) ((Nat.succ_le_of_lt s.isLt).trans (Nat.le_of_lt_succ p.isLt))

/-- For the actual formula used in the two physical bands, a larger positive
tail costs a smaller first amplitude. This compares the explicit thresholds
themselves, so the earlier purchase can be passed unchanged to the later
positive-stage return. -/
theorem physicalSharedDensityEntry_of_majorant {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (late early:ℕ→ℝ×ℝ) (J:ℕ)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|) :
    physicalSharedDensityEntry P flight radius early J≤physicalSharedDensityEntry P flight radius late J := by
  have base:1≤physicalSharedTailPrice J late:=by
    simpa using physicalSharedTailPrice_prefix J late (p:=0) (Nat.zero_le _)
  have cost:128*physicalSharedTailPrice J late ≤ 128*physicalSharedTailPrice J early :=
    mul_le_mul_of_nonneg_left (physicalSharedTailPrice_of_majorant J late early majorant) (by norm_num)
  let target:ℝ:=min 1 ((1:ℝ)/2)
  have targetNN:0≤target:=by norm_num [target]
  have low:0<128*physicalSharedTailPrice J late+1:=by linarith only [base]
  have high:0<128*physicalSharedTailPrice J early+1:=low.trans_le (add_le_add_right cost _)
  have ratio:target/(128*physicalSharedTailPrice J early+1)≤target/(128*physicalSharedTailPrice J late+1):=
    div_le_div_of_nonneg_left targetNN low (add_le_add_right cost _)
  unfold physicalSharedDensityEntry fixedSourceThreshold
  apply min_le_min le_rfl
  apply min_le_min le_rfl
  exact Real.rpow_le_rpow (div_nonneg targetNN high.le) ratio
    (inv_nonneg.mpr (add_pos P.beta_pos P.eta_pos).le)

/-- Spend the same first amplitude on the actual attained table and every
finite density polynomial, even when a later choice of estimates changes the
positive-order fee within the early majorant. -/
theorem physicalSharedDensityEntry_prefix_of_majorant {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (late early:ℕ→ℝ×ℝ) (J:ℕ) (hf:0≤flight) (hr:0<radius)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|)
    (h:ℝ) (pos:0<h) (small:h≤physicalSharedDensityEntry P flight radius early J) :
    h≤physicalSharedDensityEntry P flight radius late J ∧ h≤physicalObserverEntry stage flight radius ∧
      ∀ p≤J,128*(1+∑s:Fin p,|(late (s.val+1)).2|)*h^(P.β+P.η)≤1/2 := by
  have entry:=small.trans (physicalSharedDensityEntry_of_majorant P flight radius late early J majorant)
  obtain ⟨observer,full⟩:=(physicalSharedDensityEntry_spec P flight radius late J hf hr).2 h pos entry
  refine ⟨entry,observer,?_⟩
  intro p degree
  have bounded:=mul_le_mul_of_nonneg_left (physicalSharedTailPrice_prefix J late degree) (by norm_num:0≤(128:ℝ))
  exact (mul_le_mul_of_nonneg_right bounded (Real.rpow_nonneg pos.le _)).trans full

/-- Buy the affine flight and the physical two-band density cap on the original
atlas before the metric tolerance, the requested entries and the held strength.
The positive-order fee here is the one built from the common solved source
and sheet prices. The reference and its whole quartic run are those returned
by the same purchase. -/
theorem elect_first_quartic_flight_and_density
    {V₀:Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (tensor₀:V₀≃ₗ[ℝ] SymmetricSquare Model) (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      ∀ bill valueCost firstCost K limit motion flight:ℝ,0≤bill → 0≤valueCost → 0≤firstCost → 0≤K →
      0<limit → 0<motion → 0<flight →
      ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,∃ geometricEntry>0,
      geometricEntry≤1 ∧ (∀ aPos:0<α,∀ fPos:0<1+flight,
        geometricEntry≤firstRelativeFrameEntry n (criticalDim n) L α Λ (1+flight) aPos fPos) ∧
      rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit
        motion (1+flight) geometricEntry ∧
      InitialAffineFlightPrices (atlas:=atlas) (tensor:=tensor₀) (qFrame:=qFrame)
        (chosen.block 0).grade (J+513) L α bill room 1 valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ ∧
      ∀ (par:PhysicalFeedbackParameters n 0) (geometry:MixedPriceGeometry atlas) (count:ℕ),
      ∀ tensorPrice mass joint rate value bound γ slow scalar:ℝ,∀ ratePos:0<rate,∀ marginPos:0<γ,
      let sheetFees:=physicalSolvedSourcePrices atlas geometry tensor₀ J count
        (‖integerFeedbackStressRead tensor₀‖*tensorPrice) mass joint rate value bound (γ/2) slow scalar ratePos (half_pos marginPos)
      let pdeEntry:=physicalSharedDensityEntry par flight atlas.radius sheetFees J
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude → amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧ amplitude≤physicalObserverEntry 0 flight atlas.radius ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2 ∧
              (31≤flight → ∀ x:ℝ, x=blockExponent 0 ∨ x=blockExponent 0+2*par.β →
                8*amplitude^(x/2-par.β)≤(1+flight)*amplitude^(blockExponent 0/2-par.β-par.η)/4)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    buy room positive within comparison velocity
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro J bill valueCost firstCost K limit motion flight billNN valueNN firstNN KNN limitPos motionPos flightPos
  obtain ⟨r₁,hr₁,r₂,hr₂,f₁,hf₁,f₂,hf₂,Λ,hΛ,geometricEntry,hgeo,geoOne,relative,geometryPaid,fieldsPaid⟩:=
    rooms.initial_affine_flight_purchase (g:=g) (j₀:=tensor₀) (qFrame:=qFrame)
      (chosen.block 0).grade J L α bill room 1 valueCost firstCost K limit motion (1+flight)
      hα billNN positive.le zero_le_one valueNN firstNN KNN limitPos motionPos (by linarith only [flightPos])
  refine ⟨r₁,hr₁,r₂,hr₂,f₁,hf₁,f₂,hf₂,Λ,hΛ,geometricEntry,hgeo,geoOne,(fun _ _=>relative),geometryPaid,fieldsPaid,?_⟩
  intro par geometry count tensorPrice mass joint rate value bound γ slow scalar ratePos marginPos sheetFees pdeEntry
  have band:=physicalSharedDensityEntry_spec par flight atlas.radius sheetFees J flightPos.le atlas.radius_pos
  obtain ⟨mc,mcPos,mcGeo,mcBand,metric,respond⟩:=purchase geometricEntry pdeEntry hgeo band.1
  refine ⟨mc,mcPos,mcGeo,mcBand,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨⟨hpos,requested,geometric,density,forBudget⟩,history⟩:=respond request req
  refine ⟨⟨hpos,requested,geometric,density,?_⟩,history⟩
  intro budget sameZero
  obtain ⟨fixed,atState⟩:=forBudget budget sameZero
  refine ⟨fixed,?_⟩
  intro amplitude pos small
  have used:=atState amplitude small
  have charged:=band.2 amplitude pos used.2
  refine ⟨used.1,used.2,charged.1,charged.2,?_⟩
  intro wide x which
  have oneAmp:amplitude≤1:=used.1.trans geoOne
  have coarse:blockExponent 0≤x:=by
    rcases which with hx|hx
    · exact hx.ge
    · rw [hx]
      linarith only [par.beta_pos]
  have power:=Real.rpow_le_rpow_of_exponent_ge pos oneAmp
    (show blockExponent 0/2-par.β-par.η≤x/2-par.β by linarith only [coarse,par.eta_pos])
  calc
    8*amplitude^(x/2-par.β) ≤ 8*amplitude^(blockExponent 0/2-par.β-par.η) :=
      mul_le_mul_of_nonneg_left power (by norm_num)
    _ ≤ _ := by
      apply (le_div_iff₀ (by norm_num:0<(4:ℝ))).mpr
      calc
        8*amplitude^(blockExponent 0/2-par.β-par.η)*4 =
            32*amplitude^(blockExponent 0/2-par.β-par.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [wide] : (32:ℝ)≤1+flight)
          (Real.rpow_nonneg pos.le _)


end FirstPhysicalPurchases

#print axioms elect_first_quartic_flight_and_density

section InitialDensityPurchase

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare Model} {basis₀:Basis (Fin n) ℝ Model} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ Model} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  {A₀:book.Anchors δ₁ δpos δsmall}

/-- The slow material price paid at stage zero by the initial quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialSlowFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max A₀.stemBudget (max H H)) 2
  max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*H)^J)) 1)

/-- The stage-zero joint coefficient price is selected by the initial material quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialJointFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  (J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2))^J

/-- The density fees of the selected weak sampling template. The first tensor
uses the fixed kernel grade at stage zero and the stored scalar is used at
every degree of the shared recursion. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.solvedSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) : ℕ→ℝ×ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max A₀.stemBudget (max H H)) 2
  let count:=∑j:«ι»,Fintype.card (A₀.Label j true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*H)^J)) 1)
  let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2))^J
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas 0 J) A₀.productMassFee joint
    quote.λ quote.gaussianValue bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

/-- The two prices of the actual radial Gaussian parameters. The parameter
derivatives are taken on the original compact tuple domain before any room is selected. -/
def radialMaterialValueFee (n:ℕ) (r value:ℝ) : ℝ :=
  ((1+r)+(1+r)^n)*value

def radialMaterialJointFee (n J:ℕ) (r value joint:ℝ) : ℝ :=
  (J.factorial:ℝ)*(radial_gaussian_joint_price_before_rooms n J r value).choose*
    (1+((J:ℝ)+1)*max (1+r) joint)^J

/-- The density recursion on the first elected radial room. The positive
damping, sheet masses, linear template, convex margin and selected scalar
come from the same quote as the angular source. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (stage J:ℕ) (slow joint:ℝ) : ℕ→ℝ×ℝ :=
  let count:=∑i:«ι»,Fintype.card (A₀.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas stage J) A₀.productMassFee
    (radialMaterialJointFee n J r quote.gaussianValue joint) quote.λ
    (radialMaterialValueFee n r quote.gaussianValue) bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  physicalSharedDensityEntry par 32 atlas.radius
    (quote.radialStageSourceFees geometry 0 J quote.initialSlowFee quote.initialJointFee) J

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry_pos
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) :
    0<quote.initialRadialDensityEntry geometry par :=
  (physicalSharedDensityEntry_spec par 32 atlas.radius _ _ (by norm_num) atlas.radius_pos).1

/-- Stage-zero continuum Taylor fee from the very same selected scalar
and Gaussian quote. All inputs precede the analytic request. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialPositivePrimaryFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) (p N:ℕ) : ℝ :=
  physicalPositivePrimaryPairFee atlas geometry p N (∑i:«ι»,Fintype.card (A₀.Label i true)) par
    A₀.productMassFee quote.initialJointFee quote.λ quote.gaussianValue
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ)
    (fun j=>(quote.solvedSourceFees geometry j).2)

/-- Keep the Hessian witnesses of the same finite book through the first
choice of correction prices and through the terminal window purchase. -/
def OriginalTerminalTemplates.Anchors.sampledBookPrices
    (A:book.Anchors δ₁ δpos δsmall) (quadratic:Bool) : Prop :=
  match quadratic with
  | false => A.PrepaidGaussianBounds 3
  | true => A.PrepaidGaussianBounds 3 ∧ ∀i side room,(book.template i side room).QuadraticWindows

theorem OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian {quadratic:Bool}
    (paid:A₀.sampledBookPrices quadratic) : A₀.PrepaidGaussianBounds 3 := by
  cases quadratic with
  | false => exact paid
  | true => exact paid.1

def OriginalMaterialQuoteSamplingAt (sampleAll:Bool) (radius tolerance:ℝ) (quadratic:Bool:=false) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.sampledBookPrices quadratic ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,∀ m₁:ℕ,
        ∃ quote:A.WeakMaterialQuote tolerance physical γ scalar m₁,quote.AngularStageLaw (anchors:=A) sampleAll

theorem OriginalAllStageQuotedGaussianSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) false r tol := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,M,hM,law,buy⟩:=sample
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same⟩:=buy m₁
  refine ⟨quote,?_⟩
  change A.AllStageMaterialLaw _ (γ/2) scalar
  rw [same]
  exact law

theorem OriginalFixedMomentSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) true r tol := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,jets,physical,hp,γ,hγ,scalar,hs,M,hM,law,buy⟩:=sample
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same,uniform⟩:=buy m₁
  refine ⟨quote,?_,uniform,jets⟩
  rw [same]
  exact law

/-- The scalar and every angular quote belong to the same book that paid
the quadratic sublevel estimates, before any installed amplitude is requested. -/
theorem OriginalQuadraticFixedMomentSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) true r tol true := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,jets,physical,hp,γ,hγ,scalar,hs,
    quotes,quadratics⟩:=sample
  obtain ⟨M,hM,law,buy⟩:=quotes
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,⟨cash,quadratics⟩,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same,uniform⟩:=buy m₁
  refine ⟨quote,?_,uniform,jets⟩
  rw [same]
  exact law

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order
    {sampleAll quadratic:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.sampledBookPrices quadratic ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ extra : ℕ, ∃ quote:A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade+extra),
      quote.AngularStageLaw (anchors:=A) sampleAll ∧
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      ∀ ceiling : ℝ,0<ceiling →
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨_,_,_,book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,quotes⟩:=sample
  obtain ⟨geometry,cover⟩:=exists_original_mixed_price_geometry (atlas:=atlas) chart charts
  obtain ⟨cap₂,capPos,capOne,smoothing⟩:=exists_original_two_column_smoothing (q:=qFrame) g atlas j₀ tol tolPos
  refine ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,cap₂,capPos,capOne,smoothing,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,Lpos,αpos,rpos,rle,install⟩:=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L,α,min radius cap₂,Lpos,αpos,lt_min rpos capPos,(min_le_left _ _).trans rle,min_le_right _ _,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,observed,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    install room positive (within.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,observed,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro extra
  obtain ⟨quote,same⟩:=quotes ((chosen.block 1).grade+extra)
  refine ⟨quote,same,?_⟩
  intro J sheetFees par bill billNN ceiling ceilingPos pdeEntry
  obtain ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt⟩:=quote.initial_entries (rooms:=rooms)
    (chosen.block 0).grade L α bill room 32 αpos billNN positive.le tolPos (by norm_num)
  have density:=physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J (by norm_num) atlas.radius_pos
  obtain ⟨mc,mcPos,mcRoom,mcDensity,metric,respond⟩:=purchase entry pdeEntry entryPos (lt_min density.1 ceilingPos)
  refine ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt,mc,mcPos,mcRoom,mcDensity,metric,?_⟩
  intro request req initial hp₀ G h₀
  obtain ⟨⟨firstPos,requested,geometryPaid,sourcePaid,budgets⟩,history⟩:=respond request req
  refine ⟨⟨firstPos,requested,geometryPaid,sourcePaid,?_⟩,history⟩
  intro budget sameZero
  obtain ⟨fixed,state⟩:=budgets budget sameZero
  refine ⟨fixed,?_⟩
  intro amplitude ampPos reached
  have paid:=state amplitude reached
  exact ⟨paid.1,paid.2,(density.2 amplitude ampPos (paid.2.trans (min_le_left _ _))).2⟩

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ extra : ℕ, ∃ quote:A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade+extra),
      A.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      ∀ ceiling : ℝ,0<ceiling →
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  exact OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact unitCutoff
    refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices

include hh rawSmooth in
/-- Apply the scalar law of the marked source to the chosen first quote and every subsequent correction block. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:A.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      A.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,
    cap₂,capPos,capOne,smoothing,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
      (hh:=hh) (rawSmooth:=rawSmooth) (seed:=seed) (core:=core) (copies:=copies)
      sample tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer
      firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,
    cap₂,capPos,capOne,smoothing,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,hrOne,hrSmooth,install⟩:=program shapeOrder
  refine ⟨L,α,radius,hL,hα,hr,hrOne,hrSmooth,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,pick⟩:=
    install room positive within comparison velocity
  obtain ⟨quote,allStages,enter⟩:=pick 0
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro J sheetFees par bill billNN pdeEntry
  have pos:0<pdeEntry:=(physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J
    (by norm_num) atlas.radius_pos).1
  have hmin : min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) pdeEntry=pdeEntry :=
    min_self pdeEntry
  simpa only [hmin] using enter par bill billNN pdeEntry pos

include hh rawSmooth in
/-- Purchase a quartic history from the original weak sampling book.
The scalar and physical coordinate margin precede every held strength.
The selected block of index one specifies the return order, and the
installed block of index zero specifies the actual smoothing kernel. -/
theorem OriginalWeakGaussianSamplingAt.initial_quartic_history
    {tol:ℝ} (sample:OriginalWeakGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:A.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  have ready:=OriginalWeakGaussianSamplingAt.with_all_stage_material_quotes
    (rawSmooth:=rawSmooth) tolPos charts fields.1 hd hsf hds solved.2.1 compact sample
  obtain ⟨book,δ₁,hδ,small,A,_,_,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,_,_,_,_,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) ready tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,A,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,smallR,_,respond⟩:=program shapeOrder
  refine ⟨L,α,radius,hL,hα,hr,smallR,?_⟩
  intro room positive fits comparison velocity
  obtain ⟨chosen,observed,source,grade,collar,rooms,charge,pos,quote,_,history⟩:=
    respond room positive fits comparison velocity
  exact ⟨chosen,observed,source,grade,collar,rooms,charge,pos,quote,history⟩

include hh rawSmooth in
/-- Use the pre-request curvature price on the already selected collar to
install a quartic trajectory with both first-stage caps and the original
Gaussian source at every later stage. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∃ early>0,∀ par:PhysicalFeedbackParameters n 0,
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
            quote.QuarticWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
      regular ranged hsf hds hd outer layer firsts hn hz solved prices
  have sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    ⟨sample.1,sample.2.1,sample.2.2.1,book,δ₁,hδ,small,bank,fit,cash⟩
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,install⟩:=program shapeOrder
  refine ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,?_⟩
  intro guard hg fits comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,enter⟩:=
    install guard hg fits comparison velocity
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro J sheetFees
  have fullPositive:1≤fullOrder:=by
    exact (show 1≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  obtain ⟨needed,neededOne,early,hEarly,terminal⟩:=
    original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
      j₀ basis₀ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
      fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  refine ⟨early,hEarly,?_⟩
  intro par pdeEntry
  obtain ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=enter par early hEarly.le
  refine ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨num,minimum,hmin,historyAt⟩:=respond request req
  refine ⟨num,max minimum needed,hmin.trans (le_max_left _ _),?_⟩
  intro held hheld
  have oldMin:minimum≤held:=(le_max_left _ _).trans hheld
  have newMin:needed≤held:=(le_max_right _ _).trans hheld
  obtain ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hb,buy⟩:=
    historyAt held oldMin
  have gradePaid:max 1 (J+513)+1≤G:=by
    have exactGrade:J+513+1≤G:=physical_first_curvature_grade (blocks:=chosen) ordinary shapeOrder
    omega
  obtain ⟨H,hH,priced⟩:=terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain ⟨maxμ,hμ,firstBand⟩:=fieldAt H hH.le
  refine ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,maxμ,hμ,firstBand,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax,fee,hfee,pick⟩:=
    priced ratioCap hr (min amplitudeCap (min 1 maxμ)) (lt_min ha (lt_min zero_lt_one hμ))
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_⟩
  intro amplitude ha
  obtain ⟨η,hη,u,pl,receipt⟩:=pick amplitude ha
  have ratioPos:0<totalRatio τ t:=mul_pos hτ.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have ampCap:amplitude≤min 1 maxμ:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have μpos:=mul_pos ha.1 ratioPos
  have μle:=mul_le_of_le_one_right ha.1.le ratioOne
  have μone:amplitude*totalRatio τ t≤1:=μle.trans (ampCap.trans (min_le_left _ _))
  have μmax:amplitude*totalRatio τ t≤maxμ:=μle.trans (ampCap.trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.windows_of_priced_history (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L α hα metricPos isHaar compact mass cash tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early Λ entry H maxμ entryOne bufferAt firstBand
    μpos μone μmax num.2.2.1 sampling cap₂ (fits.trans roomSmooth) smoothColumns grade receipt

include hh rawSmooth in
/-- Buy the full spatial observation order, Taylor depth and Gaussian
reader jets on the first quote. The remainder constant and tolerance can
depend on this quote. The fixed Taylor ceiling is spent before choosing the
initial amplitude, terminal history, spatial partition or spatial width. -/
theorem OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows : Bool)
    {sampleAll quadratic:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) (allowCap:Bool:=false) (radialEntry:Bool:=false)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices quadratic ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) sampleAll ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ par:PhysicalFeedbackParameters n 0,∀ K tolerance:ℝ,0≤K→0<tolerance→
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,(if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry)
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
              quote.QuarticWindowsWithRowPrices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      if allowCap then ∀ upperBound>0,accept upperBound else accept 1 := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,program⟩:=
    OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
      regular ranged hsf hds hd outer layer firsts hn hz solved prices
  have sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    ⟨sample.1,sample.2.1,sample.2.2.1,book,δ₁,hδ,small,bank,fit,
      OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian cash⟩
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,install⟩:=program shapeOrder
  refine ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,?_⟩
  intro guard hg fits comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,selectQuote⟩:=
    install guard hg fits comparison velocity
  obtain ⟨quote,allStages,enter⟩:=selectQuote (nativeGridFeedbackDepth n 0-520+3)
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro depth p N J sheetFees
  have orders:=
    (PaidMaterialGrades.fixedFlight n).orders 0 (chosen.block 1).grade
  have firstBound:1≤J:=orders.1
  have rawBound:J+514≤quarticFeedbackOrder (chosen.block 1).grade depth:=orders.2
  have roomBound:max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth:=by omega
  refine ⟨?_,roomBound,?_⟩
  · change (chosen.block 1).grade+2*(depth+1)+p+5≤
      (chosen.block 1).grade+p+3+2*(depth+1)+3
    omega
  have fullPositive:1≤fullOrder:=by
    exact (show 1≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  obtain ⟨needed,neededOne,early,hEarly,terminal⟩:=
    original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
      j₀ basis₀ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
      fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  refine ⟨early,hEarly,?_⟩
  intro par K tolerance cost nonzero accept
  suffices paid:∀ upperBound>0,accept upperBound by
    cases allowCap
    · exact paid 1 zero_lt_one
    · exact paid
  intro upperBound upperPos
  have returns:4<((depth:ℝ)+1)*(32*blockExponent 0/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n 0).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain ⟨rawEntry,rawPos,rawOne,remainder⟩:=
    exists_fixed_flight_taylor_entry (blockExponent_pos 0) ((blockExponent_le 0).trans (by norm_num)) depth returns
      K (128/33) tolerance cost (by norm_num) nonzero
  let taylorEntry:=min rawEntry upperBound
  have taylorPos:0<taylorEntry:=lt_min rawPos upperPos
  have taylorOne:taylorEntry≤1:=(min_le_left _ _).trans rawOne
  have limit:if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1:=by
    cases allowCap
    · exact taylorOne
    · exact le_min taylorOne (min_le_right _ _)
  refine ⟨taylorEntry,taylorPos,limit,?_,?_⟩
  · intro h hh used x band w
    have lower:blockExponent 0≤x:=by
      rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have positiveWidth:0<w:=by dsimp only [w]; positivity
    have hz:Real.sqrt (h^x)=h^(x/2):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (β:=par.β) hh (used.trans taylorOne) lower).1
    rw [show (blockExponent 0-2*(blockExponent 0/640))/2=
      blockExponent 0/2-blockExponent 0/640 by ring] at ratio
    apply remainder h hh (used.trans (min_le_left _ _)) (Real.sqrt (h^x)/w) (div_nonneg (Real.sqrt_nonneg _) positiveWidth.le)
    rw [hz]
    calc
      h^(x/2)/w=(128/33:ℝ)*(h^(x/2)/h^(blockExponent 0/2-blockExponent 0/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent 0/2-blockExponent 0/640)).ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  intro pdeEntry
  let ceiling:=if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry
  have ceilingPos:0<ceiling:=by
    cases radialEntry
    · exact taylorPos
    · exact lt_min taylorPos (quote.initialRadialDensityEntry_pos geometry par)
  obtain ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=
    enter par early hEarly.le ceiling ceilingPos
  refine ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨num,minimum,hmin,historyAt⟩:=respond request req
  refine ⟨num,max minimum needed,hmin.trans (le_max_left _ _),?_⟩
  intro held hheld
  have oldMin:minimum≤held:=(le_max_left _ _).trans hheld
  have newMin:needed≤held:=(le_max_right _ _).trans hheld
  obtain ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hb,buy⟩:=
    historyAt held oldMin
  have gradePaid:max 1 (J+513)+1≤G:=by
    have actual:quarticFeedbackOrder (chosen.block 1).grade depth≤fullOrder:=by
      apply le_trans _ (le_max_right _ _)
      rw [(ordinary.prices 1).1]
      exact Nat.le_succ _
    exact (roomBound.trans actual).trans ((Nat.le_succ _).trans (le_max_left _ _))
  obtain ⟨H,hH,priced⟩:=terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain ⟨maxμ,hμ,firstBand⟩:=fieldAt H hH.le
  refine ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,maxμ,hμ,firstBand,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax,fee,hfee,pick⟩:=
    priced ratioCap hr (min amplitudeCap (min 1 maxμ)) (lt_min ha (lt_min zero_lt_one hμ))
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_⟩
  intro amplitude ha
  obtain ⟨η,hη,u,pl,receipt⟩:=pick amplitude ha
  have ratioPos:0<totalRatio τ t:=mul_pos hτ.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have ampCap:amplitude≤min 1 maxμ:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have μpos:=mul_pos ha.1 ratioPos
  have μle:=mul_le_of_le_one_right ha.1.le ratioOne
  have μone:amplitude*totalRatio τ t≤1:=μle.trans (ampCap.trans (min_le_left _ _))
  have μmax:amplitude*totalRatio τ t≤maxμ:=μle.trans (ampCap.trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.windows_of_priced_history_with_row_prices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L α hα metricPos isHaar compact mass (OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian cash) tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early Λ entry H maxμ entryOne bufferAt firstBand
    μpos μone μmax num.2.2.1 sampling cap₂ (fits.trans roomSmooth) smoothColumns grade receipt

include hh rawSmooth in
theorem OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows
    {sampleAll quadratic:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) (allowCap:Bool:=false) (radialEntry:Bool:=false)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices quadratic ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) sampleAll ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ par:PhysicalFeedbackParameters n 0,∀ K tolerance:ℝ,0≤K→0<tolerance→
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,(if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (if radialEntry then min taylorEntry (quote.initialRadialDensityEntry geometry par) else taylorEntry)
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
              quote.QuarticWindowsWithOrders (sampleAll:=sampleAll) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      if allowCap then ∀ upperBound>0,accept upperBound else accept 1 := by
  exact OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows:=false)
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (sampleAll:=sampleAll) (quadratic:=quadratic) (tol:=tol) (sample:=sample) (tolPos:=tolPos)
    (charts:=charts) (compact:=compact) (metricPos:=metricPos) (isHaar:=isHaar) (mass:=mass)
    (unitCutoff:=unitCutoff) (refSmooth:=refSmooth) (refImm:=refImm) (rad:=rad) (geom:=geom) (rot:=rot)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd) (outer:=outer) (layer:=layer)
    (firsts:=firsts) (hn:=hn) (hz:=hz) (solved:=solved) (prices:=prices) (allowCap:=allowCap)
    (radialEntry:=radialEntry)

include hh rawSmooth in
/-- Buy the full spatial observation order, Taylor depth and Gaussian
reader jets on the first quote. The remainder constant and tolerance can
depend on this quote. The fixed Taylor ceiling is spent before choosing the
initial amplitude, terminal history, spatial partition or spatial width. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_quartic_windows
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ par:PhysicalFeedbackParameters n 0,∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∃ taylorEntry>0,taylorEntry≤1 ∧
        (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
          let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
            quote.QuarticWindowsWithOrders (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  exact OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
    unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices

end InitialDensityPurchase

#print axioms OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows
#print axioms OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history
#print axioms OriginalWeakGaussianSamplingAt.initial_quartic_history

section FirstReachedDensity

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare Model} {basis₀:Basis (Fin n) ℝ Model} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ Model} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation "roomBaseᶠ" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)

include hh rawSmooth in
/-- Use the same early quote on one chosen flight exponent for both physical
bands. The actual correction order is kept independent of the order used to
buy the quote. -/
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_flight (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (par:PhysicalFeedbackParameters n 0) (loss:ℝ) (wide:par.η≤loss)
    (sampled:sampledFeedbackBand true par (blockExponent 0-2*par.β-2*loss))
    (actualOrder:ℕ) (orderPaid:max 1
      (quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3+513)+1≤actualOrder)
    (bill guard Λ entry H maxμ:ℝ) (hg:0<guard)
    (entryOne:entry≤1) (bufferAt:∀a w:ℝ,0<a→a≤entry→0<w→w≤1→
      2*(w*a^(blockExponent 0/2048))≤atlas.radius)
    (slopePos:0<αt) (slopeOne:αt≤1) (slopeBought:αt≤maxμ)
    (grade:(blocks.block 0).grade=Checks.outputGrade (blockExponent 0))
    (exp:(blocks.block 0).ε=blockExponent 0/2048) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fee:=quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      (blocks.block 0).grade J L α₀ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+32) Λ entry H maxμ →
    InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
    ∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ),
    installedQuarticAmplitude atlas blocks request guard hg≤entry →
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry par 32 atlas.radius fee J →
    (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀state:stateᶠ,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) 0 state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg 0 →
      ‖state.low atlas centers terminalWidth‖≤guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
        actualOrder state →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout αt slopePos slopeOne 0 par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
          let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
            max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z joint) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro J fee field regular starts request geoCap sourceCap normals run
  let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max anchors.stemBudget (max hostPrice hostPrice)) 2
  let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*hostPrice)^J)) 1)
  let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  obtain ⟨_,_,_,_,_,_,_,_,ratePos,_⟩:=quote.numbers
  have purchase:=anchors.first_weak_material_at_sampled_exponent
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass quote (blocks.block 0).grade
    32 bill guard Λ entry H maxμ (by norm_num) entryOne bufferAt field regular slopePos slopeBought rfl
  obtain ⟨slot,slots,states⟩:=run
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,caps,cp,cz,first,reference,points⟩:=states centers
  refine ⟨small,caps,cp,cz,first,reference,?_⟩
  intro state standard initial exit low high phase wave site t own
  have geo:=initial.trans geoCap
  have pde:=initial.trans sourceCap
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block 0).ε exp state.width_le_one (standard.feedback_margin exp)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block 0).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent 0-2*par.β-2*loss) sampled.floor
    change Real.sqrt (state.amplitude^(blockExponent 0-2*par.β-2*loss))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent 0/2-par.β-loss)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent 0/2-par.β-loss≤blockExponent 0/2-par.β-par.η by linarith only [wide])
    change (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block 0).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent 0),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) slow ∧
        R.packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z joint) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (quote.unit:ℝ) true := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner:centers i+(terminalWidth:ℝ) • y xm∈roomBaseᶠ a:=by rw [coord xm]; exact (slots xm).2
    have info:=reached xm 0 state standard initial exit low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
       equals,signed,rawJet,damping,jointPrice,plan⟩:=
      purchase a member centers (starts i (centers i)) small state guard _ standard high low orderPaid
        exp geo (normals a member (centers i)) (y xm) inner xm (hx xm) target back
        info.2.1.2 info.2.2 par (blockExponent 0-2*par.β-2*loss) sampled
        (by linarith only [par.beta_pos,par.eta_pos,wide])
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent 0-2*par.β-2*loss))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawJet jointPrice
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
      menu.radius forcing (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window physicalBall
      (fun z hz=>signed z (by rwa [equals]))
    have active:room.active⊆W.domain:=by rw [equals]; exact room.subset
    have obs:room.active⊆site.obs i:=by
      intro z hz
      have outer:z∈Metric.closedBall (y xm) (2*t):=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
      exact (observed outer).1
    let f:=menu.slots anchors (hx xm) _ _ _
    have eqn:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at eqn
    refine ⟨room,rfl,?_,rfl,obs,_,f,eqn.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      fun z h=>W.cost z (active h),fun z h=>W.margin z (active h),rawJet w short room.active active,
      (congrArg (fun rad=>P.PolynomialGaussianBounds rad quote.λ quote.gaussianValue) menu.radius).mp damping,
      fun Z sub=>jointPrice w short wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave grade⟩
    change Metric.closedBall (y xm) (2*(t/4))⊆_
    rwa [show 2*(t/4)=t/2 by ring]
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  refine ⟨R,E₀,kept,bumps,?_,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent 0≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos 0) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent 0/2-par.β-loss≤x/2-par.β by linarith only [ex,par.eta_pos,wide])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent 0/2-par.β-loss)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent 0/2-par.β-loss)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro v
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent 0)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block 0) grade g Fout smoothFout αt slopePos slopeOne
      0 par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order 0 J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.λ quote.gaussianValue anchors.productMassFee joint
      bound γ slow scalar ratePos anchors.productMassFee_one quote.margin_pos
      ((le_max_right _ _).trans (le_max_right _ _)) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (quote.unit:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

include hh rawSmooth in
/-- Read the initial polynomial on the square partition of the reached state.
The same installed amplitude fits the two previously purchased entries, and
each angular label keeps the initial MTJ quote's strictly positive density. -/
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_run (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (par:PhysicalFeedbackParameters n 0) (bill guard Λ entry H maxμ:ℝ) (hg:0<guard)
    (entryOne:entry≤1) (bufferAt:∀a w:ℝ,0<a→a≤entry→0<w→w≤1→
      2*(w*a^(blockExponent 0/2048))≤atlas.radius)
    (slopePos:0<αt) (slopeOne:αt≤1) (slopeBought:αt≤maxμ)
    (grade:(blocks.block 0).grade=Checks.outputGrade (blockExponent 0))
    (exp:(blocks.block 0).ε=blockExponent 0/2048) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fee:=quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      (blocks.block 0).grade J L α₀ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+32) Λ entry H maxμ →
    InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
    ∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ),
    installedQuarticAmplitude atlas blocks request guard hg≤entry →
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry par 32 atlas.radius fee J →
    (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀state:stateᶠ,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) 0 state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg 0 →
      ‖state.low atlas centers terminalWidth‖≤guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
        (quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0)) state →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout αt slopePos slopeOne 0 par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
          let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
            max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z joint) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  have orderPaid:max 1 (J+513)+1≤quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0):=by
    obtain ⟨a,b⟩:=native_quartic_moment_orders n 0 m₁
    change 1≤J at a
    change J+514≤_ at b
    omega
  exact anchors.first_quoted_density_on_flight (hh:=hh) (rawSmooth:=rawSmooth) (seed:=seed)
    (spray:=spray) (q:=q) (U:=U) (names:=names) (rooms:=rooms) (width:=width)
    (pulseWidth:=pulseWidth) (place:=place) (seeds:=seeds) (doors:=doors) (core:=core)
    (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
    isHaar compact mass quote geometry cover par par.η le_rfl
    (gaussian_flight_exponent par (Or.inl rfl) (by linarith only [par.eta_pos]))
    (quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0)) orderPaid
    bill guard Λ entry H maxμ hg entryOne bufferAt slopePos slopeOne slopeBought grade exp

/-- The primitive budget for a positive block uses its own canonical grade,
the priced spatial derivatives on that block, and the same scalar as the first block. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.stageSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (stage J:ℕ) (slow joint:ℝ) : ℕ→ℝ×ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas stage J) anchors.productMassFee joint
    quote.λ quote.gaussianValue bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

/-- Choose the spatial lattice order before either price. On each physical
band its mesh error has the same majorant as the material Taylor tail. -/
theorem exists_fixed_flight_mesh_order {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (p:ℕ) :
    ∃ Ngrid:ℕ,0<Ngrid ∧ ∀h:ℝ,0<h→h≤1→∀x:ℝ,
      (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      let d:=Real.sqrt (h^x)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      let step:=d*h^par.β
      0<step ∧ step≤d ∧ (step/d)^Ngrid≤(d/w)^(p+1) := by
  let gain:=blockExponent stage/640
  let exponent:=(gain+par.β)*((p+1:ℕ):ℝ)
  have gainPos:0<gain:=div_pos (blockExponent_pos stage) (by norm_num)
  have expoPos:0<exponent:=mul_pos (add_pos gainPos par.beta_pos) (by positivity)
  obtain ⟨Ngrid,greater⟩:=exists_nat_gt (exponent/par.β)
  have covers:exponent<par.β*(Ngrid:ℝ):=by
    simpa only [mul_comm] using (div_lt_iff₀ par.beta_pos).mp greater
  have gridPos:0<Ngrid:=by
    by_contra! zero
    rw [show Ngrid=0 by omega] at covers
    simp only [Nat.cast_zero,mul_zero] at covers
    linarith only [expoPos,covers]
  refine ⟨Ngrid,gridPos,?_⟩
  intro h hp hOne x band d w step
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp x)
  have factor:0<h^par.β:=Real.rpow_pos_of_pos hp _
  have sr:step/d=h^par.β:=by
    change d*h^par.β/d=h^par.β
    field_simp [dd.ne'] <;> ring
  have root:d=h^(x/2):=by
    dsimp only [d]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1
    ring
  have gUpper:x/2-(blockExponent stage/2-gain)≤gain+par.β:=by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have rescale:d/w=(128/33:ℝ)*h^(x/2-(blockExponent stage/2-gain)):=by
    rw [root,Real.rpow_sub hp]
    dsimp only [w,gain]
    field_simp [(Real.rpow_pos_of_pos hp (blockExponent stage/2-blockExponent stage/640)).ne'] <;> ring
  have oneBand:h^(gain+par.β)≤d/w:=by
    rw [rescale]
    exact (Real.rpow_le_rpow_of_exponent_ge hp hOne gUpper).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) (by norm_num))
  refine ⟨mul_pos dd factor,mul_le_of_le_one_right dd.le (Real.rpow_le_one hp.le hOne par.beta_pos.le),?_⟩
  calc
    _ = h^(par.β*(Ngrid:ℝ)) := by rw [sr,Real.rpow_mul_natCast hp.le]
    _ ≤ h^exponent := Real.rpow_le_rpow_of_exponent_ge hp hOne covers.le
    _ = (h^(gain+par.β))^(p+1) := by dsimp only [exponent]; rw [Real.rpow_mul_natCast hp.le]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) oneBand _


/-- The same mesh order applies to the finite Gaussian sum and both
physical widths. Its definition does not use the packet or its price. -/
noncomputable def fixedPrimaryMeshOrder {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (p:ℕ) : ℕ :=
  (exists_fixed_flight_mesh_order par p).choose

/-- The two spatial errors use one early scalar ceiling. The continuous
error retains the placed strain, and the lattice term retains its separate
Taylor and Gaussian mesh contributions. -/
theorem fixed_primary_spatial_budget {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p:ℕ) (continuousFee gridFee tolerance:ℝ) (gridNonnegative:0≤gridFee)
    {h x:ℝ} (hp:0<h) (hOne:h≤1)
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) :
    let d:=Real.sqrt (h^x)
    let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
    let step:=d*h^par.β
    let material:=(d/w)^(p+1)
    let mesh:=(step/d)^(fixedPrimaryMeshOrder par p)
    (continuousFee+2*gridFee)*material≤tolerance*h^(9/8:ℝ) →
      0<step ∧ step≤d ∧ mesh≤material ∧
        material*continuousFee+(material+mesh)*gridFee≤tolerance*h^(9/8:ℝ) := by
  intro d w step material mesh bought
  obtain ⟨positive,small,estimate⟩:=(exists_fixed_flight_mesh_order par p).choose_spec.2 h hp hOne x band
  refine ⟨positive,small,estimate,?_⟩
  calc
    _≤material*continuousFee+(material+material)*gridFee:=
      add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add_left estimate material) gridNonnegative) _
    _=(continuousFee+2*gridFee)*material:=by ring
    _≤_:=bought

/-- Compute the price which must precede the initial or successor
amplitude. All derivative data in it belongs to the original quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N:ℕ) (joint:ℝ) (prices:ℕ→ℝ×ℝ) : ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let pos:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  let mass:=anchors.productMassFee
  physicalPositivePrimaryPairFee atlas geometry p N count par mass joint quote.λ quote.gaussianValue
      pos (fun j=>(prices j).2) +
    2*physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
      mass joint quote.λ quote.gaussianValue pos (fun j=>(prices j).2)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.one_le_spatialSourcePrice
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N:ℕ) (joint:ℝ) (prices:ℕ→ℝ×ℝ) : 1≤quote.spatialSourcePrice geometry par p N joint prices := by
  unfold OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
  dsimp only
  exact (le_max_left _ _).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))))

/-- Purchase a common two-band positive-width remainder threshold at a
fixed stage. Both the price and the physical chart scale are explicit. -/
theorem exists_fixed_positive_primary_entry (n stage:ℕ) (par:PhysicalFeedbackParameters n stage)
    (K tolerance:ℝ) (one:1≤K) (ht:0<tolerance) :
    let p:=nativeGridFeedbackDepth n stage-520
    ∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→∀x:ℝ,
      (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      let d:=Real.sqrt (h^x)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      K*(d/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧ d≤w := by
  intro p
  let depth:=nativeGridFeedbackDepth n stage
  have returns:4<((depth:ℝ)+1)*(32*blockExponent stage/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n stage).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain ⟨entry,hEntry,entryOne,price⟩:=exists_fixed_flight_taylor_entry (blockExponent_pos stage)
    (blockExponent_le stage) depth returns K (128/33) (min tolerance 1) (zero_le_one.trans one)
    (by norm_num) (lt_min ht zero_lt_one)
  refine ⟨entry,hEntry,entryOne,?_⟩
  intro h hh used x band d w
  have small:=used.trans entryOne
  have lower:blockExponent stage≤x:=by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have hw:0<w:=by dsimp only [w]; positivity
  have dn:0≤d:=Real.sqrt_nonneg _
  have base:d/w≤(128/33:ℝ)*h^(blockExponent stage/640):=by
    have hz:d=h^(x/2):=by
      rw [show d=Real.sqrt (h^x) from rfl,Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (β:=par.β) hh small lower).1
    rw [show (blockExponent stage-2*(blockExponent stage/640))/2=
      blockExponent stage/2-blockExponent stage/640 by ring] at ratio
    rw [hz]
    calc
      h^(x/2)/w=(128/33:ℝ)*(h^(x/2)/h^(blockExponent stage/2-blockExponent stage/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent stage/2-blockExponent stage/640)).ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  have nn:=div_nonneg dn hw.le
  have spent:=price h hh used (d/w) nn base
  have short:(d/w)^(p+1)≤1:=calc
    _≤K*(d/w)^(p+1):=le_mul_of_one_le_left (pow_nonneg nn _) one
    _≤min tolerance 1*h^(9/8:ℝ):=spent
    _≤1:=by
      have low:=mul_le_mul_of_nonneg_right (min_le_right tolerance 1) (Real.rpow_nonneg hh.le (9/8:ℝ))
      rw [one_mul] at low
      exact low.trans (Real.rpow_le_one hh.le small (by norm_num))
  have ratio:d/w≤1:=by
    by_contra! larger
    exact (not_lt_of_ge short) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
  exact ⟨spent.trans (mul_le_mul_of_nonneg_right (min_le_left tolerance 1) (Real.rpow_nonneg hh.le _)),
    (div_le_one hw).1 ratio⟩

section RegisteredAddressPairs

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

local notation "RegisteredOutput" => CriticalEmbedding.E qFrame
local notation "RegisteredJet" => ((HeldChartMark Model (n/20)×Vg)×(RegisteredOutput→L[ℝ]RegisteredOutput))×
  ((Vg→L[ℝ]RegisteredOutput)×(Model→L[ℝ]Vg→L[ℝ]RegisteredOutput))
local notation "registeredValues" i₀ => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)
local notation "registeredDerivatives" i₀ => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)

/-- The angular covector of the actual addressed native sheet, before
multiplication by its independently sampled radial coordinate. -/
def OriginalTerminalTemplates.Address.directionAt {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (radius:ℝ) (u:NativeMarkSource 96 (a.haarArity (registry:=book))) :
    StrongDual ℝ Model :=
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  (T.source a.center.val).chart (1,cell.angle (rawAt,cell.sectionPoint rawAt+radius • u))

/-- Reindex the actual radial sheet into the live cell that controls the
complete material row on the entire selected window. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.registered_radial_sheet
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm a)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁}
    {y:Model} {radius:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N₁ y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius)
    (registered:menu.RegisteredRawWindow anchors hx stamp kernel frames) (j:Fin P.count) :
    let l:anchors.Label i true:=(menu.index j).val
    let fz:=anchors.frozen l
    ∃ observer:l.1.val.core ×ˢ orthogonalOutputActions RegisteredOutput,
      ∃ member:observer∈(anchors.family i true l.1).window l.2,
      let live:=anchors.matched l observer member
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      ∃ read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐnativeRadialBody K,
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j))))
          (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
        ∀z∈P.window,let rawAt:=frozen_mean_jet N₁ (fz.mark,fz.action) z
          Surjective rawAt.2.1 ∧ _root_.dist rawAt ((live.mark,live.action),live.nominalJetPair book)<r ∧
          ∀t,let draw:=nativeRadialSourceSplit _ (read t).val
            draw.2=(nativeRadialSourceSplit _ t.val).2 ∧
            live.directionAt (book:=book) rawAt P.samplingRadius draw.1=
              fz.directionAt (book:=book) rawAt P.samplingRadius
                (menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ t).val) := by
  intro l fz
  obtain ⟨observer,member,close⟩:=registered j
  obtain ⟨read,law,split⟩:=menu.radial_source_angle anchors hx stamp kernel frames j
  refine ⟨observer,member,read,law,?_⟩
  intro z hz rawAt
  refine ⟨N₁.onto z (P.inDomain hz),close z hz,?_⟩
  intro t draw
  exact ⟨congrArg Prod.snd (split t),congrArg (fz.directionAt (book:=book) rawAt P.samplingRadius)
    (congrArg Prod.fst (split t))⟩

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.registered_radial_sheet

private theorem registered_address_membership {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (close:_root_.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r) :
    let T:=book.template i side a.room
    rawAt∈nativeRawCoverBody (outputOrbitShape (a.room.val.shape (registeredValues i)))
      (outputOrbitJet (a.room.val.jet (registeredDerivatives i))) (T.window a.center) r := by
  intro T
  let o:a.room.val.core ×ˢ orthogonalOutputActions RegisteredOutput:=
    ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  obtain ⟨stem,operators⟩:=max_lt_iff.mp close
  obtain ⟨row,deriv⟩:=max_lt_iff.mp operators
  exact ⟨o,a.selected,stem.le,by simpa only [dist_eq_norm] using row.le,
    by simpa only [dist_eq_norm] using deriv.le⟩

private theorem registered_address_continuous {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (row:Surjective rawAt.2.1)
    (close:_root_.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r)
    (radius:ℝ) (scale:radius∈Icc 0 r):
    ContinuousOn (a.directionAt (book:=book) rawAt radius)
      (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))) := by
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let take:=fun u:NativeMarkSource 96 (a.haarArity (registry:=book))=>
    (rawAt,cell.sectionPoint rawAt+radius • u)
  have cont:Continuous take:=continuous_const.prodMk (continuous_const.add (continuous_const.smul continuous_id))
  obtain ⟨_,_,regular,_,fits⟩:=a.gaussian_guard_domain book
  have active:=fits rawAt ⟨row,close⟩ radius scale
  exact (T.source a.center.val).chart.continuous.comp_continuousOn
    (continuousOn_const.prodMk (regular.2.2.2.continuousOn.comp cont.continuousOn active))

/-- On two addressed cells the second quadratic test is pulled back
through its actual cotangent chart change. The Hessian floor is for the
same changed chart and the first cell's moving kernel basis. -/
theorem OriginalTerminalTemplates.addressed_radial_pair_price
    {i₁ i₂:«ι»} {s₁ s₂:Bool} (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
    (jet₁ jet₂:RegisteredJet) (sur₁:Surjective jet₁.2.1) (sur₂:Surjective jet₂.2.1)
    (close₁:_root_.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r)
    (close₂:_root_.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r)
    (β₀:Basis (Fin n) ℝ (StrongDual ℝ Model))
    (βrow:Basis (Fin n) ℝ ((book.template i₁ s₁ a.room).nominatedShape a.center).ker)
    (transport:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model)
    {κ coeffC smallTest:ℝ} {power:ℕ} (hκ:0<κ)
    (hessian:(book.template i₁ s₁ a.room).RegisteredHessianPrice a.center β₀ βrow
      (((book.template i₂ s₂ b.room).source b.center.val).chart.trans transport) κ)
    (quadratic:(book.template i₂ s₂ b.room).QuadraticCellPrice b.center coeffC smallTest power)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (dim:2≤n) (shift:StrongDual ℝ Model) (c₁ c₂:ℝ) {h₀ η ρ₀ radius gain:ℝ}
    (hp:0<h₀) (rp:0<ρ₀) (positive:0<radius) (small:radius≤r) (nn:0≤gain)
    (ha:ρ₀≤|c₁|) (hb:ρ₀≤|c₂|) (tested:h₀^(η/2)<smallTest) :
    let t₁:=book.template i₁ s₁ a.room
    let t₂:=book.template i₂ s₂ b.room
    let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let rows:=fun l=>rankQKernelGraph (t₁.nominatedShape a.center) jet₁.2.1 (βrow l)
    let detAt:=fun ξ=>(nativeRegisteredPencilMatrix j₀ β₀ rows ξ).det
    let α:=fun t:ℝ=>1+radius*(t+1/2)
    let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
    let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
    let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law₁.prod law₂) {z:nativeRadialBody K×nativeRadialBody L₂ |
      let x:=nativeRadialSourceSplit _ z.1.val
      let y:=nativeRadialSourceSplit _ z.2.val
      |detAt (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
        (α y.2*c₂) • transport (b.directionAt (book:=book) jet₂ radius y.1))|≤gain*ρ₀^n*h₀^η} ≤
      μ K*(ENNReal.ofReal ((radius^finrank ℝ (NativeMarkSource 96 (b.haarArity (registry:=book))))⁻¹)*
        ENNReal.ofReal (coeffC*(h₀^(η/2))^((power:ℝ)⁻¹)))+
      (μ K*ν L₂)*ENNReal.ofReal (radius⁻¹^2*(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h₀^(η/(4*(n:ℝ)))) := by
  intro t₁ t₂ K L₂ μ ν rows detAt α law₁ law₂ rem
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have kc:IsCompact K:=compact _ _ _
  have lc:IsCompact L₂:=compact _ _ _
  let dir₁:=a.directionAt (book:=book) jet₁ radius
  let dir₂:=fun y=>transport (b.directionAt (book:=book) jet₂ radius y)
  have meas₁:Measurable (fun x:K=>dir₁ x.val):=(continuousOn_iff_continuous_restrict.mp
    (registered_address_continuous a jet₁ sur₁ close₁ radius ⟨positive.le,small⟩)).measurable
  have meas₂:Measurable (fun y:L₂=>dir₂ y.val):=transport.continuous.measurable.comp
    (continuousOn_iff_continuous_restrict.mp
      (registered_address_continuous b jet₂ sur₂ close₂ radius ⟨positive.le,small⟩)).measurable
  obtain ⟨u,hu,ru⟩:=(MeasurableEmbedding.subtype_coe kc.measurableSet).exists_measurable_extend
    meas₁ (fun _=>inferInstance)
  obtain ⟨v,hv,rv⟩:=(MeasurableEmbedding.subtype_coe lc.measurableSet).exists_measurable_extend
    meas₂ (fun _=>inferInstance)
  have one (x) (hx:x∈K):u x=dir₁ x:=congrFun ru ⟨x,hx⟩
  have two (x) (hx:x∈L₂):v x=dir₂ x:=congrFun rv ⟨x,hx⟩
  have input₁:=registered_address_membership a jet₁ close₁
  have input₂:=registered_address_membership b jet₂ close₂
  let chart₂:=((t₂.source b.center.val).chart.trans transport)
  have signed:=hessian jet₁ input₁
  have charge:=native_registered_mixed_sheet_price μ ν K L₂ kc lc j₀ β₀ rows
    (by simpa only [Fintype.card_fin] using dim) u v hu hv chart₂ shift c₁ c₂ hp rp positive
    small hκ nn ha hb tested
  have quadraticCharge (Q:QuadraticForm ℝ (StrongDual ℝ Model))
      (normed:homogeneousCoefficientNorm (Q.comp chart₂.toLinearMap)=1) (t:ℝ) (ht:0<t) (ht':t<smallTest) :
      ν {y∈L₂ | |Q (v y)|≤t}≤ENNReal.ofReal ((radius^finrank ℝ
        (NativeMarkSource 96 (b.haarArity (registry:=book))))⁻¹)*ENNReal.ofReal (coeffC*t^((power:ℝ)⁻¹)) := by
    have actual:{y∈L₂ | |Q (v y)|≤t}={y∈L₂ | |(Q.comp transport.toLinearMap)
        (b.directionAt (book:=book) jet₂ radius y)|≤t} := by
      ext y
      constructor <;> rintro ⟨inside,h⟩ <;> refine ⟨inside,?_⟩
      · simpa only [two y inside] using h
      · simpa only [two y inside] using h
    rw [actual]
    exact quadratic jet₂ input₂ radius positive small (Q.comp transport.toLinearMap) normed t ht ht'
  have lower(x)(hx:x∈K):
      2*κ≤homogeneousCoefficientNorm (((fderiv ℝ (fderiv ℝ detAt) (u x)).toLinearMap₁₂.toQuadraticMap).comp
        chart₂.toLinearMap):=by rw [one x hx];exact signed.2 radius positive.le small x hx
  have bound:=charge quadraticCharge lower
  simp only [Fintype.card_fin] at bound
  apply le_trans (le_of_eq _) bound
  congr 1
  ext z
  change |detAt _|≤_ ↔ |detAt _|≤_
  rw [one _ z.1.property.1,two _ z.2.property.1]

/-- The ordinary failure estimate is read from the very sheet used in
the positive moment rule. The new radial coordinate disappears under
the original angular marginal, while the other sheets keep their mass. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.registered_ordinary_price
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm a)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁}
    {y:Model} {radius:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N₁ y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius) {demand:Model→StrongDual ℝ Vg}
    (receipt:menu.WindowReceipt anchors hx stamp kernel frames demand)
    (haar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (z₀:Model) (hz:z₀∈P.window) (atMetric:N₁.metric z₀=met)
    (j:Fin P.count) {k:ℕ} (arity:Fin k→ℕ) (l:Fin k)
    (read:nativeRadialBody (nativeSamplingUnitBall (arity l))→bodies i (P.sheet j) (P.arity j))
    (projected:MeasurePreserving read (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity l)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity l))))) (P.sheetLaw j))
    (rate:radialMomentBody arity→ℝ)
    (same:∀θ,rate θ=P.fieldRatio j z₀ (read (radialMomentSheet arity l θ)))
    (ε₀:ℝ) (positive:0≤ε₀) (unit:ε₀≤1) :
    (radialMomentHaar arity).real (spectralFailure rate ε₀)≤
      (radialOtherSheetMass arity l).toReal*(anchors.ordinaryRatioBudget*ε₀/P.samplingRadius) := by
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure (P.sheetLaw j):=(compactMaterialHaar_spec _ _ (compact _ _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure anchors hx stamp kernel frames menu receipt haar compact
    z₀ hz j ε₀ positive unit
  rw [←menu.fieldRatio_eq anchors hx stamp kernel frames j z₀ atMetric] at original
  let B:=spectralFailure (P.fieldRatio j z₀) ε₀
  have source:(P.sheetLaw j).real B≤anchors.ordinaryRatioBudget*ε₀/P.samplingRadius:=by
    have price:=ENNReal.toReal_mono ENNReal.ofReal_ne_top original
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (zero_le_one.trans
      anchors.ordinaryRatioBudget_spec.1) positive) P.radius_pos.le)] at price
    exact price
  have pull:spectralFailure rate ε₀=(read ∘ radialMomentSheet arity l) ⁻¹' B:=by
    rw [funext same]
    rfl
  rw [pull]
  exact (radialMomentSheet_event_price arity l (P.sheetLaw j) read projected B).trans
    (mul_le_mul_of_nonneg_left source ENNReal.toReal_nonneg)


#print axioms material_divided_difference_prices
#print axioms ordinaryOffsetRemainder_rectangle



/-- All the determinants used by the two-sheet sublevel bound are
charged to the original finite book. The kernel basis is chosen once per
first cell, independently of the second cell, the frame and the amplitude. -/
theorem OriginalTerminalTemplates.registered_mixed_sheet_cost
    (windows:∀i side room,(book.template i side room).QuadraticWindows)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀(i₁ i₂:«ι») (s₁ s₂:Bool) (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
        (L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(jet₁ jet₂:RegisteredJet),Surjective jet₁.2.1→Surjective jet₂.2.1→
        _root_.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r →
        _root_.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r →
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let idx:Idx:=⟨i₁,s₁,a.room,a.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape a.center) jet₁.2.1 (rowBasis idx l)
        let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
        let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
        let radius:=r*h^par.β
        let α:=fun t:ℝ=>1+radius*(t+1/2)
        (law₁.prod law₂).real {z:nativeRadialBody K×nativeRadialBody L₂ |
          let x:=nativeRadialSourceSplit _ z.1.val
          let y:=nativeRadialSourceSplit _ z.2.val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
             (α y.2*c₂) • L (b.directionAt (book:=book) jet₂ radius y.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  classical
  intro Idx templ
  obtain ⟨C,ε₀,m,dᵥ,hC,hε,_,hm,hd,qbound⟩:=book.quadratic_sublevel_inventory haar windows
  obtain ⟨β,rowBasis,hessian⟩:=book.registered_hessian_transport_inventory windows
  have hn:0<n:=by omega
  refine ⟨ε₀,hε,m,dᵥ,hm,hd,?_⟩
  intro exponent
  refine ⟨lt_min (by positivity) (by positivity),β,rowBasis,?_⟩
  intro inverseBound gain hInv hGain
  obtain ⟨κ,hκ,pairs⟩:=hessian inverseBound hInv
  let dimension (u:Idx):ℕ:=finrank ℝ (NativeMarkSource 96 ((templ u).cell u.2.2.2).d)
  let mass (u:Idx):ℝ:=(laws u.1 ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩
    ((templ u).cell u.2.2.2).d).real (bodies u.1
      ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩ ((templ u).cell u.2.2.2).d)
  let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
  let factor:=(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)
  have remPos:0<rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n
    (by linarith only [rp]) (by linarith only [rp])
  have factorNN:0≤factor:=Real.rpow_nonneg (div_nonneg (mul_nonneg remPos.le hGain) hκ.le) _
  let cost (uv:Idx×Idx):ℝ:=(r^dimension uv.2)⁻¹*(mass uv.1*C)+r⁻¹^2*(mass uv.1*mass uv.2*factor)
  have costNN (uv:Idx×Idx):0≤cost uv:=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg rp.le _)) (mul_nonneg ENNReal.toReal_nonneg hC.le))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN))
  let fee:=1+∑uv:Idx×Idx,cost uv
  refine ⟨fee,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun uv _=>costNN uv)),?_⟩
  intro i₁ i₂ s₁ s₂ a b L hL jet₁ jet₂ sur₁ sur₂ close₁ close₂ stage par h hp one tested
    shift c₁ c₂ ρ₀ hρ ha hb idx rows K L₂ μ ν law₁ law₂ radius α
  let other:Idx:=⟨i₂,s₂,b.room,b.center⟩
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have mf:μ K≠∞:=(show IsCompact K from compact _ _ _).measure_lt_top.ne
  have nf:ν L₂≠∞:=(show IsCompact L₂ from compact _ _ _).measure_lt_top.ne
  have pos:0<radius:=mul_pos rp (Real.rpow_pos_of_pos hp _)
  have small:radius≤r:=mul_le_of_le_one_right rp.le (Real.rpow_le_one hp.le one par.beta_pos.le)
  have quad:=qbound i₂ s₂ b.room b.center
  have dimBound:dimension other≤dᵥ:=by have hdim:=quad.1;change dimension other+1≤dᵥ at hdim;omega
  have raw:=book.addressed_radial_pair_price a b jet₁ jet₂ sur₁ sur₂ close₁ close₂
    (β idx) (rowBasis idx) L hκ (pairs idx other L hL) quad.2 haar compact spatial
    shift c₁ c₂ hp hρ pos small hGain ha hb tested
  have A:0≤mass idx*C:=mul_nonneg ENNReal.toReal_nonneg hC.le
  have B:0≤mass idx*mass other*factor:=mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN
  have analytic:=mixed_radial_sublevel_power hm hn dimBound hd hp one rp par.beta_pos.le par.eta_pos.le
    A B (min_le_left _ _) (min_le_right _ _)
  have finite₁:μ K*(ENNReal.ofReal ((radius^dimension other)⁻¹)*
      ENNReal.ofReal (C*(h^(par.η/2))^((m:ℝ)⁻¹)))≠∞:=ENNReal.mul_ne_top mf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have finite₂:μ K*ν L₂*ENNReal.ofReal (radius⁻¹^2*factor*h^(par.η/(4*(n:ℝ))))≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top mf nf) ENNReal.ofReal_ne_top
  have reduced:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite₁,finite₂⟩) raw
  rw [ENNReal.toReal_add finite₁ finite₂] at reduced
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg pos.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) factorNN) (Real.rpow_nonneg hp.le _))] at reduced
  have major:cost (idx,other)≤fee:=by
    have bound:=Finset.single_le_sum (f:=cost) (fun x _=>costNN x) (Finset.mem_univ (idx,other))
    dsimp only [fee];linarith
  apply le_trans reduced
  apply le_trans _ (mul_le_mul_of_nonneg_right major (Real.rpow_nonneg hp.le _))
  convert analytic using 1 <;> dsimp only [cost,mass,dimension,idx,other,factor,rem,radius,exponent] <;> ring


end RegisteredAddressPairs

/-- The same packet and its original Haar sources control the complete nonlinear
response on the sampling segment, including independent angles at each finite center. -/
def OriginalRoomFrozenResponses
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (laws i) (bodies i) a xm) : Prop :=
  let P:=R.packet
  ∀ degree m:ℕ,∀ price coord:ℝ,book.GaussianJets δ₁ 3 (degree+1+m) price →
    1≤coord → ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord →
    ‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord →
    (∀j,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j)) →
    P.FrozenMomentResponses degree m price coord ∧ P.FrozenAngularJets (degree+1+m) price

/-- The finite partition and its positive density fields on the actual
installed map and on a single reference budget. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStagesAtAngularRadiusWithOrders
    (grades:PaidMaterialGrades n) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ) (keepInitial:Bool:=false) (keepLayout:Bool:=true) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (if keepInitial then costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee
      else costs 0=quote.solvedSourceFees geometry) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (if keepLayout then ∀xm:M,
          ((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound) ∧
          OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) (R xm)
        else ∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

/-- The original opening, angular marginal and fixed material reference
belong to this elected radial room, including after the spatial partition. -/
def OriginalRadialRoomTrace
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm) (keepRegistration : Bool := false) : Prop :=
  ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
  ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
  ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
    MaterialEstimateWithRows keepRegistration
      (Nonempty (menu.WindowReceipt anchors hx stamp kernel frame
        ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart i) site.demand.val)))
      (menu.RegisteredRawWindow anchors hx stamp kernel frame ∧ Convex ℝ P.window) ∧
    ∃labels:Fin P.count≃Fin R.packet.count,
      R.center=y ∧ R.normal=N ∧ P.RadialGaussianReadings R.packet labels ∧ R.packet.window=P.window ∧
      (∀j,R.packet.arity (labels j)=P.arity j+1 ∧ R.packet.sheet (labels j)=P.sheet j) ∧
      (∀ degree m:ℕ,∀price coord:ℝ,0≤price → book.GaussianJets δ₁ 3 (degree+1+m) price →
        1≤coord → ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord →
        ‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord →
        (∀j,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j)) →
        R.packet.FrozenAngularJets (degree+1+m) (radialMaterialJointFee n (degree+1+m) r price price)) ∧
        ∀ j,∃ read : nativeRadialBody (bodies i (P.sheet j) (P.arity j)) ≃ᵐ
              nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
          MeasurePreserving read
            (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
              (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
          MeasurePreserving ((nativeRadialAngularKey _) ∘ read.symm)
            (R.packet.sheetLaw (labels j)) (P.sheetLaw j) ∧
          MaterialEstimateWithRows keepRegistration
            (∀z∈P.window,∀θ,R.packet.fieldRatio (labels j) z θ=
              P.fieldRatio j z (nativeRadialAngularKey _ (read.symm θ)))
            (R.packet.basis=P.basis ∧ ∀z∈P.window,∀θ,
              let draw:=read.symm θ
              let key:=nativeRadialAngularKey _ draw
              let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
              let fresh:=R.packet.original (labels j)
              let old:=P.original j
              fresh.frequency (z,fresh.offset z+R.packet.samplingRadius • θ.val)=
                α • old.frequency (z,old.offset z+P.samplingRadius • key.val)) ∧
          ∀ part reg cc inside order (z : R.active) (θ : R.packet.commonBody) (d : ℝ),
            let mark := ((R.dividedGaussian part reg cc inside order).menu (labels j)).mark θ (d,z.val)
            let draw := read.symm (R.packet.key (labels j) θ)
            let key := nativeRadialAngularKey _ draw
            let old := P.original j
            let p := (z.val,old.offset z.val+P.samplingRadius • key.val)
            let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
            let coords := EuclideanSpace.equiv (Fin n) ℝ
            mark.frequency=α • old.frequency p ∧
            mark.damping=markHessianForm (α • old.angular.hessian p) coords Complex.imCLM ∧
            mark.chirp=markHessianForm (α • old.angular.hessian p) coords Complex.reCLM ∧
            α∈Icc (1:ℝ) (1+P.samplingRadius) ∧
            ∀(K:Set Model),IsCompact K → Convex ℝ K → K⊆P.window →
            ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J → ∀fee:ℝ,P.JointCoefficientPrice J v K fee →
            ∀zref∈K,z.val∈K → ∀transition:Model→L[ℝ]Model,
              let target := α • old.frequency (zref,old.offset zref+P.samplingRadius • key.val)
              ‖mark.frequency.comp transition-target.comp transition‖≤
                (1+P.samplingRadius)*((fee/(v:ℝ))*_root_.dist z.val zref)*‖transition‖

theorem OriginalRadialRoomTrace.to_unregistered
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm} {keepRegistration:Bool}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRegistration) :
    OriginalRadialRoomTrace (δ₁:=δ₁) anchors R := by
  cases keepRegistration
  · exact trace
  · obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,center,normal,readings,window,
      shape,angular,fields⟩:=trace
    refine ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt.1,labels,center,normal,readings,window,
      shape,angular,?_⟩
    intro j
    obtain ⟨read,law,marginal,ratio,marks⟩:=fields j
    exact ⟨read,law,marginal,ratio.1,marks⟩

/-- The frequency tested at the reference is the chart frequency of the
original elected cell. The radial scalar, angular coordinate and original
sheet measure all come from the same draw used by the Gaussian position. -/
theorem OriginalRadialRoomTrace.address_frequency_at_reference
    {keepRegistration : Bool := false}
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRegistration) :
    ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
    ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
    ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
      ∃labels:Fin P.count≃Fin R.packet.count,
      MaterialEstimateWithRows keepRegistration (R.normal=N)
        (menu.RegisteredRawWindow anchors hx stamp kernel frame) ∧ R.packet.window=P.window ∧
      ∀j:Fin P.count,∃read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐ
            nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
        ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ),
          let G:=R.dividedGaussian part reg cc supplied order
          let fz:=anchors.frozen (menu.index j).val
          let raw:=fun z=>frozen_mean_jet N (fz.mark,fz.action) z
          let draw:=read.symm (R.packet.key (labels j) θ)
          let u:=menu.sourceAngle anchors hx stamp kernel frame j (nativeRadialAngularKey _ draw).val
          let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
          let target:=fun z:Model=>α • fz.directionAt (book:=book) (raw z) P.samplingRadius u
          (∀z∈R.active,((G.menu (labels j)).mark θ (d,z)).frequency=target z) ∧
          ∀(K:Set Model),IsCompact K→Convex ℝ K→K⊆R.active→
          ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→R.packet.JointCoefficientPrice J v K fee→
          ∀c∈K,∀z∈K,∀C Z:Model→L[ℝ]Model,
            ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-(target z).comp Z‖≤
              (fee/(v:ℝ)*_root_.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  refine ⟨y,N,P,hx,stamp,kernel,frame,menu,labels,?_,window,?_⟩
  · cases keepRegistration
    · exact normal
    · exact ⟨normal,receipt.2.1⟩
  intro j
  obtain ⟨read,law,_,_,appears⟩:=fields j
  refine ⟨read,law,?_⟩
  intro part reg cc supplied order θ d G fz raw draw u α target
  have mark(z:Model)(hz:z∈R.active):((G.menu (labels j)).mark θ (d,z)).frequency=target z:=by
    have hzMet:N.metric z=met:=by rw [←normal,R.metric_eq]
    have physical:=(appears part reg cc supplied order ⟨z,hz⟩ θ d).1
    have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frame j z hzMet P.samplingRadius
      (nativeRadialAngularKey _ draw).val d
    have frequency:(P.original j).frequency
        (z,(P.original j).offset z+P.samplingRadius • (nativeRadialAngularKey _ draw).val)=
        fz.directionAt (book:=book) (raw z) P.samplingRadius u:=by
      simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
    exact physical.trans (congrArg (fun ξ:StrongDual ℝ Model=>α • ξ) frequency)
  refine ⟨mark,?_⟩
  intro K compact convex subset v J first rate value fee values prices c hc z hz C Z
  rw [←mark z (subset hz)]
  exact R.divided_draw_frequency_difference part reg cc supplied order (labels j) θ
    v J first rate value fee values K compact convex subset prices d hc hz C Z

#print axioms OriginalRadialRoomTrace.address_frequency_at_reference

/-- Use the original sheet and its single radial factor on the whole first window.
The reference may lie outside the physical support of this particular site. -/
theorem OriginalRadialRoomTrace.address_frequency_on_window
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) :
    ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
    ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
    ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
    ∃labels:Fin P.count≃Fin R.packet.count,
      R.normal=N ∧ R.packet.window=P.window ∧ menu.RegisteredRawWindow anchors hx stamp kernel frame ∧
      ∀j:Fin P.count,∃read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐ
            nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
        ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ),
          let G:=R.dividedGaussian part reg cc supplied order
          let fz:=anchors.frozen (menu.index j).val
          let raw:=fun z=>frozen_mean_jet N (fz.mark,fz.action) z
          let draw:=read.symm (R.packet.key (labels j) θ)
          let u:=menu.sourceAngle anchors hx stamp kernel frame j (nativeRadialAngularKey _ draw).val
          let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
          let direction:=fun z:Model=>α • fz.directionAt (book:=book) (raw z) P.samplingRadius u
          ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→
          ∀{c z:Model},c∈R.active→z∈R.packet.window→
            (∀K⊆R.packet.window,R.packet.JointCoefficientPrice J v K fee)→
          ∀C Z:Model→L[ℝ]Model,
            ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-(direction z).comp Z‖≤
              (fee/(v:ℝ)*_root_.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  refine ⟨y,N,P,hx,stamp,kernel,frame,menu,labels,normal,window,receipt.2.1,?_⟩
  have convex:Convex ℝ R.packet.window:=by rw [window]; exact receipt.2.2
  intro j
  obtain ⟨read,law,_,whole,_⟩:=fields j
  refine ⟨read,law,?_⟩
  intro part reg cc supplied order θ d G fz raw draw u α direction v J first rate value fee
    values c z active hz paid C Z
  have cover:segment ℝ c z⊆R.packet.window:=convex.segment_subset (R.subset active) hz
  have compact:IsCompact (segment ℝ c z):=by
    rw [segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have bound:=R.divided_draw_frequency_to_window part reg cc supplied order (labels j) θ
    v J first rate value fee values (segment ℝ c z) compact (convex_segment (𝕜:=ℝ) c z) cover
    (paid _ cover) d active (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) C Z
  have hzP:z∈P.window:=window ▸ hz
  have equal:=whole.2.2 z hzP (R.packet.key (labels j) θ)
  have hzMet:N.metric z=met:=by rw [←normal,R.metric_eq]
  have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frame j z hzMet P.samplingRadius
    (nativeRadialAngularKey _ draw).val d
  have freq:(P.original j).frequency
      (z,(P.original j).offset z+P.samplingRadius • (nativeRadialAngularKey _ draw).val)=
      fz.directionAt (book:=book) (raw z) P.samplingRadius u:=by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  let field:=R.packet.original (labels j)
  have target:field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)=
      direction z:=equal.trans (congrArg (fun ξ:StrongDual ℝ Model=>α • ξ) freq)
  change ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-
    (field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)).comp Z‖≤_ at bound
  rwa [target] at bound

#print axioms OriginalRadialRoomTrace.address_frequency_on_window

/-- The radial product purchase keeps the basis of the original signed pencil. -/
theorem OriginalRadialRoomTrace.basis_eq
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) : R.packet.basis=eb := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,_,_,fields⟩:=trace
  obtain ⟨_,_,_,whole,_⟩:=fields ⟨0,P.positiveCount⟩
  exact whole.2.1.trans menu.basis_eq

#print axioms OriginalRadialRoomTrace.basis_eq

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- For each registered physical sheet choose its live book address once. The
change of variables carries the actual sheet law, and the same transformed draw
gives the frequency tested at every reference in its original room. -/
theorem OriginalRadialRoomTrace.live_sheet_at_reference
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count) :
    ∃ frozen live:book.Address i true,
      let field:=fun z=>frozen_mean_jet R.normal (frozen.mark,frozen.action) z
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      ∃take:nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)≃ᵐnativeRadialBody K,
        MeasurePreserving take (R.packet.sheetLaw j) (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
        ∀z∈R.packet.window,
          Surjective (field z).2.1 ∧ _root_.dist (field z) ((live.mark,live.action),live.nominalJetPair book)<r ∧
          let frequency:=fun θ=>
            let t:=nativeRadialSourceSplit _ (take θ).val
            (1+a*(t.2+1/2)) • live.directionAt (book:=book) (field z) a t.1
          Measurable frequency ∧
          ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ)
            (v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→
            (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J v Z fee)→
            ∀c∈R.active,∀C Z:Model→L[ℝ]Model,
              ‖(((R.dividedGaussian part reg cc supplied order).menu j).mark θ (d,c)).frequency.comp C-
                (frequency (R.packet.key j θ)).comp Z‖≤
                (fee/(v:ℝ)*_root_.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,labels,normal,window,registered,fields⟩:=
    trace.address_frequency_on_window (anchors:=anchors)
  subst N
  obtain ⟨j,rfl⟩:=labels.surjective j
  let label:anchors.Label i true:=(menu.index j).val
  let frozen:=anchors.frozen label
  obtain ⟨observer,member,convertAngle,angleLaw,matched⟩:=
    menu.registered_radial_sheet anchors hx stamp kernel frames registered j
  let live:=anchors.matched label observer member
  obtain ⟨read,readLaw,compares⟩:=fields j
  let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
  let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
  let take:=read.symm.trans convertAngle
  have reverse:MeasurePreserving read.symm (R.packet.sheetLaw (labels j))
      (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
        (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))):=by
    refine ⟨read.symm.measurable,?_⟩
    rw [←readLaw.map_eq,Measure.map_map read.symm.measurable read.measurable,
      show (read.symm:_→_) ∘ read=id from funext read.symm_apply_apply,Measure.map_id]
  refine ⟨frozen,live,take,angleLaw.comp reverse,?_⟩
  intro z hz
  let raw:=frozen_mean_jet R.normal (frozen.mark,frozen.action) z
  have hzP:z∈P.window:=window ▸ hz
  have fit:=matched z hzP
  refine ⟨fit.1,fit.2.1,?_⟩
  intro frequency
  have smoothDir:ContinuousOn (live.directionAt (book:=book) raw a) K:=
    registered_address_continuous live raw fit.1 fit.2.1 a
      ⟨menu.radius ▸ P.radius_pos.le,menu.scale_le⟩
  have angular:Measurable (fun t:nativeRadialBody K=>
      live.directionAt (book:=book) raw a (nativeRadialSourceSplit _ t.val).1):=
    (continuousOn_iff_continuous_restrict.mp smoothDir).measurable.comp
      (nativeRadialAngularKey_continuous K).measurable
  have radial:Continuous (fun t:nativeRadialBody K=>
      1+a*((nativeRadialSourceSplit _ t.val).2+1/2)):=
    continuous_const.add (continuous_const.mul
      ((continuous_snd.comp ((nativeRadialSourceSplit _).continuous.comp continuous_subtype_val)).add continuous_const))
  refine ⟨(radial.measurable.smul angular).comp take.measurable,?_⟩
  intro part reg cc supplied order θ d v J first rate value fee values joint c active C Z
  let draw:=read.symm (R.packet.key (labels j) θ)
  let shift:=menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ draw).val
  have eqn:=fit.2.2 draw
  have same:frequency (R.packet.key (labels j) θ)=
      (1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)) •
        frozen.directionAt (book:=book) raw P.samplingRadius shift:=by
    change (1+a*((nativeRadialSourceSplit _ (convertAngle draw).val).2+1/2)) •
      live.directionAt (book:=book) raw a (nativeRadialSourceSplit _ (convertAngle draw).val).1=_
    rw [←menu.radius,eqn.1,eqn.2]
  rw [same]
  exact compares part reg cc supplied order θ d v J first rate value fee values active hz joint C Z

#print axioms OriginalRadialRoomTrace.live_sheet_at_reference

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The addresses and law map for one physical letter. They stay fixed as the
reference, the other letters and the interference covector vary. -/
structure OriginalRadialSheetReading
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm) (j:Fin R.packet.count) where
  frozen : book.Address i true
  live : book.Address i true
  take : nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)≃ᵐnativeRadialBody
    (bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book)))
  law : MeasurePreserving take (R.packet.sheetLaw j)
    (compactMaterialHaar _ (nativeRadialLaw (laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book)))))
  reference :
    let field:=fun z=>frozen_mean_jet R.normal (frozen.mark,frozen.action) z
    ∀z∈R.packet.window,
      Surjective (field z).2.1 ∧ _root_.dist (field z) ((live.mark,live.action),live.nominalJetPair book)<r ∧
      let frequency:=fun θ=>
        let t:=nativeRadialSourceSplit _ (take θ).val
        (1+a*(t.2+1/2)) • live.directionAt (book:=book) (field z) a t.1
      Measurable frequency ∧
      ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ)
        (v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
        R.packet.PolynomialGaussianBounds a rate value→
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J v Z fee)→
        ∀c∈R.active,∀C Z:Model→L[ℝ]Model,
          ‖(((R.dividedGaussian part reg cc supplied order).menu j).mark θ (d,c)).frequency.comp C-
        (frequency (R.packet.key j θ)).comp Z‖≤
        (fee/(v:ℝ)*_root_.dist c z)*‖C‖+value*‖C-Z‖

noncomputable def OriginalRadialRoomTrace.registered_sheet
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count) :
    OriginalRadialSheetReading (book:=book) R j :=
  let proof:=trace.live_sheet_at_reference (anchors:=anchors) j
  let lhs:=proof.choose_spec
  let rhs:=lhs.choose_spec
  ⟨proof.choose,lhs.choose,rhs.choose,rhs.choose_spec.1,rhs.choose_spec.2⟩

/-- Transfer an event on a pair of independent sheets, including an event for
which only its outer measure has been estimated. -/
private theorem measured_radial_pair_preimage
    {X₁ Y₁ X₂ Y₂:Type*} [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (e₁:X₁≃ᵐY₁) (e₂:X₂≃ᵐY₂) {μ₁:Measure X₁} {μ₂:Measure X₂} {ν₁:Measure Y₁} {ν₂:Measure Y₂}
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    (p₁:MeasurePreserving e₁ μ₁ ν₁) (p₂:MeasurePreserving e₂ μ₂ ν₂) (event:Set (Y₁×Y₂)) :
    (μ₁.prod μ₂).real ((e₁.prodCongr e₂) ⁻¹' event)=(ν₁.prod ν₂).real event := by
  have eqn:(μ₁.prod μ₂).map (e₁.prodCongr e₂)=ν₁.prod ν₂:=(p₁.prod p₂).map_eq
  rw [measureReal_def,measureReal_def,←eqn,(e₁.prodCongr e₂).map_apply]

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Price the mixed determinant on the two actual sheet laws of any two
purchased rooms. Each trace fixes the same address and measure-preserving
reading that it uses to compare its Gaussian mark at the reference. -/
theorem OriginalTerminalTemplates.registered_room_pair_cost
    (windows:∀i side room,(book.template i side room).QuadraticWindows)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ i₂:«ι»} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (laws i₁))
          (nativeRadialBodies (bodies i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (laws i₂))
          (nativeRadialBodies (bodies i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=anchors) j
      let B₂:=tr₂.registered_sheet (anchors:=anchors) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤inverseBound→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let α:=fun v:ℝ=>1+radius*(v+1/2)
        ((R₁.packet.sheetLaw j).prod (R₂.packet.sheetLaw k)).real {u |
          let u₁:=nativeRadialSourceSplit _ (A.take u.1).val
          let u₂:=nativeRadialSourceSplit _ (B₂.take u.2).val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α u₁.2*c₁) • A.live.directionAt (book:=book) raw₁ radius u₁.1+
              (α u₂.2*c₂) • L (B₂.live.directionAt (book:=book) raw₂ radius u₂.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  classical
  intro Idx templ
  obtain ⟨ε,hε,m,dᵥ,hm,hd,he,β,basis,menu⟩:=book.registered_mixed_sheet_cost windows haar compact rp spatial
  refine ⟨ε,hε,m,dᵥ,hm,hd,he,β,basis,?_⟩
  intro inverseBound gain positive nonnegative
  obtain ⟨fee,hfee,prices⟩:=menu inverseBound gain positive nonnegative
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp one small radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL shift c₁ c₂ ρ₀ hρ ha hb raw₁ raw₂ idx rows α
  have fit₁:=A.reference z₁ h₁
  have fit₂:=B₂.reference z₂ h₂
  have paid:=prices i₁ i₂ true true A.live B₂.live L hL raw₁ raw₂ fit₁.1 fit₂.1
    fit₁.2.1 fit₂.2.1 stage par h hp one small shift c₁ c₂ ρ₀ hρ ha hb
  let K₁:=bodies i₁ (A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let K₂:=bodies i₂ (B₂.live.haarSheet (registry:=book)) (B₂.live.haarArity (registry:=book))
  let μ₁:=laws i₁ (A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let μ₂:=laws i₂ (B₂.live.haarSheet (registry:=book)) (B₂.live.haarArity (registry:=book))
  letI:μ₁.IsAddHaarMeasure:=haar _ _ _
  letI:μ₂.IsAddHaarMeasure:=haar _ _ _
  letI:(nativeRadialLaw μ₁).IsAddHaarMeasure:=nativeRadialLaw_haar μ₁
  letI:(nativeRadialLaw μ₂).IsAddHaarMeasure:=nativeRadialLaw_haar μ₂
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K₁) (nativeRadialLaw μ₁)):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K₂) (nativeRadialLaw μ₂)):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:(nativeRadialLaws (laws i₁) (R₁.packet.sheet j) (R₁.packet.arity j)).IsAddHaarMeasure:=R₁.haar j
  letI:(nativeRadialLaws (laws i₂) (R₂.packet.sheet k) (R₂.packet.arity k)).IsAddHaarMeasure:=R₂.haar k
  letI:IsFiniteMeasure (R₁.packet.sheetLaw j):=(compactMaterialHaar_spec _ _ (R₁.compact j)).1
  letI:IsFiniteMeasure (R₂.packet.sheetLaw k):=(compactMaterialHaar_spec _ _ (R₂.compact k)).1
  let bad:Set (nativeRadialBody K₁×nativeRadialBody K₂):={u |
    let u₁:=nativeRadialSourceSplit _ u.1.val
    let u₂:=nativeRadialSourceSplit _ u.2.val
    |(nativeRegisteredPencilMatrix j₀ (β idx) rows
      (shift+(α u₁.2*c₁) • A.live.directionAt (book:=book) raw₁ radius u₁.1+
        (α u₂.2*c₂) • L (B₂.live.directionAt (book:=book) raw₂ radius u₂.1))).det|≤gain*ρ₀^n*h^par.η}
  exact (measured_radial_pair_preimage A.take B₂.take A.law B₂.law bad).le.trans paid

#print axioms OriginalRadialRoomTrace.registered_sheet
#print axioms OriginalTerminalTemplates.registered_room_pair_cost

/-- Price the ordinary spectral event for the actual ratio returned by the
elected radial shader. The angular marginal and the ratio identity refer to
the same physical sheet and the same point in its purchased window. -/
theorem OriginalRadialRoomTrace.ordinary_sheet_price
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true)
    (haar:∀k l,(laws i k l).IsAddHaarMeasure) (compact:∀k l,IsCompact (bodies i k l))
    (j:Fin R.packet.count) (z:Model) (hz:z∈R.packet.window) (ε₀:ℝ) (hp:0≤ε₀) (one:ε₀≤1) :
    (R.packet.sheetLaw j).real (spectralFailure (R.packet.fieldRatio j z) ε₀)≤
      anchors.ordinaryRatioBudget*ε₀/a := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  obtain ⟨W⟩:=receipt.1
  obtain ⟨j,rfl⟩:=labels.surjective j
  obtain ⟨read,_,marginal,same,_⟩:=fields j
  have hzP:z∈P.window:=window ▸ hz
  have atMetric:N.metric z=met:=by rw [←normal,R.metric_eq]
  let B:=spectralFailure (P.fieldRatio j z) ε₀
  let μ:=P.sheetLaw j
  let ν:=R.packet.sheetLaw (labels j)
  let key:=(nativeRadialAngularKey _) ∘ read.symm
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ (compact _ _)).1
  letI:(nativeRadialLaws (laws i) (R.packet.sheet (labels j)) (R.packet.arity (labels j))).IsAddHaarMeasure:=R.haar _
  letI:IsFiniteMeasure ν:=(compactMaterialHaar_spec _ _ (R.compact _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure
    anchors hx stamp kernel frames menu W haar compact z hzP j ε₀ hp one
  rw [←menu.fieldRatio_eq anchors hx stamp kernel frames j z atMetric] at original
  have paid:μ.real B≤anchors.ordinaryRatioBudget*ε₀/P.samplingRadius:=by
    have upper:=ENNReal.toReal_mono ENNReal.ofReal_ne_top original
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg
      (zero_le_one.trans anchors.ordinaryRatioBudget_spec.1) hp) P.radius_pos.le)] at upper
    exact upper
  have actual:spectralFailure (R.packet.fieldRatio (labels j) z) ε₀=key ⁻¹' B:=by
    rw [funext (same.1 z hzP)]
    rfl
  have hull:ν.real (key ⁻¹' toMeasurable μ B)=μ.real B:=by
    rw [measureReal_def,←Measure.map_apply marginal.measurable (measurableSet_toMeasurable μ B),
      marginal.map_eq,measure_toMeasurable,measureReal_def]
  rw [actual,←menu.radius]
  exact (measureReal_mono (Set.preimage_mono (f:=key) (subset_toMeasurable μ B))).trans (hull.le.trans paid)

/-- Projection of the actual cubature point to a named radial sheet. The
complementary coordinates contribute exactly their original product mass. -/
theorem material_radial_moment_event_price {m:ℕ} {H:Type*} (sheet:Fin m→H)
    (actual arity:Fin m→ℕ) (shape:actual=fun j=>arity j+1) (j:Fin m) :
    let body:=nativeRadialBodies (fun (_:H) k=>nativeSamplingUnitBall k)
    let law:=nativeRadialLaws (fun (_:H) k=>(volume:Measure (NativeMarkSource 96 k)))
    let key:=materialSheetKey actual (fun l=>body (sheet l) (actual l)) j ∘ radialMomentCommonRead sheet actual arity shape
    ∀event:Set (body (sheet j) (actual j)),
      (radialMomentHaar arity).real (key ⁻¹' event)≤
        (radialOtherSheetMass arity j).toReal*(compactMaterialHaar (body (sheet j) (actual j)) (law (sheet j) (actual j))).real event := by
  subst actual
  intro body law key event
  let K:=nativeRadialBody (nativeSamplingUnitBall (arity j))
  let μ:=compactMaterialHaar K (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity j))))
  letI: (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity j)))).IsAddHaarMeasure:=
    nativeRadialLaw_haar volume
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ (nativeRadialBody_compact (nativeSamplingUnitBall_compact _))).1
  exact radialMomentSheet_event_price arity j μ id (MeasurePreserving.id μ) event

/-- The probability estimate on two realized sheets transfers to the product
of their full moment laws before the two cubature nodes are drawn. -/
theorem material_radial_moment_pair_price {m n₁:ℕ} {H H₁:Type*}
    (sheet:Fin m→H) (other:Fin n₁→H₁) (actual arity:Fin m→ℕ) (actual₁ arity₁:Fin n₁→ℕ)
    (shape:actual=fun j=>arity j+1) (shape₁:actual₁=fun j=>arity₁ j+1) (j:Fin m) (k:Fin n₁) :
    let body:=nativeRadialBodies (fun (_:H) a=>nativeSamplingUnitBall a)
    let body₁:=nativeRadialBodies (fun (_:H₁) a=>nativeSamplingUnitBall a)
    let law:=nativeRadialLaws (fun (_:H) a=>(volume:Measure (NativeMarkSource 96 a)))
    let law₁:=nativeRadialLaws (fun (_:H₁) a=>(volume:Measure (NativeMarkSource 96 a)))
    let μ:=compactMaterialHaar (body (sheet j) (actual j)) (law (sheet j) (actual j))
    let ν:=compactMaterialHaar (body₁ (other k) (actual₁ k)) (law₁ (other k) (actual₁ k))
    let key:=materialSheetKey actual (fun l=>body (sheet l) (actual l)) j ∘ radialMomentCommonRead sheet actual arity shape
    let key₁:=materialSheetKey actual₁ (fun l=>body₁ (other l) (actual₁ l)) k ∘ radialMomentCommonRead other actual₁ arity₁ shape₁
    ∀event:Set (body (sheet j) (actual j)×body₁ (other k) (actual₁ k)),
      ((radialMomentHaar arity).prod (radialMomentHaar arity₁)).real ((Prod.map key key₁) ⁻¹' event)≤
        ((radialOtherSheetMass arity j).toReal*(radialOtherSheetMass arity₁ k).toReal)*(μ.prod ν).real event := by
  subst actual
  subst actual₁
  intro body body₁ law law₁ μ ν key key₁ event
  exact radialMomentSheet_pair_price arity arity₁ j k event

#print axioms OriginalRadialRoomTrace.ordinary_sheet_price
#print axioms material_radial_moment_event_price
#print axioms material_radial_moment_pair_price

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The exact two-dimensional right kernel at every sampled angular coordinate
comes from the inverse chart of the selected cell throughout its guard. -/
theorem OriginalRadialRoomTrace.sheet_kernel_dimension
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count)
    (z:Model) (hz:z∈R.packet.window)
    (t:nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)) :
    let fresh:=R.packet.original j
    let p:=(z,fresh.offset z+R.packet.samplingRadius • t.val)
    finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row z) (fresh.frequency p)).ker=2 := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  subst N
  obtain ⟨j,rfl⟩:=labels.surjective j
  intro fresh p
  obtain ⟨read,_,_,whole,_⟩:=fields j
  obtain ⟨observer,member,toLive,_,matched⟩:=
    menu.registered_radial_sheet anchors hx stamp kernel frames receipt.2.1 j
  let l:anchors.Label i true:=(menu.index j).val
  let frozen:=anchors.frozen l
  let live:=anchors.matched l observer member
  let raw:=frozen_mean_jet R.normal (frozen.mark,frozen.action) z
  let draw:=read.symm t
  let source:=(nativeRadialAngularKey _ draw).val
  let key:=nativeRadialAngularKey _ (toLive draw)
  let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
  let ξ:=live.directionAt (book:=book) raw P.samplingRadius key.val
  have hzP:z∈P.window:=window ▸ hz
  have fit:=matched z hzP
  have ray:α≠0:=by
    have low:=draw.property.2.1
    have nonneg:0≤(nativeRadialSourceSplit _ draw.val).2+1/2:=by linarith
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.radius_pos.le nonneg)).ne'
  obtain ⟨_,_,_,works,guard⟩:=live.gaussian_guard_domain book
  have center:=works raw ⟨fit.1,fit.2.1⟩
  have radius:P.samplingRadius∈Icc 0 r:=⟨P.radius_pos.le,menu.radius.le.trans menu.scale_le⟩
  have inside:=guard raw ⟨fit.1,fit.2.1⟩ P.samplingRadius radius key.val key.property
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,inverse,_⟩:=center.2
  have chart:=inverse _ inside
  have dimension:finrank ℝ (mixedStressPencil j₀ (R.normal.row z) ξ).ker=2:=
    ((chart.2.2 _ chart.1).mpr rfl).1
  let old:=P.original j
  have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j z
    (show R.normal.metric z=met by rw [R.metric_eq]) P.samplingRadius source 0
  have value:old.frequency (z,old.offset z+P.samplingRadius • source)=
      frozen.directionAt (book:=book) raw P.samplingRadius
        (menu.sourceAngle anchors hx stamp kernel frames j source):=by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  have equal:fresh.frequency p=α • ξ:=(whole.2.2 z hzP t).trans
    (congrArg (fun v:StrongDual ℝ Model=>α • v) (value.trans (fit.2.2 draw).2.symm))
  have ker:(mixedStressPencil j₀ (R.normal.row z) (α • ξ)).ker=
      (mixedStressPencil j₀ (R.normal.row z) ξ).ker:=by
    ext u
    change mixedStressPencil j₀ (R.normal.row z) (α • ξ) u=0 ↔ mixedStressPencil j₀ (R.normal.row z) ξ u=0
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_zero,ray,false_or]
  rw [R.tensor_eq,equal,ker,dimension]

#print axioms OriginalRadialRoomTrace.sheet_kernel_dimension

section OriginalMomentWordPrices

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 Metric MeasureTheory

local notation "momentCore" idx =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun a x=>(fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_:momentCore idx) k=>(volume:Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_:momentCore idx) k=>nativeSamplingUnitBall k)

variable {cbk:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb (fun i=>ordinaryLaw i) (fun i=>ordinaryBody i) r}
    (bank:cbk.Anchors δ₁ δpos δsmall)

/-- Both surviving letters are read on the full, independent site moment laws. Their
integer coefficients retain the ratio of the two actual band wavelengths. -/
theorem OriginalTerminalTemplates.Anchors.registered_moment_word_cost
    (windows:∀i side room,(cbk.template i side room).QuadraticWindows)
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:cbk.rooms i side,(cbk.template i side room).centers
    let templ:=fun u:Idx=>cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ i₂:«ι»} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Key:Type*} [DecidableEq Key] (word:Key→₀ℤ) (fine:Key→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • L (B₂.live.directionAt (book:=cbk) raw₂ radius u.1)
        ∀shift:StrongDual ℝ Model,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(nativeRegisteredPencilMatrix j₀ (β idx) rows
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,hε,m₀,d₀,hm,hd,he,β₀,basis,menu⟩:=
    OriginalTerminalTemplates.registered_room_pair_cost (book:=cbk) (anchors:=bank)
      windows (fun _ _ _=>inferInstance) (fun _ _ _=>nativeSamplingUnitBall_compact _) rp spatial
  refine ⟨ε₀,hε,m₀,d₀,hm,hd,he,β₀,basis,?_⟩
  intro inverseBound gain nonneg gainNonnegative
  obtain ⟨fee,hfee,applyPrice⟩:=menu inverseBound gain nonneg gainNonnegative
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp one thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL arity₁ arity₂ shape₁ shape₂ Key inst word fine mass a ha b hb _different
    fast wave coeff raw₁ raw₂ idx rows angle₁ angle₂ f₁ f₂ shift
  let ρ₀:=h^(2*par.β)
  have magnitudes:=quartic_fastest_coefficients (e:=blockExponent stage) word fine hp one par.beta_pos.le mass
  have paid:=applyPrice stage par h hp one thin R₁ R₂ tr₁ tr₂ j k z₁ h₁ z₂ h₂ L hL
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (magnitudes a ha).1 (magnitudes b hb).1
  let event:Set ((nativeRadialBodies (ordinaryBody i₁) (R₁.packet.sheet j) (R₁.packet.arity j))×
      (nativeRadialBodies (ordinaryBody i₂) (R₂.packet.sheet k) (R₂.packet.arity k))):={u |
    let u₁:=nativeRadialSourceSplit _ (A.take u.1).val
    let u₂:=nativeRadialSourceSplit _ (B₂.take u.2).val
    |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
      (shift+((1+radius*(u₁.2+1/2))*coeff a) • A.live.directionAt (book:=cbk) raw₁ radius u₁.1+
        ((1+radius*(u₂.2+1/2))*coeff b) • L (B₂.live.directionAt (book:=cbk) raw₂ radius u₂.1))).det|≤
      gain*ρ₀^n*h^par.η}
  have proj:=material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have power:gain*ρ₀^n*h^par.η=gain*h^par.detLoss:=by
    dsimp only [ρ₀,PhysicalFeedbackParameters.detLoss]
    rw [←Real.rpow_mul_natCast hp.le,mul_assoc,←Real.rpow_add hp]
    congr 2 <;> ring
  let key₁:=R₁.packet.key j ∘ angle₁
  let key₂:=R₂.packet.key k ∘ angle₂
  have same:{x:radialMomentBody arity₁×radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
        (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss}=
      Prod.map key₁ key₂ ⁻¹' event:=by
    ext x
    simp only [event,Set.mem_preimage,Set.mem_setOf_eq,Prod.map_apply,f₁,f₂,smul_smul,
      mul_comm (coeff a),mul_comm (coeff b),power,key₁,key₂,Function.comp_apply]
  rw [same]
  exact proj.trans (mul_le_mul_of_nonneg_left paid
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))


/-- The one-letter price on the actual full site law uses the ordinary
ratio in this room and the mass of every other sheet in that site. -/
theorem OriginalRadialRoomTrace.ordinary_moment_word_cost
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h) (one:h≤1) (rp:0<r)
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) (r*h^par.β) xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) bank R true) (j:Fin R.packet.count)
    (arity:Fin R.packet.count→ℕ) (shape:R.packet.arity=fun j=>arity j+1) (z:Model) (hz:z∈R.packet.window) :
    let key:=R.packet.key j ∘ radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
    (radialMomentHaar arity).real (spectralFailure (R.packet.fieldRatio j z ∘ key) (h^par.η))≤
      ((radialOtherSheetMass arity j).toReal*(bank.ordinaryRatioBudget/r))*h^(par.η-par.β) := by
  intro key
  let bad:=spectralFailure (R.packet.fieldRatio j z) (h^par.η)
  have localCost:=trace.ordinary_sheet_price (anchors:=bank) (fun _ _=>inferInstance)
    (fun _ l=>nativeSamplingUnitBall_compact l) j z hz (h^par.η) (Real.rpow_nonneg hp.le _)
    (Real.rpow_le_one hp.le one par.eta_pos.le)
  have projected:=material_radial_moment_event_price R.packet.sheet R.packet.arity arity shape j bad
  have reading:spectralFailure (R.packet.fieldRatio j z ∘ key) (h^par.η)=key ⁻¹' bad:=by
    ext θ
    rfl
  rw [reading]
  refine projected.trans ((mul_le_mul_of_nonneg_left localCost ENNReal.toReal_nonneg).trans_eq ?_)
  rw [Real.rpow_sub hp]
  ring

/-- The sublevel inventory buys the feedback parameters at the same stage as the
physical word. Both spatial meshes then satisfy the rounded dependency bound,
with the two actual stratum-mass denominators. -/
theorem calibrated_quartic_cluster_entry {codim₁:ℕ} {JIdx F₁:Type*}
    [Fintype JIdx] [DecidableEq JIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual:Basis JIdx ℝ (StrongDual ℝ Model)) (normal:Basis JIdx ℝ F₁)
    (geo:MixedPriceGeometry atlas) (stage grade:ℕ) (rates:Fin 3→MixedInverseRates)
    (costs:NativeGridSeedCosts) (dᵥ:ℕ) (exponent:{v:ℝ//0<v}) (ε₀:ℝ) (thin:0<ε₀)
    (roomCap sheets slots:ℕ) (span ordinary mixed reserve:ℝ≥0) (positive:0<reserve) :
    let dim:=fun _:Unit=>dᵥ
    let power:=fun _:Unit=>exponent
    let start:=calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade 1 1 dim power 1 1 1 1
    let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) j₀ dual normal atlas geo stage grade rates start
    (∀N nodes:ℕ,∀ mass intensity shape frequency:ℝ≥0,
      let actual:=calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade N nodes dim power
        mass intensity shape frequency
      pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) j₀ dual normal atlas geo stage grade rates actual=par) ∧
    ∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry →
      let e:=blockExponent stage
      let halo:=(span:ℝ)*h^(e/2-par.β)
      let w:=33*h^(e/2-e/640)/128
      let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
      let step:=fun t=>Real.sqrt (h^(x t))*h^par.β
      let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
      let one:=(ordinary:ℝ)*h^(par.η-par.β)
      let two:=(mixed:ℝ)*h^((exponent:ℝ)*par.η-2*(dᵥ:ℝ)*par.β)
      h^(par.η/2)<ε₀ ∧ 0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧
        Real.exp 1*(one/(reserve:ℝ)+two/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 := by
  intro dim power start par
  have calibrated:=original_calibrated_spatial_moment_window (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
    j₀ dual normal atlas geo stage grade rates costs 1 1 dim power 1 1 1 1
  have gap:=calibrated.2.2.2.2 ()
  obtain ⟨cluster,pos,unit,buy⟩:=exists_quartic_cluster_sampling_entry par exponent dᵥ roomCap sheets slots
    span (ordinary/reserve) (mixed/reserve^2) gap
  obtain ⟨tube,good,_,atTube⟩:=exists_registered_cluster_transfer_entry par 0 0 1 ε₀
    le_rfl le_rfl zero_lt_one thin
  refine ⟨?_,min cluster tube,lt_min pos good,(min_le_left _ _).trans unit,?_⟩
  · intro N nodes mass intensity shape frequency actual
    exact original_calibrated_spatial_moment_grid_parameters (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
      j₀ dual normal atlas geo stage grade rates costs costs dim power (fun _=>rfl)
      N nodes 1 1 mass intensity shape frequency 1 1 1 1
  · intro h hp bounded e halo w x step cap one two
    obtain ⟨nonneg,width,stepPos,ok⟩:=buy h hp (bounded.trans (min_le_left _ _))
    refine ⟨(atTube h hp (bounded.trans (min_le_right _ _))).1,nonneg,width,stepPos,?_⟩
    convert ok using 2 <;> dsimp only [one,two] <;> push_cast <;> ring

#print axioms OriginalTerminalTemplates.Anchors.registered_moment_word_cost
#print axioms OriginalRadialRoomTrace.ordinary_moment_word_cost
#print axioms calibrated_quartic_cluster_entry

end OriginalMomentWordPrices


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Compare one actual registered Gaussian phase with the ordinary sheet at
the first lattice point. Both sides use the same draw, radial factor and
sheet law as the determinant estimate. The early coefficient multiplies
the same two-center displacement used by the lattice entry. -/
theorem OriginalRadialRoomTrace.charged_reference_frequency
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {a:ℝ}
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met
      (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) a xm}
    (E₀:ReachedGaussianPartition R)
    (o:«ι») (z:Model) (seen:z∈site.obs o) (i j:↥E₀.labels) (slot:Fin (R j.val).packet.count)
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors (R j.val) true)
    {c₁ c₂:Model} (w:{s:ℝ//0<s}) (small:(w:ℝ)≤1) {t₁ t₂ cut₁ cut₂ δ A:ℝ}
    (first:ChargedLatticeLetterAt site (own i.val) (R i.val).center c₁ (w:ℝ) t₁ cut₁
      ((site.chart o).symm z))
    (second:ChargedLatticeLetterAt site (own j.val) (R j.val).center c₂ (w:ℝ) t₂ cut₂
      ((site.chart o).symm z))
    (center₁:c₁∈Metric.closedBall (R i.val).center (E₀.width i.val))
    (center₂:c₂∈Metric.closedBall (R j.val).center (E₀.width j.val))
    (wide:∀k:↥E₀.labels,8*(w:ℝ)≤E₀.width k.val) (step:t₁≤4*(w:ℝ))
    (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*(w:ℝ)) :
    let B:=chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let sheet:=trace.registered_sheet (anchors:=anchors) slot
    let ob:=site.chart o
    let e₁:=site.chart (own i.val)
    let e₂:=site.chart (own j.val)
    let ref:=e₂ (e₁.symm c₁)
    let raw:=frozen_mean_jet (R j.val).normal (sheet.frozen.mark,sheet.frozen.action) ref
    let C:=fderiv ℝ ((e₂:M→Model) ∘ (ob.symm:Model→M)) z
    let Z:=(fderiv ℝ ((e₂:M→Model) ∘ (e₁.symm:Model→M)) c₁).comp
      (fderiv ℝ ((e₁:M→Model) ∘ (ob.symm:Model→M)) z)
    ∀part reg cc supplied order (θ:(R j.val).packet.commonBody) (d:ℝ) (J:ℕ),1≤J→
    ∀rate value fee:ℝ,0≤fee→0≤value→(R j.val).packet.PolynomialGaussianBounds a rate value→
      (∀S⊆(R j.val).packet.window,(R j.val).packet.JointCoefficientPrice J w S fee)→
      let t:=nativeRadialSourceSplit _ (sheet.take ((R j.val).packet.key slot θ)).val
      let ξ:StrongDual ℝ Model:=(1+a*(t.2+1/2)) • sheet.live.directionAt (book:=book) raw a t.1
      let η:=((((R j.val).dividedGaussian part reg cc supplied order).menu slot).mark θ (d,c₂)).frequency
      ‖η.comp C-ξ.comp Z‖≤(fee*B+value*B^3)*((A*(t₁+cut₁)+t₂+cut₂)/(w:ℝ)) := by
  intro B sheet ob e₁ e₂ ref raw C Z part reg cc supplied order θ d J firstOrder rate value fee
    feeNN valueNN values joint t ξ η
  have Ann:0≤A:=zero_le_one.trans hA
  obtain ⟨_,_,_,inWindow,_,travel⟩:=
    E₀.charged_lattice_reference_window R first second Ann compare collar fit (wide j)
  have active:=((E₀.buffer j.val).2 center₂).1
  obtain ⟨bpos,bound,drift,_⟩:=
    E₀.charged_reference_jacobians R o z seen i j first second center₁ wide step Ann compare collar fit
  have applyLaw:‖η.comp C-ξ.comp Z‖≤(fee/(w:ℝ)*_root_.dist c₂ ref)*‖C‖+value*‖C-Z‖:=
    (sheet.reference ref inWindow).2.2.2 part reg cc supplied order θ d w J firstOrder
      rate value fee values joint c₂ active C Z
  let length:=A*(t₁+cut₁)+t₂+cut₂
  have stepNN:0≤t₁+cut₁:=dist_nonneg.trans first.toLattice
  have otherNN:0≤t₂+cut₂:=dist_nonneg.trans second.toLattice
  have lengthLeg:t₁+cut₁≤length:=by
    have firstLe:=le_mul_of_one_le_left stepNN hA
    dsimp only [length]
    linarith only [firstLe,otherNN]
  have stepRatio:t₁+cut₁≤length/(w:ℝ):=(le_div_iff₀ w.property).mpr
    ((mul_le_of_le_one_right stepNN small).trans lengthLeg)
  have bnn:0≤B:=zero_le_one.trans bpos
  have moved:_root_.dist c₂ ref≤length:=by rw [dist_comm]; exact travel
  have term₁:(fee/(w:ℝ)*_root_.dist c₂ ref)*‖C‖≤(fee*B)*(length/(w:ℝ)):=by
    calc
      _≤(fee/(w:ℝ)*length)*B:=mul_le_mul
        (mul_le_mul_of_nonneg_left moved (div_nonneg feeNN w.property.le)) bound (norm_nonneg _)
        (mul_nonneg (div_nonneg feeNN w.property.le) (stepNN.trans lengthLeg))
      _=_:=by ring
  have term₂:value*‖C-Z‖≤(value*B^3)*(length/(w:ℝ)):=by
    calc
      _≤value*(B^3*(length/(w:ℝ))):=mul_le_mul_of_nonneg_left
        (drift.trans (mul_le_mul_of_nonneg_left stepRatio (pow_nonneg bnn _))) valueNN
      _=_:=by ring
  exact applyLaw.trans ((add_le_add term₁ term₂).trans_eq (add_mul _ _ _).symm)

#print axioms OriginalRadialRoomTrace.charged_reference_frequency


/-- Read the angular dimensions of this elected radial room and use its original layout
to produce moment strata on the augmented coordinates. -/
theorem OriginalRadialRoomTrace.moment_strata
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R)
    (degree slots:ℕ) (reserve velocity:ℝ)
    (count:R.packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true))
    (layouts:∀c≤∑o:«ι»,Fintype.card (anchors.Label o true),∀arity:Fin c→ℕ,
      (∀j,arity j≤anchors.momentArityBound)→RadialMomentStrata arity degree slots reserve ∧
      Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) :
    ∃oldArity:Fin R.packet.count→ℕ,(∀j,R.packet.arity j=oldArity j+1) ∧
      RadialMomentStrata oldArity degree slots reserve ∧
      Real.sqrt ((radialMomentHaar oldArity).real univ)*Real.sqrt slots≤velocity := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,shape,_⟩:=trace
  let old:=fun j=>P.arity (labels.symm j)
  refine ⟨old,?_,layouts _ count old (fun j=>menu.arity_le anchors hx stamp kernel frame (labels.symm j))⟩
  intro j
  simpa only [old,labels.apply_symm_apply] using (shape (labels.symm j)).1

private theorem radial_estimate_of_rows {keepRows : Bool} {estimate rows : Prop}
    (paid : MaterialEstimateWithRows keepRows estimate rows) : estimate := by
  cases keepRows
  · exact paid
  · exact paid.1

private theorem radial_rows_at_purchase {keepRows : Bool} {estimate rows : Prop}
    (paid : MaterialEstimateWithRows keepRows estimate rows) (kept : keepRows=true) : rows := by
  subst keepRows
  exact paid.2

private theorem radial_estimate_keep_rows {estimate rows : Prop} (keepRows : Bool)
    (paid : estimate) (price : keepRows=true → rows) : MaterialEstimateWithRows keepRows estimate rows := by
  cases keepRows
  · exact paid
  · exact ⟨paid,price rfl⟩

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithRowPrices
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→match positiveCost with
        | none => caps k≤ceiling k
        | some pay => caps k≤ceiling k ∧ ∀h:ℝ,0<h→h≤finiteExitCap atlas blocks caps guard hg k→
            pay k (slow k) (jointCost k) (ceiling k) h) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        (∀xm:M,MaterialEstimateWithRows keepRows (OriginalRadialRoomTrace (δ₁:=δ₁) anchors (R xm) keepRows)
          (PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithOrders
    (grades:PaidMaterialGrades n) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→match positiveCost with
        | none => caps k≤ceiling k
        | some pay => caps k≤ceiling k ∧ ∀h:ℝ,0<h→h≤finiteExitCap atlas blocks caps guard hg k→
            pay k (slow k) (jointCost k) (ceiling k) h) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) anchors (R xm)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStagesWithOrders
    (grades:PaidMaterialGrades n)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ) (keepInitial:Bool:=false) : Prop :=
  quote.DensityStagesAtAngularRadiusWithOrders (grades:=grades) (angularAt:=fun _ _=>r)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt keepInitial false

/-- The two observer errors for the actual positive positions on one correction history.
The sampled diagonal and the placed strain use the same finite partition and physical width. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryStages
    (angularAt:ℕ→ℝ→ℝ) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (tolerance:ℕ→ℝ) : Prop :=
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound) ∧
          OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) (R xm)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          let step:{v:ℝ//0<v}:=⟨d*state.amplitude^par.β,
            mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
              (Real.rpow_pos_of_pos state.positive _)⟩
          let prim:=fun i=>E₀.chargedGridPrimary R order p scalar par band i d step
          (∃atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
            (∀i,(∀j,0<Real.sqrt ((atoms i).weight j)) ∧
              (∑j,(Real.sqrt ((atoms i).weight j))^2=(G i).law₀.real univ)) ∧
            ∀o:«ι»,let ob:=site.chart o
            let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
            let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
            let leading:=chartTensorField ob site.demand.val-chartTensorField ob
              (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
            ∀z∈site.obs o,∀k≤N,∀u v:Model,
              Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                ((2*tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
              Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) ∧
          E₀.SitewisePrimaryReturn R order p N scalar par band state.amplitude d step
            (tolerance stage*state.amplitude^(9/8:ℝ)) (2*tolerance stage*state.amplitude^(9/8:ℝ))
            (tolerance stage*state.amplitude^(9/8:ℝ))


/-- Spend the pre-request first-band quote and refine the positive reference
budgets once for the measured continuous primary. Every original window,
source jet and solved density remains attached to the same partition. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.priced_primary_stages_at_angular_radius
    (angularAt:ℕ→ℝ→ℝ) (keepLayout useGrid:Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (tolerance:ℕ→ℝ) (pos:∀k,0<tolerance k)
    (stages:quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (keepLayout:=keepLayout) (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).β)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let depth₀:=nativeGridFeedbackDepth n 0
    let p₀:=depth₀-520
    let N₀:=quarticFeedbackBase (blocks.block 1).grade depth₀ (0:Fin 2).castSucc
    (∀h:ℝ,0<h→h≤installedQuarticAmplitude atlas blocks request guard hg→∀x:ℝ,
      (x=blockExponent 0 ∨ x=blockExponent 0+2*(parAt 0).β)→
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      (if useGrid then quote.spatialSourcePrice geometry (parAt 0) p₀ N₀ quote.initialJointFee
          (quote.solvedSourceFees geometry) else quote.initialPositivePrimaryFee geometry (parAt 0) p₀ N₀)*(Real.sqrt (h^x)/w)^(p₀+1)≤
        tolerance 0*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w) →
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (if keepLayout then ∀xm:M,
          ((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound) ∧
          OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) (R xm)
        else ∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          if useGrid then
            let step:{v:ℝ//0<v}:=⟨d*state.amplitude^par.β,
              mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
                (Real.rpow_pos_of_pos state.positive _)⟩
            let prim:=fun i=>E₀.chargedGridPrimary R order p scalar par band i d step
            (∃atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
              (∀i,(∀j,0<Real.sqrt ((atoms i).weight j)) ∧
                (∑j,(Real.sqrt ((atoms i).weight j))^2=(G i).law₀.real univ)) ∧
              ∀o:«ι»,let ob:=site.chart o
              let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
              let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
              let leading:=chartTensorField ob site.demand.val-chartTensorField ob
                (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
              ∀z∈site.obs o,∀k≤N,∀u v:Model,
                Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                  ((2*tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
                Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                  ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) ∧
            E₀.SitewisePrimaryReturn R order p N scalar par band state.amplitude d step
              (tolerance stage*state.amplitude^(9/8:ℝ)) (2*tolerance stage*state.amplitude^(9/8:ℝ))
              (tolerance stage*state.amplitude^(9/8:ℝ))
          else
            ∀o:«ι»,let ob:=site.chart o
            let leading:=chartTensorField ob site.demand.val-chartTensorField ob
              (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
            let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
            ∀z∈site.obs o,∀k≤N,∀u v:Model,
              Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro grades lossAt depth₀ p₀ N₀ initial orders
  obtain ⟨slow,jointCost,first,chooseWindows⟩:=stages
  let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have same:costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧
      slow 0=quote.initialSlowFee:=first
  let count:=∑o:«ι»,Fintype.card (anchors.Label o true)
  let pAt:=fun k=>nativeGridFeedbackDepth n k-520
  let nAt:=fun k=>quarticFeedbackBase (blocks.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
  have rate:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  let continuousCost:=fun k=>physicalPositivePrimaryPairFee atlas geometry (pAt k) (nAt k) count (parAt k)
    anchors.productMassFee (jointCost k) quote.λ quote.gaussianValue rate (fun j=>(costs k j).2)
  let price:=fun k=>if useGrid then quote.spatialSourcePrice geometry (parAt k) (pAt k) (nAt k)
      (jointCost k) (costs k) else continuousCost k
  have one (k:ℕ):1≤price k:=by
    cases useGrid
    · exact le_max_left _ _
    · exact quote.one_le_spatialSourcePrice geometry (parAt k) (pAt k) (nAt k) (jointCost k) (costs k)
  have before:price 0=(if useGrid then quote.spatialSourcePrice geometry (parAt 0) p₀ N₀
      quote.initialJointFee (quote.solvedSourceFees geometry) else quote.initialPositivePrimaryFee geometry
      (parAt 0) p₀ N₀):=by
    cases useGrid
    · change physicalPositivePrimaryPairFee atlas geometry p₀ N₀ count (parAt 0) anchors.productMassFee
        (jointCost 0) quote.λ quote.gaussianValue rate (fun j=>(costs 0 j).2)=_
      rw [same.1,same.2.1] <;> rfl
    · change quote.spatialSourcePrice geometry (parAt 0) p₀ N₀ (jointCost 0) (costs 0)=_
      rw [same.1,same.2.1]
  choose tail tailPos tailOne spend using fun k=>
    exists_fixed_positive_primary_entry n k (parAt k) (price k) (tolerance k) (one k) (pos k)
  refine ⟨slow,jointCost,same,?_⟩
  intro ceiling ceilingPos
  obtain ⟨slot,belongs,windows⟩:=chooseWindows (fun k=>min (tail k) (ceiling k))
    (fun k=>lt_min (tailPos k) (ceilingPos k))
  refine ⟨slot,belongs,?_⟩
  intro centers
  obtain ⟨small,caps,paid,capsZero,amplitude,below,table,points⟩:=windows centers
  refine ⟨small,caps,paid,capsZero,amplitude,fun k nz=>(below k nz).trans (min_le_right _ _),table,?_⟩
  intro stage state standard init exit low phase wave par J fee site t own
  obtain ⟨R,E₀,widths,bumps,admitted,counted,hw,roomsAt,targets⟩:=
    points stage state standard init exit low phase wave
  have number (xm:M):(R xm).packet.count≤count:=by
    cases keepLayout
    · exact counted xm
    · exact (counted xm).1
  refine ⟨R,E₀,widths,bumps,admitted,counted,hw,roomsAt,?_⟩
  intro order target G
  obtain ⟨jets,floors⟩:=targets order
  refine ⟨jets,floors,?_⟩
  intro depth p N x band d
  let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
  have shape:N+p+5≤J:=by
    change (blocks.block (stage+1)).grade+2*(depth+1)+p+5≤
      (blocks.block (stage+1)).grade+p+3+2*(depth+1)+3
    omega
  have widthValue:(w:ℝ)=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128:=by
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))/128=_
    rw [show blockExponent stage/2-par.β-(blockExponent stage/640-par.β)=
      blockExponent stage/2-blockExponent stage/640 by ring]
  have widthOne:(w:ℝ)≤1:=by
    rw [widthValue]
    have le:=Real.rpow_le_one state.positive.le state.small.le
      (show 0≤blockExponent stage/2-blockExponent stage/640 by linarith only [blockExponent_pos stage])
    linarith only [le]
  have cost:price stage*(d/(w:ℝ))^(p+1)≤tolerance stage*state.amplitude^(9/8:ℝ) ∧ d≤(w:ℝ):=by
    rw [widthValue]
    by_cases zero:stage=0
    · subst stage
      rw [before]
      exact initial state.amplitude state.positive init x band
    · have buy:state.amplitude≤tail stage:=
        exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
          ((min_le_left _ _).trans ((below stage zero).trans (min_le_left _ _))))
      exact spend stage state.amplitude state.positive buy x band
  have half (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (c:Model)
      (hc:c∈closedBall (R i.val).center (E₀.width i.val)) :
      0≤E₀.actualStrength R order p scalar i a d c:=by
    let ξ:(E₀.equation R i).domain:=⟨c,((E₀.buffer i.val).2 hc).1⟩
    rw [E₀.actualStrength_eq R order p scalar i a d ξ]
    exact (by norm_num : (0:ℝ)≤1/2).trans
      (floors p (by omega) x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a ξ)
  cases useGrid
  · intro o ob leading physical z hz k hk u v
    exact E₀.positive_primary_component_at_entry R order p N J shape scalar count
      (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.λ quote.gaussianValue
      rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
      anchors.productMassFee_one (fun j=>(fee j).2) (tolerance stage) cost.1
      (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
      (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
      (admitted order x band) cost.2 half o z (observed_inside_physical_source site chart charts cover o hz) k hk u v
  · intro step prim
    let m:=fixedPrimaryMeshOrder par p
    let material:=(d/(w:ℝ))^(p+1)
    let mesh:=((step:ℝ)/d)^m
    let grid:=physicalFrozenGridPairFee atlas geometry p N m count par anchors.productMassFee (jointCost stage)
      quote.λ quote.gaussianValue rate (fun j=>(fee j).2)
    let cont:=continuousCost stage
    let angular:=tolerance stage*state.amplitude^(9/8:ℝ)
    have ap:0<angular:=mul_pos (pos _) (Real.rpow_pos_of_pos state.positive _)
    have gn:0≤grid:=zero_le_one.trans (le_max_left _ _)
    have cn:0≤cont:=zero_le_one.trans (le_max_left _ _)
    have matNN:0≤material:=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _
    have meshNN:0≤mesh:=pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _
    have combined:(cont+2*grid)*material≤angular:=cost.1
    let fixedWidth:ℝ:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128
    have sameRatio:(d/fixedWidth)^(p+1)=material:=by
      rw [←show (w:ℝ)=fixedWidth from widthValue]
    have expanded:(cont+2*grid)*(d/fixedWidth)^(p+1)≤angular:=by
      rw [sameRatio]
      exact combined
    have arms:=fixed_primary_spatial_budget par p cont grid (tolerance stage) gn
      state.positive state.small.le band expanded
    change 0<(step:ℝ) ∧ (step:ℝ)≤d ∧ mesh≤(d/fixedWidth)^(p+1) ∧
      (d/fixedWidth)^(p+1)*cont+((d/fixedWidth)^(p+1)+mesh)*grid≤angular at arms
    rw [sameRatio] at arms
    have left:(material+mesh)*grid+angular≤2*tolerance stage*state.amplitude^(9/8:ℝ):=by
      have reserve:=arms.2.2.2
      dsimp only [angular] at reserve ⊢
      nlinarith only [reserve,mul_nonneg matNN cn]
    have right:cont*material≤tolerance stage*state.amplitude^(9/8:ℝ):=by
      have reserve:=arms.2.2.2
      dsimp only [angular] at reserve
      nlinarith only [reserve,mul_nonneg (add_nonneg matNN meshNN) gn]
    constructor
    · obtain ⟨atoms,positive,read⟩:=E₀.charged_grid_component_jets R order p N J m shape scalar count
        (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.λ quote.gaussianValue
        rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
        anchors.productMassFee_one (fun j=>(fee j).2) step (2*tolerance stage) (tolerance stage) angular ap left right
        (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
        (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
        (admitted order x band) cost.2 arms.2.1
        (fun i a ξ=>floors p (by omega) x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a ξ)
      refine ⟨atoms,positive,?_⟩
      intro o ob physical sampled leading z hz k hk u v
      exact read o z hz (observed_inside_physical_source site chart charts cover o hz) k hk u v
    · have use:=E₀.charged_grid_component_jets_of_site_atoms R order p N J m shape scalar count
        (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.λ quote.gaussianValue
        rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
        anchors.productMassFee_one (fun j=>(fee j).2) step (2*tolerance stage) (tolerance stage) angular left right
        (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
        (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
        (admitted order x band) cost.2 arms.2.1
        (fun i a ξ=>floors p (by omega) x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a ξ)
      intro G₁ prim₁ atoms angle o ob physical sampled leading z hz k hk u v
      exact use atoms angle o z hz (observed_inside_physical_source site chart charts cover o hz) k hk u v

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.continuous_primary_stages_at_angular_radius
    (angularAt:ℕ→ℝ→ℝ) (keepLayout:Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (tolerance:ℕ→ℝ) (pos:∀k,0<tolerance k)
    (stages:quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (keepLayout:=keepLayout) (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).β)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let depth₀:=nativeGridFeedbackDepth n 0
    let p₀:=depth₀-520
    let N₀:=quarticFeedbackBase (blocks.block 1).grade depth₀ (0:Fin 2).castSucc
    (∀h:ℝ,0<h→h≤installedQuarticAmplitude atlas blocks request guard hg→∀x:ℝ,
      (x=blockExponent 0 ∨ x=blockExponent 0+2*(parAt 0).β)→
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      quote.initialPositivePrimaryFee geometry (parAt 0) p₀ N₀*(Real.sqrt (h^x)/w)^(p₀+1)≤
        tolerance 0*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w) →
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (if keepLayout then ∀xm:M,
          ((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound) ∧
          OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) (R xm)
        else ∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          ∀o:«ι»,let ob:=site.chart o
          let leading:=chartTensorField ob site.demand.val-chartTensorField ob
            (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
          let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
          ∀z∈site.obs o,∀k≤N,∀u v:Model,
            Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
              ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  exact quote.priced_primary_stages_at_angular_radius (angularAt:=angularAt) (keepLayout:=keepLayout)
      (useGrid:=false) (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) smoothFout geometry charts cover
      request guard hg slopePos slopeOne parAt tolerance pos stages

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.continuous_primary_stages
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (tolerance:ℕ→ℝ) (pos:∀k,0<tolerance k)
    (stages:quote.DensityStagesWithOrders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).β)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let depth₀:=nativeGridFeedbackDepth n 0
    let p₀:=depth₀-520
    let N₀:=quarticFeedbackBase (blocks.block 1).grade depth₀ (0:Fin 2).castSucc
    (∀h:ℝ,0<h→h≤installedQuarticAmplitude atlas blocks request guard hg→∀x:ℝ,
      (x=blockExponent 0 ∨ x=blockExponent 0+2*(parAt 0).β)→
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      quote.initialPositivePrimaryFee geometry (parAt 0) p₀ N₀*(Real.sqrt (h^x)/w)^(p₀+1)≤
        tolerance 0*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w) →
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          ∀o:«ι»,let ob:=site.chart o
          let leading:=chartTensorField ob site.demand.val-chartTensorField ob
            (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
          let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
          ∀z∈site.obs o,∀k≤N,∀u v:Model,
            Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
              ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  exact quote.continuous_primary_stages_at_angular_radius (angularAt:=fun _ _=>r) (keepLayout:=false)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) smoothFout geometry charts cover
      request guard hg slopePos slopeOne parAt tolerance pos stages

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStages
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry ∧
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_at_angular_radius
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) (keepInitial:Bool:=false) (keepLayout:Bool:=true) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    quote.DensityStagesAtAngularRadiusWithOrders (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt keepInitial keepLayout := by
  classical
  intro orders initialEntry
  obtain ⟨slow,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states⟩:=run
  let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroCost:costs 0=quote.solvedSourceFees geometry:=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  have first : jointCost 0=quote.initialJointFee:=jointZero
  have firstSlow : slow 0=quote.initialSlowFee:=slowZero
  refine ⟨slow,jointCost,?_,?_⟩
  · cases keepInitial
    · exact zeroCost
    · exact ⟨zeroCost,first,firstSlow⟩
  intro ceiling ceilingPos
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,old,oldPaid,oldZero,_,oldTable,points⟩:=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:ℕ=>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:ℕ):0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:ℕ):caps k≤old k:=by
    by_cases z:k=0
    · simp [caps,z]
    · simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:ℕ):0<caps k ∧ caps k≤request k:=by
    refine ⟨?_,(below k).trans (oldPaid k).2⟩
    by_cases z:k=0
    · simpa only [caps,if_pos z] using (oldPaid k).1
    · simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine ⟨small,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_⟩
  · intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))≤ceiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude≤entry stage:=by
    by_cases z:stage=0
    · subst stage
      change _≤physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroCost]
      exact initial.trans initialEntry
    · have smallAt:caps stage≤entry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block stage).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.β-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.β-lossAt stage≤blockExponent stage/2-par.β-par.η by linarith only [wide stage])
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) ∧
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.λ quote.gaussianValue ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:ℝ) true ∧
        (∀j,R.packet.arity j≤anchors.momentArityBound) ∧
        OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) R := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawJet,damping,jointPrice,responses,plan⟩:=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawJet jointPrice
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
      menu.radius forcing (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window physicalBall
      (fun z hz=>signed z (by rwa [equals]))
    have active:room.active⊆W.domain:=by rw [equals]; exact room.subset
    have obs:room.active⊆site.obs i:=by
      intro z hz
      have outer:z∈Metric.closedBall (y xm) (2*t):=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
      exact (observed outer).1
    let f:=menu.slots anchors (hx xm) _ _ _
    have eqn:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at eqn
    refine ⟨room,rfl,?_,rfl,obs,_,f,eqn.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      fun z h=>W.cost z (active h),fun z h=>W.margin z (active h),rawJet w short room.active active,
      (congrArg (fun rad=>P.PolynomialGaussianBounds rad quote.λ quote.gaussianValue) menu.radius).mp damping,
      fun Z sub=>jointPrice w short wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave,
      menu.arity_le anchors (hx xm) _ _ _,responses⟩
    change Metric.closedBall (y xm) (2*(t/4))⊆_
    rwa [show 2*(t/4)=t/2 by ring]
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2.1
  have arities (x:M):=(items x).2.2.2.2.2.2.2.2.1
  have responses (x:M):=(items x).2.2.2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count≤count:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine ⟨R,E₀,kept,bumps,?_,?_,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent stage≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.β-lossAt stage≤x/2-par.β by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · cases keepLayout
    · exact counts
    · exact fun xm=>⟨counts xm,arities xm,responses xm⟩
  · intro v
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.λ quote.gaussianValue anchors.productMassFee (jointCost stage)
      bound γ (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

/-- At every installed stage, select the radial room before its partition and
Gaussian family, and spend the radial first-entry receipt on both physical bands. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_row_prices
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesSelectingWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  classical
  intro orders initialEntry
  obtain ⟨slow,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states⟩:=run
  let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroEntry : physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)=
      quote.initialRadialDensityEntry geometry (parAt 0):=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  refine ⟨slow,jointCost,⟨jointZero,slowZero⟩,?_⟩
  intro ceiling ceilingPos
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,old,oldPaid,oldZero,_,oldTable,points⟩:=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:ℕ=>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:ℕ):0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:ℕ):caps k≤old k:=by
    by_cases z:k=0
    · simp [caps,z]
    · simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:ℕ):0<caps k ∧ caps k≤request k:=by
    refine ⟨?_,(below k).trans (oldPaid k).2⟩
    by_cases z:k=0
    · simpa only [caps,if_pos z] using (oldPaid k).1
    · simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine ⟨small,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_⟩
  · intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))≤ceiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude≤entry stage:=by
    by_cases z:stage=0
    · subst stage
      change _≤physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroEntry]
      exact initial.trans initialEntry
    · have smallAt:caps stage≤entry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block stage).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.β-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.β-lossAt stage≤blockExponent stage/2-par.β-par.η by linarith only [wide stage])
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) ∧
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:ℝ) true ∧
        MaterialEstimateWithRows keepRows (OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRows)
          (PurchasedNormalRowBounds R.normal met J R.packet.window t (rowCost stage) (inverseCost stage)) := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawPrices,damping,jointPrice,responses,plan⟩:=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawPrices jointPrice
    have rawJet := radial_estimate_of_rows rawPrices
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    obtain ⟨room,labels,center,sameN,radius,active,cut,same,win,layout,rawEq,meanAt,fieldsAt⟩:=
      OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference (site:=site) (idx:=i) (keepWindow:=keepRows)
        N P chartBack stress metN menu.radius forcing (isHaar i) (compact i) t ht window physicalBall
        (fun z hz=>signed z (by rwa [equals]))
    have sub:room.active⊆P.window:=win ▸ room.subset
    have oldActive:room.active⊆W.domain:=by rw [equals]; exact sub
    have obs:room.active⊆site.obs i:=by
      intro z hz
      rw [active] at hz
      exact (observed ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz)).1
    have collar:Metric.closedBall room.center (2*room.radius)⊆CenteredGaussianMenu.sourceInterior site i:=by
      rwa [center,radius,show 2*(t/4)=t/2 by ring]
    let f:=menu.slots anchors (hx xm) _ _ _
    have raw:=rawEq _ f
    have card:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at card
    have sameRadius:room.packet.samplingRadius=P.samplingRadius:=room.sample_eq.trans menu.radius.symm
    have cap:P.samplingRadius≤r:=menu.radius.le.trans menu.scale_le
    have originalMass:=menu.product_mass_bounds anchors (hx xm) _ _ _ (fun j=>isHaar i _ _) (fun j=>compact i _ _)
    have massEq:=P.radial_product_masses (fun j=>isHaar i _ _) (fun j=>compact i _ _) room.packet labels layout
    refine ⟨room,radius,collar,cut,obs,_,f.trans labels,card.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      rw [raw (sub hz)]
      exact W.cost z (oldActive hz)
    · intro z hz a u hu
      rw [raw (sub hz)]
      exact W.margin z (oldActive hz) a u hu
    · have old:=rawJet w short room.active oldActive
      refine ⟨old.1,?_⟩
      intro k hk z hz
      rw [((raw.eventuallyEq_of_mem (P.openWindow.mem_nhds (sub hz))).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
      exact old.2 k hk z hz
    · simpa only [menu.radius] using same.polynomial_bounds win P.radius_pos cap ratePos.le damping
    · intro Z fit
      have oldZ:Z⊆P.window:=win ▸ fit
      exact same.joint_price sameRadius J w wOne Z oldZ r quote.λ quote.gaussianValue (jointCost stage)
        _ cap damping (jointPrice w short wOne Z (by rwa [equals]))
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.1
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.2
    · refine ⟨massEq.1.le.trans originalMass.1,?_⟩
      intro j
      obtain ⟨a,rfl⟩:=labels.surjective j
      exact (massEq.2 a).le.trans (originalMass.2 a)
    · exact meanAt _ f _ _ _ _ true (plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave)
    · refine radial_estimate_keep_rows keepRows ?_ ?_
      · have convexWindow:Convex ℝ P.window:=by rw [window]; exact convex_ball _ _
        have registered : MaterialEstimateWithRows keepRows _
            (menu.RegisteredRawWindow anchors (hx xm) _ _ _ ∧ Convex ℝ P.window) :=
          radial_estimate_keep_rows keepRows receipt
            (fun kept=>⟨(radial_rows_at_purchase rawPrices kept).2,convexWindow⟩)
        refine ⟨y xm,N,P,hx xm,_,_,_,menu,registered,labels,center,sameN,same,win,layout,?_,fieldsAt⟩
        intro degree m₀ price coord pos paid coordOne cf cb insideBody
        exact same.frozen_angular_jets win sameRadius _ cap pos
          ((responses degree m₀ price coord paid coordOne cf cb insideBody).2)
          (radial_gaussian_joint_price_before_rooms n (degree+1+m₀) r price).choose_spec.2
      · intro kept
        rw [sameN,win,←equals]
        exact (radial_rows_at_purchase rawPrices kept).1
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2.1
  have traces (x:M):=(items x).2.2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count≤count:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine ⟨R,E₀,kept,bumps,?_,counts,traces,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent stage≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.β-lossAt stage≤x/2-par.β by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro v
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.λ (radialMaterialValueFee n r quote.gaussianValue) anchors.productMassFee
      (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))
      bound γ (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithOrders (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  exact quote.all_reached_radial_densities_with_row_prices (keepRows:=false) (rowCost:=fun _=>0) (inverseCost:=fun _=>0)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    (grades:=grades) (interpolation:=interpolation) (angularAt:=angularAt) (tol:=tol) (physical:=physical)
    (γ:=γ) (scalar:=scalar) (charts:=charts) (compact:=compact) (isHaar:=isHaar) (smoothFout:=smoothFout)
    (geometry:=geometry) (cover:=cover) (L:=L) (α₀:=α₀) (guard:=guard) (hg:=hg) (request:=request)
    (starts:=starts) (slopePos:=slopePos) (slopeOne:=slopeOne) (parAt:=parAt) (lossAt:=lossAt)
    (wide:=wide) (sampled:=sampled) (comparison:=comparison) (velocity:=velocity) (ordinary:=ordinary)
    (run:=run)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_with_orders
    (grades:PaidMaterialGrades n) (interpolation:Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) (keepInitial:Bool:=false) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (if keepInitial then costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee
      else costs 0=quote.solvedSourceFees geometry) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact quote.all_reached_densities_at_angular_radius (grades:=grades) (interpolation:=interpolation)
    (angularAt:=fun _ _=>r) (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    charts compact isHaar smoothFout geometry cover L α₀ guard hg request starts slopePos slopeOne
    parAt lossAt wide sampled comparison velocity ordinary run keepInitial false

/-- Use the original early angular moment layout on the packet first selected at
`r*h^σ`. The count and arities of every reached room satisfy that same layout. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_stages_on_sampled_angles
    (grades:PaidMaterialGrades n) (interpolation:Bool) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (requestPos:∀k,0<request k) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let angularAt:=fun stage (h:ℝ)=>r*h^(σangle stage)
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
      quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades)
        (keepLayout:=true) (keepInitial:=true) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
        smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  intro angularAt orders entry
  have radiusPos:0<r:=lt_of_lt_of_le δpos δsmall
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request requestPos guard hg).2.1
  have allowed (stage:ℕ) (h:ℝ) (hp:0<h) (capH:h≤installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt stage h∈Ioc 0 r:=by
    change 0<r*h^(σangle stage) ∧ r*h^(σangle stage)≤r
    exact ⟨mul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (capH.trans amplitudeOne.le) (nonnegative stage))⟩
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders.at_angular_radius
      (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      quote smoothFout request guard hg starts L α₀ (fun _=>32) run angularAt allowed
  exact quote.all_reached_densities_at_angular_radius (grades:=grades) (interpolation:=interpolation)
    (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover L α₀ guard hg
    request starts slopePos slopeOne parAt lossAt wide sampled comparison velocity ordinary selected true true entry

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_moment_density_stages
    (grades:PaidMaterialGrades n) (interpolation:Bool) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage) (degree:ℕ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (requestPos:∀k,0<request k) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let angularAt:=fun stage (h:ℝ)=>r*h^(σangle stage)
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slots:ℕ,0<slots ∧ ∃ amplitude>0,
      (∀ k:ℕ,k≤∑ i:«ι»,Fintype.card (anchors.Label i true) →
        ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
          NativeMomentStrata arity degree slots ∧
          Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude) ∧
      quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades)
        (keepLayout:=true) (keepInitial:=true) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
        smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  intro angularAt orders entry
  obtain ⟨slots,slotsPos,amplitude,positive,layouts⟩:=anchors.initial_fixed_moment_layouts degree
  refine ⟨slots,slotsPos,amplitude,positive,layouts,?_⟩
  exact quote.density_stages_on_sampled_angles (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) σangle nonnegative
    charts compact isHaar smoothFout geometry cover L α₀ guard hg request requestPos starts slopePos slopeOne
    parAt lossAt wide sampled comparison velocity ordinary run entry

/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry ∧
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro orders initialEntry
  obtain ⟨slow,jointCost,zeroCost,pick⟩:=quote.all_reached_densities_with_orders (keepInitial:=false)
    (grades:=PaidMaterialGrades.blockGrades n) (interpolation:=false)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover
    L α₀ guard hg request starts slopePos slopeOne parAt (fun k=>(parAt k).η) (fun _=>le_rfl)
    (fun k=>by change (parAt k).η≤2*(parAt k).η; linarith only [(parAt k).eta_pos])
    comparison velocity ordinary run initialEntry
  obtain ⟨slot,slots,states⟩:=pick (fun _=>1) (fun _=>zero_lt_one)
  refine ⟨slow,jointCost,zeroCost,slot,slots,?_⟩
  intro centers
  obtain ⟨small,caps,paid,same,first,_,table,reached⟩:=states centers
  refine ⟨small,caps,paid,same,first,table,?_⟩
  intro stage state standard initial exit low phase wave par J fee site t own
  obtain ⟨R,E₀,width,bumps,bandAdmitted,_,rest⟩:=reached stage state standard initial exit low phase wave
  exact ⟨R,E₀,width,bumps,bandAdmitted,rest⟩

section DensityStageWindows

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09
open scoped NNReal

local notation "runOrd" t => (fun k : Fin bCount => prefixRatio t k.castSucc)
local notation "runPulse" t => prefixRatio t (Fin.last bCount)
local notation "runDebit" t => Hdebit ε (runOrd t) (runPulse t) (totalRatio τ t) strength

variable (charge : ℝ) (schedule : Fin (bCount+1)→ℝ)
  (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((runDebit schedule).family A) A price η u)
  (chosenSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names)
local notation "runColumns" => actualGraphColumns innerData f u physicalHeight s pl.immersive pl.door weak member₄
local notation "runTrajectory" => realize (n:=n) innerData runColumns initial width
  (fun k => A*prefixRatio schedule k.castSucc) pulseWidth (A*(runPulse schedule))
local notation "runLocal" => Window (Register n) (physicalTerminalLabels (runDebit schedule))
  (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityRun
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.DensityStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityWindows
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.DensityRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps


/-- Keep the doors and normal columns selected by the quartic history while
passing its constant flight of size 32 to the density recursion. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_windows
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (source:quote.QuarticWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.DensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  exact quote.all_reached_densities (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap₁)
    (τ:=τ) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    charts compact isHaar heightOk.1 geometry cover L α₀ guard hg request starts μpos μone
    parAt comparison velocity ordinary (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityRunWithOrders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) (keepInitial:Bool:=false) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.DensityStagesWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt lossAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityWindowsWithOrders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) (keepInitial:Bool:=false) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.DensityRunWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt lossAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps


/-- Keep the doors and normal columns selected by the quartic history while
passing its constant flight of size 32 to the density recursion. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_windows_with_orders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss true (parAt stage) (blockExponent stage) (lossAt stage))
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (source:quote.QuarticWindowsWithOrders (grades:=grades) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) (keepInitial:Bool:=false) :
    quote.DensityWindowsWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt lossAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  exact quote.all_reached_densities_with_orders (keepInitial:=keepInitial) (grades:=grades) (interpolation:=true) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap₁)
    (τ:=τ) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    charts compact isHaar heightOk.1 geometry cover L α₀ guard hg request starts μpos μone
    parAt lossAt wide sampled comparison velocity ordinary (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid

theorem physical_fixed_flight_loss {stage:ℕ} (par:PhysicalFeedbackParameters n stage) :
    let loss:=blockExponent stage/640-par.β
    par.η≤loss ∧ materialWindowLoss true par (blockExponent stage) loss ∧
      blockExponent stage/2-par.β-loss=blockExponent stage/2-blockExponent stage/640 := by
  intro loss
  have nβ:0≤2*(n:ℝ)*par.β:=mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le
  have det:=par.determinant_loss
  dsimp only [physicalFeedbackMargin] at det
  refine ⟨?_,?_,?_⟩
  · dsimp only [loss]
    linarith only [det,nβ,par.fine_width,blockExponent_pos stage]
  · change blockExponent stage-blockExponent stage/256≤blockExponent stage-2*par.β-2*loss
    dsimp only [loss]
    linarith only [blockExponent_pos stage]
  · dsimp only [loss]
    ring


def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryRun
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ) (tolerance:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.SpatialPrimaryStages (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt tolerance

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryWindows
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ) (tolerance:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.SpatialPrimaryRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt tolerance μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_spatial_primary_windows
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    (tolerance:ℕ→ℝ) (tolerancePos:∀stage,0<tolerance stage)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (initial:let p:=nativeGridFeedbackDepth n 0-520
      let N:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
      let K:=quote.spatialSourcePrice geometry (parAt 0) p N quote.initialJointFee (quote.solvedSourceFees geometry)
      ∀ h,0<h→h≤installedQuarticAmplitude atlas blocks request guard hg →∀x:ℝ,
        (x=blockExponent 0 ∨ x=blockExponent 0+2*(parAt 0).β) →
        let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
        K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance 0*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w)
    (source:quote.QuarticWindowsWithOrders (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.SpatialPrimaryWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt (fun j h=>r*h^(σangle j)) tolerance μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  have density:=quote.density_stages_on_sampled_angles (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap₁)
    (τ:=τ) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    σangle nonnegative charts compact isHaar heightOk.1 geometry cover L α₀ guard hg request pos starts μpos μone
    parAt (fun k=>blockExponent k/640-(parAt k).β) (fun k=>(physical_fixed_flight_loss (parAt k)).1)
    (fun k=>(physical_fixed_flight_loss (parAt k)).2.1) comparison velocity ordinary
    (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid
  exact quote.priced_primary_stages_at_angular_radius (keepLayout:=true) (useGrid:=true)
    (angularAt:=fun j h=>r*h^(σangle j)) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    heightOk.1 geometry charts cover request guard hg μpos μone parAt tolerance tolerancePos density initial

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRunWithRowPrices
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        ∃ rowCost inverseCost : ℕ→ℝ,
          rowCost 0=max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0=quote.K ∧
          quote.RadialDensityStagesWithRowPrices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
            (positiveCost:=positiveCost) (grades:=PaidMaterialGrades.fixedFlight n) (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRun
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.RadialDensityStagesWithOrders (positiveCost:=positiveCost) (grades:=PaidMaterialGrades.fixedFlight n) (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindowsWithRowPrices
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.RadialDensityRunWithRowPrices (positiveCost:=positiveCost) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindows
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.RadialDensityRun (positiveCost:=positiveCost) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows_with_row_prices
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0))
    (source:quote.QuarticWindowsWithRowPrices (keepRows:=true) (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithRowPrices (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt (fun j h=>r*h^(σangle j)) μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  let angularAt:=fun k (h:ℝ)=>r*h^(σangle k)
  have radiusPos:0<r:=δpos.trans_le δsmall
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request pos guard hg).2.1
  have allowed (k:ℕ) (h:ℝ) (hp:0<h) (used:h≤installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt k h∈Ioc 0 r:=
    ⟨mul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (used.trans amplitudeOne.le) (nonnegative k))⟩
  obtain ⟨rowCost,inverseCost,firstRow,firstInverse,stagesWithRows⟩ :=
    applyStages (fun _=>32) (by intro; norm_num) rfl
  refine ⟨rowCost,inverseCost,firstRow,firstInverse,?_⟩
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.row_prices_at_angular_radius
      (rowCost:=rowCost) (inverseCost:=inverseCost)
      (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors)
      (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q) (seeds:=chosen)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap₁)
      (τ:=τ) (blocks:=blocks) quote heightOk.1 request guard hg starts L α₀ (fun _=>32)
      stagesWithRows angularAt allowed
  exact quote.all_reached_radial_densities_with_row_prices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (angularAt:=angularAt) (anchors:=anchors)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (seeds:=chosen) (U:=U)
    (fund:=fund) (cap:=cap₁) (τ:=τ) (names:=names) (rooms:=rooms) (blocks:=blocks)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) charts compact isHaar heightOk.1 geometry cover
    L α₀ guard hg request starts μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    comparison velocity ordinary selected entryPaid

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0))
    (source:quote.QuarticWindowsWithOrders (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.RadialDensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt (fun j h=>r*h^(σangle j)) μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  let angularAt:=fun k (h:ℝ)=>r*h^(σangle k)
  have radiusPos:0<r:=δpos.trans_le δsmall
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request pos guard hg).2.1
  have allowed (k:ℕ) (h:ℝ) (hp:0<h) (used:h≤installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt k h∈Ioc 0 r:=
    ⟨mul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (used.trans amplitudeOne.le) (nonnegative k))⟩
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders.at_angular_radius
      (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors)
      (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q) (seeds:=chosen)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap₁)
      (τ:=τ) (blocks:=blocks) quote heightOk.1 request guard hg starts L α₀ (fun _=>32)
      (applyStages (fun _=>32) (by intro; norm_num) rfl) angularAt allowed
  exact quote.all_reached_radial_densities (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (angularAt:=angularAt) (anchors:=anchors)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (seeds:=chosen) (U:=U)
    (fund:=fund) (cap:=cap₁) (τ:=τ) (names:=names) (rooms:=rooms) (blocks:=blocks)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) charts compact isHaar heightOk.1 geometry cover
    L α₀ guard hg request starts μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    comparison velocity ordinary selected entryPaid

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps_and_row_prices
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (pay:ℕ→ℝ→ℝ→ℝ→ℝ→Prop)
    (purchase:∀k:ℕ,∀slow joint eps:ℝ,0<eps→∃entry>0,∀h:ℝ,0<h→h≤entry→pay k slow joint eps h)
    (windows:quote.RadialDensityWindowsWithRowPrices (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithRowPrices (positiveCost:=some pay) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  classical
  obtain ⟨chosen,last,hLast,serve⟩:=windows
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,stagesAt⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,?_⟩
  intro ceiling hceiling
  choose entry hentry consume using fun k=>purchase k (slow k) (joint k) (ceiling k) (hceiling k)
  let newCap:=fun k=>min (ceiling k) (entry k)
  obtain ⟨slot,member,perCenter⟩:=stagesAt newCap (fun k=>lt_min (hceiling k) (hentry k))
  refine ⟨slot,member,?_⟩
  intro center
  obtain ⟨one,caps,below,initial,fixed,late,table,points⟩:=perCenter center
  refine ⟨one,caps,below,initial,fixed,?_,table,points⟩
  intro k notZero
  have hc:caps k≤min (ceiling k) (entry k):=late k notZero
  refine ⟨hc.trans (min_le_left _ _),?_⟩
  intro h positive exit
  exact consume k h positive (exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg k).trans
    ((min_le_left _ _).trans (hc.trans (min_le_right _ _)))))

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (pay:ℕ→ℝ→ℝ→ℝ→ℝ→Prop)
    (purchase:∀k:ℕ,∀slow joint eps:ℝ,0<eps→∃entry>0,∀h:ℝ,0<h→h≤entry→pay k slow joint eps h)
    (windows:quote.RadialDensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees) :
    quote.RadialDensityWindows (positiveCost:=some pay) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  classical
  obtain ⟨chosen,last,hLast,serve⟩:=windows
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,slow,joint,zero,stagesAt⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,slow,joint,zero,?_⟩
  intro ceiling hceiling
  choose entry hentry consume using fun k=>purchase k (slow k) (joint k) (ceiling k) (hceiling k)
  let newCap:=fun k=>min (ceiling k) (entry k)
  obtain ⟨slot,member,perCenter⟩:=stagesAt newCap (fun k=>lt_min (hceiling k) (hentry k))
  refine ⟨slot,member,?_⟩
  intro center
  obtain ⟨one,caps,below,initial,fixed,late,table,points⟩:=perCenter center
  refine ⟨one,caps,below,initial,fixed,?_,table,points⟩
  intro k notZero
  have hc:caps k≤min (ceiling k) (entry k):=late k notZero
  refine ⟨hc.trans (min_le_left _ _),?_⟩
  intro h positive exit
  exact consume k h positive (exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg k).trans
    ((min_le_left _ _).trans (hc.trans (min_le_right _ _)))))

end DensityStageWindows

/-- A single labelled Gaussian family supplies all correction stages on the
funded metric history. Each state uses its own finite partition for both bands. -/
def OriginalTwoBandDensityInstallation {tol:ℝ} (samplingRadius:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∃ early>0,∀ parAt:(∀stage,PhysicalFeedbackParameters n stage),
      let par:=parAt 0
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
            quote.DensityWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalTwoBandDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,?_⟩
  intro parAt par entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=entries par
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.density_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices numeric.2.2.2.1 windows


include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_two_band_density
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalTwoBandDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices


/-- The shared physical Gaussian table with the full observation grade,
the preselected Taylor cutoff and the uniform exponent for both bands. -/
def OriginalFixedFlightDensityInstallation {tol:ℝ} (samplingRadius:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ parAt:∀stage,PhysicalFeedbackParameters n stage,
      let par:=parAt 0
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∃ taylorEntry>0,taylorEntry≤1 ∧
        (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
          let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧
          quote.initialPositivePrimaryFee geometry par p N*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧
          Real.sqrt (h^x)≤w) ∧
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
            quote.DensityWindowsWithOrders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt (fun k=>blockExponent k/640-(parAt k).β) μpos μone initial hp room positive
                L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalFixedFlightDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt par K eps hK heps
  let p:=nativeGridFeedbackDepth n 0-520
  let N:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
  let calibrated:=quote.initialPositivePrimaryFee geometry par p N
  obtain ⟨taylor,hTaylor,taylorOne,ratios,first⟩:=entries par (max K calibrated) (min eps 1)
    (hK.trans (le_max_left _ _)) (lt_min heps zero_lt_one)
  refine ⟨taylor,hTaylor,taylorOne,?_,?_⟩
  · intro h hh used x band w
    have hw:0<w:=by dsimp only [w]; positivity
    have nonneg:0≤(Real.sqrt (h^x)/w)^(p+1):=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le) _
    have spent:=ratios h hh used x band
    have powerNN:=Real.rpow_nonneg hh.le (9/8:ℝ)
    have relaxed:=spent.trans (mul_le_mul_of_nonneg_right (min_le_left eps 1) powerNN)
    have one:1≤calibrated:=le_max_left _ _
    have size:(Real.sqrt (h^x)/w)^(p+1)≤1:=calc
      _≤max K calibrated*(Real.sqrt (h^x)/w)^(p+1):=le_mul_of_one_le_left nonneg (one.trans (le_max_right _ _))
      _≤min eps 1*h^(9/8:ℝ):=spent
      _≤1:=by
        have low:=mul_le_mul_of_nonneg_right (min_le_right eps 1) powerNN
        rw [one_mul] at low
        exact low.trans (Real.rpow_le_one hh.le (used.trans taylorOne) (by norm_num))
    have ratio:Real.sqrt (h^x)/w≤1:=by
      by_contra! larger
      exact (not_lt_of_ge size) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans relaxed,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans relaxed,(div_le_one hw).1 ratio⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=first
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.density_windows_with_orders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _)) windows

include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_fixed_flight_density
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalFixedFlightDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices


/-- The original scalar feedback threshold pays the angular remainder on the
entire interval of actual amplitudes, including its prescribed upper endpoint. -/
private theorem angular_moment_entry {β radius cost tolerance:ℝ} (degree:ℕ)
    (radiusNN:0≤radius) (costNN:0≤cost) (pos:0<tolerance)
    (gap:(9/8:ℝ)<((degree+1:ℕ):ℝ)*β) :
    ∃ cap>0,cap≤1 ∧ ∀ h:ℝ,0<h→h≤cap→
      cost*(radius*h^β)^(degree+1)≤tolerance*h^(9/8:ℝ) := by
  let e:=((degree+1:ℕ):ℝ)*β
  let bill:=cost*radius^(degree+1)
  have eb:0<e-(9/8:ℝ):=sub_pos.mpr gap
  have nn:0≤bill:=mul_nonneg costNN (pow_nonneg radiusNN _)
  have bought:=fixedSourceThreshold_spec nn eb pos
  refine ⟨min 1 (fixedSourceThreshold bill (e-(9/8:ℝ)) tolerance),
    lt_min zero_lt_one bought.1,min_le_left _ _,?_⟩
  intro h hp used
  have paid:=bought.2.2 h 1 hp (used.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl bill nn le_rfl
  have coeff:h^(e-(9/8:ℝ))*bill≤tolerance:=by simpa only [one_mul,mul_one,pow_one] using paid
  have split:(h^β)^(degree+1)=h^(e-(9/8:ℝ))*h^(9/8:ℝ):=by
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    congr 1
    dsimp only [e]
    ring
  calc
    cost*(radius*h^β)^(degree+1)=(h^(e-(9/8:ℝ))*bill)*h^(9/8:ℝ):=by
      rw [mul_pow,split]; dsimp only [bill]; ring
    _≤tolerance*h^(9/8:ℝ):=mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg hp.le _)

/-- The angular and material derivatives of the same Gaussian book share a price for all
spatial orders at or below the prescribed observer order. -/
theorem OriginalTerminalTemplates.Anchors.fixed_moment_jet_costs (cash:anchors.PrepaidGaussianBounds 3)
    (degree observer:ℕ→ℕ) :
    ∃ coord:ℝ,1≤coord ∧
      (∀k≤∑i:«ι»,Fintype.card (anchors.Label i true),∀arity:Fin k→ℕ,(∀j,arity j≤anchors.momentArityBound) →
        ‖(nativeMomentEuclidean arity).toContinuousLinearMap‖≤coord ∧ ‖(nativeMomentEuclidean arity).symm.toContinuousLinearMap‖≤coord) ∧
    ∃ cost:ℕ→ℝ,∀k,0<cost k ∧ ∀m≤observer k,book.GaussianJets δ₁ 3 (degree k+1+m) (cost k) := by
  classical
  obtain ⟨bound,one,coordinates⟩:=finite_native_moment_coordinate_price
    (∑i:«ι»,Fintype.card (anchors.Label i true)) anchors.momentArityBound
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,jets⟩:=cash
  choose cost positive paid using fun k=>jets (degree k+1+observer k)
  refine ⟨bound,one,coordinates,cost,?_⟩
  intro k
  refine ⟨positive k,?_⟩
  intro m hm i side address stem move row jet close frame hf angle ha θ inside j hj
  exact paid k i side address stem move row jet close frame hf angle ha θ inside j (hj.trans (Nat.add_le_add_left hm _))

theorem OriginalRadialRoomTrace.arity_le
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R) (j:Fin R.packet.count) :
    R.packet.arity j≤anchors.momentArityBound+1 := by
  obtain ⟨y,N,P,hx,stamp,ker,frame,menu,_,labels,_,_,_,_,layout,_⟩:=trace
  obtain ⟨k,rfl⟩:=labels.surjective j
  rw [(layout k).1]
  exact Nat.succ_le_succ (menu.arity_le anchors hx stamp ker frame k)

def OriginalTerminalTemplates.Anchors.RadialAngularInventory
    (degree observer:ℕ→ℕ) (coord:ℝ) (cost:ℕ→ℝ) : Prop :=
    1≤coord ∧
      (∀c≤∑o:«ι»,Fintype.card (anchors.Label o true),∀v:Fin c→ℕ,
        (∀j,v j≤anchors.momentArityBound+1)→‖(nativeMomentEuclidean v).toContinuousLinearMap‖≤coord ∧
        ‖(nativeMomentEuclidean v).symm.toContinuousLinearMap‖≤coord) ∧
      (∀k,1≤cost k) ∧ ∀k (i:«ι») (site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (xm:M) (a:ℝ)
        (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
          (nativeRadialBodies (bodies i)) a xm),
        OriginalRadialRoomTrace (δ₁:=δ₁) anchors R →
        (∀l s,nativeSamplingUnitBall s⊆bodies i l s) →
        ∀m≤observer k,R.packet.FrozenAngularJets (degree k+1+m) (cost k)

/-- The angular derivatives of the radial field are priced before choosing a room.
The coordinate comparison includes the additional radial variable in every sheet. -/
theorem OriginalTerminalTemplates.Anchors.radial_moment_jet_costs
    (cash:anchors.PrepaidGaussianBounds 3) (degree observer:ℕ→ℕ) :
    ∃coord:ℝ,∃cost:ℕ→ℝ,anchors.RadialAngularInventory degree observer coord cost := by
  classical
  obtain ⟨coord,one,coordinates⟩:=finite_native_moment_coordinate_price
    (∑o:«ι»,Fintype.card (anchors.Label o true)) (anchors.momentArityBound+1)
  obtain ⟨_,_,_,base,baseline⟩:=anchors.fixed_moment_jet_costs cash degree observer
  let orders:=fun k=>degree k+1+observer k
  let cost:=fun k=>max 1 (radialMaterialJointFee n (orders k) r (base k) (base k))
  refine ⟨coord,cost,one,coordinates,fun k=>le_max_left _ _,?_⟩
  intro k i site xm a R trace body m hm
  obtain ⟨y,N,P,hx,stamp,ker,frame,menu,_,labels,_,_,_,_,layout,original,_⟩:=trace
  have count:P.count≤∑o:«ι»,Fintype.card (anchors.Label o true):=menu.count_uniform anchors hx stamp ker frame
  have co:=coordinates P.count count P.arity (fun j=>
    (menu.arity_le anchors hx stamp ker frame j).trans (Nat.le_succ _))
  have charged:=original (degree k) (observer k) (base k) coord (baseline k).1.le
    ((baseline k).2 (observer k) le_rfl) one co.1 co.2 (fun j=>body (P.sheet j) (P.arity j))
  intro label center atCenter
  obtain ⟨U,oU,sm,atAngle⟩:=charged label center atCenter
  refine ⟨U,oU,sm,?_⟩
  intro θ s hs
  obtain ⟨inside,fees⟩:=atAngle θ s hs
  exact ⟨inside,fun j hj=>(fees j (hj.trans (Nat.add_le_add_left hm _))).trans (le_max_right _ _)⟩

theorem exists_fixed_moment_pair_entry {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N degree count:ℕ) (radius rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤radius)
    (fees:ℕ→ℝ×ℝ) (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β) :
    ∃ cap>0,cap≤1 ∧ ∀h:ℝ,0<h→h≤cap→
      (radius*h^par.β)^(degree+1)*physicalMomentPairFee base geometry p N degree count par rate value mass cost coord positive fees
        ≤tolerance*h^(9/8:ℝ) ∧
      ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128 := by
  let price:=physicalMomentPairFee base geometry p N degree count par rate value mass cost coord positive fees
  have nn:0≤price:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨a,ap,ao,angular⟩:=angular_moment_entry degree rr nn ht gap
  obtain ⟨b,bp,_,width⟩:=exists_fixed_positive_primary_entry n stage par 1 1 le_rfl zero_lt_one
  refine ⟨min a b,lt_min ap bp,(min_le_left _ _).trans ao,?_⟩
  intro h hp small
  exact ⟨(mul_comm _ _).le.trans (angular h hp (small.trans (min_le_left _ _))),
    fun x band=>(width h hp (small.trans (min_le_right _ _)) x band).2⟩

section CanonicalRadialMomentPrices

local notation "originalMomentMarks" i =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)

variable {canonicalBook:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g)
    (spray:=spray) (fields:=fields) j₀ basis₀ chart met eb
    (fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ _ k=>nativeSamplingUnitBall k) r}
  {bank:canonicalBook.Anchors δ₁ δpos δsmall}

theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.observer_estimate
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:bank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.β) xm}
    (E₀:ReachedGaussianPartition R) (order p J slots:ℕ) (fit:p≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (bank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*h^par.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin(p+1),(Real.sqrt (h^x))^k.val*(E₀.sharedTargets R order scalar k.val).intensities R E₀ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)≤(w:ℝ)) (step:{s:ℝ//0<s}) (fine:(step:ℝ)≤Real.sqrt (h^x))
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*h^par.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:«ι»,Fintype.card (bank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ)) :
    let wd:=Real.sqrt (h^x)
    let δobs:{t:ℝ//0<t}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p scalar par band i wd step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    ∀o:«ι»,let ob:=site.chart o
      let sample:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p scalar par band i wd step ob z
      WeightedJetBound (observer stage) δobs (CenteredGaussianMenu.sourceInterior site o)
        (sample-grid) (εobs*h^(9/8:ℝ)) := by
  classical
  let count:=∑o:«ι»,Fintype.card (bank.Label o true)
  have coords (i:↥E₀.labels) :=
    inventory.2.1 _ (counted i.val) (fun j=>arity i j+1)
      (fun j=>(congrFun (layout i).symm j).le.trans (OriginalRadialRoomTrace.arity_le (anchors:=bank) (trace i.val) j))
  have charged (i:↥E₀.labels) (k:ℕ) (hk:k≤observer stage) :=
    inventory.2.2.2 stage (own i.val) site i.val (r*h^par.β) (R i.val) (trace i.val)
      (fun _ _=>Subset.rfl) k hk
  have rad:0≤r*h^par.β:=mul_nonneg (δpos.le.trans δsmall) (Real.rpow_nonneg hp.le _)
  have output:=E₀.radial_site_moment_observer_error R order p (observer stage) J (degree stage) slots count fit scalar par band hp
    rate value mass (angleCost stage) coord positive rad (fun i=>counted i.val)
    (fun i=>(values i.val).1) (fun i=>(values i.val).2.1)
    (fun i=>(values i.val).2.2.1) (fun i a=>(values i.val).2.2.2 a)
    arity layout charged inventory.1 (fun i=>(coords i).1) (fun i=>(coords i).2)
    w bumps siteSmall step within one fine admitted fees (fun i a k hk=>sources k (hk.trans fit) i a)
    (fun i a z=>by rw [E₀.actualStrength_eq R order p scalar i a _ z]; exact floor i a z) packets
  dsimp only
  intro o
  have bound:=output o
  refine ⟨bound.1,?_⟩
  intro k hk z hz
  apply (bound.2 k hk z hz).trans
  apply le_trans _ reserve
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg rad _)
  change physicalMomentObserverFee site.atlas ⟨site.window,site.closed,site.inside⟩ p
    (observer stage) (degree stage) count rate value (2*par.β/x) mass (angleCost stage) coord
    positive (physical_band_radius par band).1 fees≤_
  unfold physicalMomentPairFee
  rcases band with eq|eq <;> subst x
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The full physical and placed-strain errors for the actual registered nodal diagonal. -/
theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.primary_return_on_registered_atoms
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:bank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.β) xm}
    (E₀:ReachedGaussianPartition R) (order p J slots:ℕ) (shape:observer stage+p+5≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (bank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*h^par.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin(p+1),(Real.sqrt (h^x))^k.val*(E₀.sharedTargets R order scalar k.val).intensities R E₀ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)≤(w:ℝ)) (step:{s:ℝ//0<s}) (mesh:(step:ℝ)=Real.sqrt (h^x)*h^par.β)
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*h^par.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:«ι»,Fintype.card (bank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ))
    (joint:ℝ) (gaussian:∀i:↥E₀.labels,∀Z⊆(R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice J w Z joint)
    (massOne:1≤mass) (hOne:h≤1)
    (scale:(w:ℝ)=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128)
    (charts:∀i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
    (spatial:let count:=∑i:«ι»,Fintype.card (bank.Label i true)
      let geom:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
      let cont:=physicalPositivePrimaryPairFee site.atlas geom p (observer stage) count par mass joint rate value
        positive (fun k=>(fees k).2)
      let grid:=physicalFrozenGridPairFee site.atlas geom p (observer stage) (fixedPrimaryMeshOrder par p) count par
        mass joint rate value positive (fun k=>(fees k).2)
      (cont+2*grid)*(Real.sqrt (h^x)/(w:ℝ))^(p+1)≤εobs*h^(9/8:ℝ)) :
    let d:=Real.sqrt (h^x)
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p scalar par band i d step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    ∀o:«ι»,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
      ∀z∈site.obs o,∀k≤observer stage,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((2*εobs*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((εobs*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro d prim atoms
  let count:=∑i:«ι»,Fintype.card (bank.Label i true)
  let geometry:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  let orderMesh:=fixedPrimaryMeshOrder par p
  let cont:=physicalPositivePrimaryPairFee site.atlas geometry p (observer stage) count par mass joint rate
    value positive (fun j=>(fees j).2)
  let grid:=physicalFrozenGridPairFee site.atlas geometry p (observer stage) orderMesh count par
    mass joint rate value positive (fun j=>(fees j).2)
  let material:=(d/(w:ℝ))^(p+1)
  let lattice:=((step:ℝ)/d)^orderMesh
  have gridPos:0≤grid:=zero_le_one.trans (le_max_left _ _)
  have contPos:0≤cont:=zero_le_one.trans (le_max_left _ _)
  have first:(cont+2*grid)*(d/((1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128))^(p+1)
      ≤εobs*h^(9/8:ℝ):=by rw [←scale]; exact spatial
  have costs:=fixed_primary_spatial_budget par p cont grid εobs gridPos hp hOne band first
  dsimp only at costs
  rw [←scale,←mesh] at costs
  have fine:(step:ℝ)≤d:=costs.2.1
  have both:material*cont+(material+lattice)*grid≤εobs*h^(9/8:ℝ):=costs.2.2.2
  have matPos:0≤material:=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _
  have meshPos:0≤lattice:=pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _
  have left:(material+lattice)*grid+εobs*h^(9/8:ℝ)≤2*εobs*h^(9/8:ℝ):=by
    nlinarith only [both,mul_nonneg matPos contPos]
  have right:cont*material≤εobs*h^(9/8:ℝ):=by
    nlinarith only [both,mul_nonneg (add_nonneg matPos meshPos) gridPos]
  have fit:p≤J:=by omega
  have angle:=inventory.observer_estimate (bank:=bank) par hp E₀ order p J slots fit scalar rate value mass
    positive εobs fees counted trace values w bumps siteSmall one sources x band admitted floor within
    step fine arity layout packets reserve
  have components:=E₀.charged_grid_component_jets_of_site_atoms R order p (observer stage) J orderMesh
    shape scalar count (fun i=>counted i.val) (fun i=>(values i.val).1) par band hp rate value positive
    (fun i=>(values i.val).2.1) w one bumps siteSmall mass joint massOne (fun j=>(fees j).2) step
    (2*εobs) εobs (εobs*h^(9/8:ℝ)) left right (fun i=>(values i.val).2.2.1)
    (fun i a=>(values i.val).2.2.2 a) gaussian (fun i j hj=>sources j (hj.trans fit) i)
    admitted within fine floor atoms
  have obs (o:«ι»):site.obs o⊆CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charts cover o
  have jets:=components (fun o z hz k hk=>(angle o).2 k hk z (obs o hz))
  intro o ob physical sampled leading z hz k hk u v
  exact jets o z hz (obs o hz) k hk u v

end CanonicalRadialMomentPrices

/-- Both bands read the same finite radial moment rule. The Gaussian value and all
density coefficients in this price come from the augmented source. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageMomentFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N J degree:ℕ) (slow joint angular coord:ℝ) : ℝ :=
  let count:=∑o:«ι»,Fintype.card (anchors.Label o true)
  physicalMomentPairFee atlas geometry p N degree count par quote.λ
    (radialMaterialValueFee n r quote.gaussianValue) anchors.productMassFee angular coord
    quote.numbers.2.2.2.2.2.2.2.2.1 (quote.radialStageSourceFees geometry stage J slow joint)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_stage_moment_entry
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N J degree:ℕ) (slow joint angular coord:ℝ) (eps:ℝ) (positive:0<eps) :
    ∃cap>0,cap≤1 ∧ ((9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤cap→
      (r*h^par.β)^(degree+1)*quote.radialStageMomentFee geometry par p N J degree slow joint angular coord
        ≤eps*h^(9/8:ℝ) ∧ ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128) := by
  classical
  by_cases gap:(9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β
  · obtain ⟨cap,hcap,one,paid⟩:=exists_fixed_moment_pair_entry atlas geometry par p N degree
      (∑o:«ι»,Fintype.card (anchors.Label o true)) r quote.λ (radialMaterialValueFee n r quote.gaussianValue)
      anchors.productMassFee angular coord quote.numbers.2.2.2.2.2.2.2.2.1 (δpos.le.trans δsmall)
      (quote.radialStageSourceFees geometry stage J slow joint) eps positive gap
    exact ⟨cap,hcap,one,fun _=>paid⟩
  · exact ⟨1,zero_lt_one,le_rfl,fun h=>False.elim (gap h)⟩

/-- Spatial lattice and continuum prices for the actual dilated Gaussian menu. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialSpatialSourcePrice
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N J:ℕ) (slow joint:ℝ) : ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let value:=radialMaterialValueFee n r quote.gaussianValue
  let gaussian:=radialMaterialJointFee n J r quote.gaussianValue joint
  let prices:=quote.radialStageSourceFees geometry stage J slow joint
  let hp:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  physicalPositivePrimaryPairFee atlas geometry p N count par anchors.productMassFee gaussian quote.λ value
      hp (fun k=>(prices k).2) +
    2*physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
      anchors.productMassFee gaussian quote.λ value hp (fun k=>(prices k).2)

/-- A single numerical receipt pays the angular, spatial and width estimates for both physical bands. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialPrimaryBudget
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N J degree:ℕ) (slow joint angular coord eps h:ℝ) : Prop :=
  (r*h^par.β)^(degree+1)*quote.radialStageMomentFee geometry par p N J degree slow joint angular coord
    ≤eps*h^(9/8:ℝ) ∧
  ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
    let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
    let d:=Real.sqrt (h^x)
    quote.radialSpatialSourcePrice geometry par p N J slow joint*(d/w)^(p+1)≤eps*h^(9/8:ℝ) ∧ d≤w

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_primary_moment_entry
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (N J degree:ℕ) (slow joint angular coord eps:ℝ) (positive:0<eps) :
    let p:=nativeGridFeedbackDepth n stage-520
    ∃cap>0,cap≤1 ∧ ((9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤cap→
      quote.RadialPrimaryBudget geometry par p N J degree slow joint angular coord eps h) := by
  intro p
  let K:=quote.radialSpatialSourcePrice geometry par p N J slow joint
  have one:1≤K:=by
    dsimp only [K,OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialSpatialSourcePrice]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))))
  obtain ⟨space,hspace,_,spend⟩:=exists_fixed_positive_primary_entry n stage par K eps one positive
  obtain ⟨angle,hangle,small,marks⟩:=quote.radial_stage_moment_entry geometry par p N J degree
    slow joint angular coord eps positive
  refine ⟨min space angle,lt_min hspace hangle,(min_le_right _ _).trans small,?_⟩
  intro gap h hp paid
  refine ⟨(marks gap h hp (paid.trans (min_le_right _ _))).1,?_⟩
  exact spend h hp (paid.trans (min_le_left _ _))


/-- The initial angular cap is fixed by the quoted density table and Gaussian derivative
prices before choosing the held strength, correction request or installed map. -/
noncomputable def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) : ℝ :=
  let buy:=anchors.fixed_moment_jet_costs cash degree observer
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let hp:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  min (originalChargedMeshCap atlas geometry 0)
    (exists_fixed_moment_pair_entry atlas geometry par (nativeGridFeedbackDepth n 0-520) (observer 0) (degree 0) count
    r quote.λ quote.gaussianValue anchors.productMassFee (buy.choose_spec.2.2.choose 0) buy.choose hp
    (δpos.le.trans δsmall) (quote.solvedSourceFees geometry) tolerance ht gap).choose

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap_pos
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) :
    0<quote.initialMomentCap geometry par degree observer cash tolerance ht gap := by
  let pay:=anchors.fixed_moment_jet_costs cash degree observer
  let hp:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  refine lt_min (originalChargedMeshCap_spec atlas geometry 0).1 ?_
  exact (exists_fixed_moment_pair_entry atlas geometry par (nativeGridFeedbackDepth n 0-520) (observer 0)
    (degree 0) (∑i:«ι»,Fintype.card (anchors.Label i true)) r quote.λ quote.gaussianValue anchors.productMassFee
    (pay.choose_spec.2.2.choose 0) pay.choose hp (δpos.le.trans δsmall) (quote.solvedSourceFees geometry)
    tolerance ht gap).choose_spec.1

/-- The very same first amplitude delivered by the initial angular purchase also
fits the atlas comparison collar and the inner half of the bought phase ball. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap_mesh
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) :
    let cmp:=original_charged_chart_displacement atlas geometry
    let δ:=cmp.choose
    let A:=cmp.choose_spec.2.choose
    ∀h:ℝ,0<h→h≤quote.initialMomentCap geometry par degree observer cash tolerance ht gap→
      let b:=Real.sqrt (h^blockExponent 0)
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  intro cmp δ A h hp admitted
  exact (originalChargedMeshCap_spec atlas geometry 0).2.2.2 h hp (admitted.trans (min_le_left _ _))

/-- On the original correction history the initial angular cap pays the two physical
components at stage zero. Every successor uses its own upper bound before choosing
the material centers. Corrected angular packets may then vary independently by site. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_moment_primary_stages
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (cash:anchors.PrepaidGaussianBounds 3)
    (laws_eq:laws=fun _ _ k=>(volume:Measure (NativeMarkSource 96 k)))
    (bodies_eq:bodies=fun _ _ k=>nativeSamplingUnitBall k)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (chartId:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀k,PhysicalFeedbackParameters n k) (degree slots:ℕ→ℕ)
    (gap:∀k,(9/8:ℝ)<((degree k+1:ℕ):ℝ)*(parAt k).β) (tolerance:ℕ→ℝ) (tolPos:∀k,0<tolerance k) :
  let observer:=fun k=>quarticFeedbackBase (blocks.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
  let pAt:=fun k=>nativeGridFeedbackDepth n k-520
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let entry:=quote.initialMomentCap geometry (parAt 0) degree observer cash (tolerance 0) (tolPos 0) (gap 0)
  ∀request:ℕ→ℝ,∀guard:ℝ,∀ hg:0<guard,installedQuarticAmplitude atlas blocks request guard hg≤entry →
    quote.SpatialPrimaryStages (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth)
      (blocks:=blocks) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (fun k v=>r*v^(parAt k).β) smoothFout geometry request guard hg slopePos slopeOne parAt tolerance →
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (fun _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ k=>nativeSamplingUnitBall k) (r*state.amplitude^(parAt stage).β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^(parAt stage).β) quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          let step:{v:ℝ//0<v}:=⟨d*state.amplitude^par.β,
            mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
              (Real.rpow_pos_of_pos state.positive _)⟩
          let prim:=fun i=>E₀.chargedGridPrimary R order p scalar par band i d step
          ∀ packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
              NativeFixedMomentPacket (R i.val).packet.arity (degree stage) (slots stage),
            let atoms:=fun i l=>E₀.fixedSiteMomentAtoms R order (degree stage) (slots stage) i (packets i l)
            ∀o:«ι»,let ob:=site.chart o
              let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
              let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
              let leading:=chartTensorField ob site.demand.val-chartTensorField ob
                (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
              ∀z∈site.obs o,∀k≤N,∀u v:Model,
                Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                  ((2*tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
                Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                  ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  subst laws
  subst bodies
  intro observer pAt count entry
  have positive:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  let source:=anchors.fixed_moment_jet_costs cash degree observer
  let coord:=source.choose
  let cost:=source.choose_spec.2.2.choose
  have coordOne:=source.choose_spec.1
  have coords:=source.choose_spec.2.1
  have gaussian:=source.choose_spec.2.2.choose_spec
  let reserve:=fun (k:ℕ) (fees:ℕ→ℝ×ℝ)=>
    physicalMomentPairFee atlas geometry (pAt k) (observer k) (degree k) count (parAt k) quote.λ
      quote.gaussianValue anchors.productMassFee (cost k) coord positive fees
  have buy(k:ℕ)(fees:ℕ→ℝ×ℝ):=exists_fixed_moment_pair_entry atlas geometry (parAt k) (pAt k) (observer k)
    (degree k) count r quote.λ quote.gaussianValue anchors.productMassFee (cost k) coord positive
    (δpos.le.trans δsmall) fees (tolerance k) (tolPos k) (gap k)
  have payFirst:=(buy 0 (quote.solvedSourceFees geometry)).choose_spec.2.2
  intro request guard hg admittedFirst original grades lossAt orders
  obtain ⟨slow,jointCost,same,select⟩:=original
  let costs:=fun k=>quote.stageSourceFees geometry k (orders k) (slow k) (jointCost k)
  choose cap capPos capOne pay using fun k=>buy k (costs k)
  refine ⟨slow,jointCost,same,?_⟩
  intro ceiling hceil
  obtain ⟨slot,belongs,points⟩:=select (fun k=>min (cap k) (ceiling k)) (fun k=>lt_min (capPos k) (hceil k))
  refine ⟨slot,belongs,?_⟩
  intro centers
  obtain ⟨small,caps,hcaps,capsZero,unchanged,below,table,run⟩:=points centers
  refine ⟨small,caps,hcaps,capsZero,unchanged,fun k hk=>(below k hk).trans (min_le_right _ _),table,?_⟩
  intro stage state standard init exit low phase wave par J fee site t own
  obtain ⟨R,E₀,widths,bumps,admits,layout,hw,roomsAt,targets⟩:=run stage state standard init exit low phase wave
  refine ⟨R,E₀,widths,bumps,admits,fun xm=>⟨(layout xm).1,(layout xm).2.1⟩,hw,roomsAt,?_⟩
  intro order target G
  obtain ⟨jets,floors,bands⟩:=targets order
  refine ⟨jets,floors,?_⟩
  intro depth p N x band d step prim packets
  let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
  have shape:p≤J:=by
    change depth-520≤(blocks.block (stage+1)).grade+(depth-520)+3+2*(depth+1)+3
    omega
  have widthValue:(w:ℝ)=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128:=by
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))/128=_
    rw [show blockExponent stage/2-par.β-(blockExponent stage/640-par.β)=blockExponent stage/2-blockExponent stage/640 by ring]
  have wOne:(w:ℝ)≤1:=by
    rw [widthValue]
    have le:=Real.rpow_le_one state.positive.le state.small.le
      (show 0≤blockExponent stage/2-blockExponent stage/640 by linarith only [blockExponent_pos stage])
    linarith only [le]
  have paid:(r*state.amplitude^par.β)^(degree stage+1)*reserve stage fee≤tolerance stage*state.amplitude^(9/8:ℝ) ∧ d≤(w:ℝ):=by
    rw [widthValue]
    by_cases zero:stage=0
    · subst stage
      have firstFees:costs 0=quote.solvedSourceFees geometry:=same.1
      have current:=payFirst state.amplitude state.positive (init.trans (admittedFirst.trans (min_le_right _ _)))
      exact ⟨by simpa only [reserve,show fee=quote.solvedSourceFees geometry from firstFees] using current.1,current.2 x band⟩
    · have last:state.amplitude≤cap stage:=exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans ((below stage zero).trans (min_le_left _ _))))
      have current:=pay stage state.amplitude state.positive last
      exact ⟨current.1,current.2 x band⟩
  have rulePrice(i:↥E₀.labels)(m:ℕ)(hm:m≤N):(R i.val).packet.FrozenMomentResponses (degree stage) m (cost stage) coord:=by
    have coordinate:=coords (R i.val).packet.count (layout i.val).1 (R i.val).packet.arity (layout i.val).2.1
    exact ((layout i.val).2.2 (degree stage) m (cost stage) coord ((gaussian stage).2 m hm) coordOne
      coordinate.1 coordinate.2 (fun _ _ hz=>hz)).1
  have fine:(step:ℝ)≤d:=by
    change d*state.amplitude^par.β≤d
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.rpow_le_one state.positive.le state.small.le par.beta_pos.le)
  exact E₀.fixed_site_moment_primary_return R order p N J (degree stage) (slots stage) count shape scalar par band state.positive
    quote.λ quote.gaussianValue anchors.productMassFee (cost stage) coord positive
    (mul_nonneg (δpos.le.trans δsmall) (Real.rpow_nonneg state.positive.le _)) (fun i=>(layout i.val).1)
    (fun i=>(roomsAt i.val).1) (fun i=>(roomsAt i.val).2.1) (fun i=>(roomsAt i.val).2.2.1.1)
    (fun i=>(roomsAt i.val).2.2.1.2) rulePrice w bumps small step paid.2 wOne fine (admits order x band) fee
    (fun i a k hk=>(jets k (hk.trans shape) i).2 a)
    (fun i a z=>by
      rw [E₀.actualStrength_eq R order p scalar i a d z]
      exact floors p shape x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a z)
    (observed_inside_physical_source site chart chartId cover) _ _ _ paid.1 (bands x band).2 packets

/-- A fixed corrected moment layout is chosen for each *actual* stage exponent,
before the Gaussian history is requested.  The count includes the spatial lattice
as well as the angular primaries in each occupied sheet. -/
def OriginalTerminalTemplates.Anchors.SpatialMomentStageHistory
    (geometry:MixedPriceGeometry atlas) (order:ℕ→ℕ)
    (use:(∀k,PhysicalFeedbackParameters n k)→(ℕ→ℝ)→Prop)
    (atLayout:Option ((ℕ→ℕ)→(∀k,PhysicalFeedbackParameters n k)→Prop):=none) : Prop :=
  ∀ {Idx Norm:Type} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup Norm] [NormedSpace ℝ Norm]
    (βbasis:Module.Basis Idx ℝ (StrongDual ℝ Model)) (basis:Module.Basis Idx ℝ Norm)
    (rates:ℕ→Fin 3→MixedInverseRates) (raw:ℕ→NativeGridSeedCosts) (required:ℕ→ℝ),
    let par:=fun k=>pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ βbasis basis atlas geometry k (order k) (rates k)
      (spatialMomentGaussianSeedCosts (raw k) atlas geometry k (order k) 1 1 1 1 1 1)
    let sheets:=∑i:«ι»,Fintype.card (anchors.Label i true)
    let multiplicity:=physicalMaterialOverlap (n:=n) M «ι»*sheets
    ∃ degree slots:ℕ→ℕ,∃ amplitude rejection:ℕ→ℝ,
      (∀k,0<degree k ∧ required k<((degree k+1:ℕ):ℝ)*(par k).β ∧
        0<slots k ∧ 0<amplitude k ∧ 0<rejection k ∧
        (∀m≤sheets,∀arity:Fin m→ℕ,(∀j,arity j≤anchors.momentArityBound) →
          NativeMomentStrataAt arity (degree k) (slots k) (rejection k) ∧
            Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt (slots k)≤amplitude k) ∧
        (∀cost≥0,∀ tolerance>0,∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
          cost*(r*h^(par k).β)^(degree k+1)≤tolerance*h^(9/8:ℝ)) ∧
        ∀ mass intensity shape frequency:ℝ≥0,
          pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ βbasis basis atlas geometry k (order k) (rates k)
            (spatialMomentGaussianSeedCosts (raw k) atlas geometry k (order k) multiplicity (slots k)
              mass intensity shape frequency)=par k) ∧
      match atLayout with
      | none=>use par (fun k=>(par k).β)
      | some spend=>use par (fun k=>(par k).β) ∧ spend degree par

private theorem OriginalTerminalTemplates.Anchors.spatial_moment_stage_history
    (geometry:MixedPriceGeometry atlas) (order:ℕ→ℕ)
    (use:(∀k,PhysicalFeedbackParameters n k)→(ℕ→ℝ)→Prop)
    (buy:∀ par:∀k,PhysicalFeedbackParameters n k,∀ σ:ℕ→ℝ,(∀k,0≤σ k)→use par σ) :
    ∀spend:(ℕ→ℕ)→(∀k,PhysicalFeedbackParameters n k)→Prop,
      (∀deg par,(∀k,(9/8:ℝ)<((deg k+1:ℕ):ℝ)*(par k).β)→spend deg par) →
      anchors.SpatialMomentStageHistory geometry order use (some spend) := by
  classical
  intro spend extra Idx Norm fidx didx nrm space βbasis basis rates raw required par sheets multiplicity
  have degreeAt(k:ℕ):=original_spatial_moment_degree_before_count (Key₁:=ℕ⊕ℕ) (codim₁:=qFrame)
    j₀ βbasis basis atlas geometry k (order k) (rates k) (raw k) (max (required k) 2)
  choose degree positive enough agrees using degreeAt
  choose slots slotPos amplitude ampPos rejection rejectPos law using
    fun k:ℕ=>anchors.initial_fixed_moment_packets (degree k)
  have gap(k:ℕ):(9/8:ℝ)<((degree k+1:ℕ):ℝ)*(par k).β:=
    (show (9/8:ℝ)<2 by norm_num).trans_le ((le_max_right _ _).trans (enough k).le)
  refine ⟨degree,slots,amplitude,rejection,?_,buy par _ (fun k=>(par k).beta_pos.le),extra degree par gap⟩
  intro k
  exact ⟨positive k,(le_max_left _ _).trans_lt (enough k),slotPos k,ampPos k,rejectPos k,law k,
    fun cost hcost tolerance ht=>angular_moment_entry (degree k) (δpos.le.trans δsmall) hcost ht
      ((show (9/8:ℝ)<2 by norm_num).trans_le ((le_max_right _ _).trans (enough k).le)),
    fun mass intensity shape frequency=>
      agrees k multiplicity (slots k) mass intensity shape frequency⟩

/-- The first positive spatial return retains the same sampled room, amplitude and angular layout throughout the installed history. -/
def OriginalFixedAngularSpatialInstallation {tol:ℝ} (samplingRadius:ℝ) (allowCap:Bool:=false) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ degree:ℕ,∃ slots:ℕ,0<slots ∧ ∃ amplitudeBound>0,
      let layouts:=∀ k:ℕ,k≤∑i:«ι»,Fintype.card (bank.Label i true) →
        ∀ arity:Fin k→ℕ,(∀ j,arity j≤bank.momentArityBound) →
          NativeMomentStrata arity degree slots ∧ Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitudeBound
      (if allowCap then layouts ∧ ∃ rejection>0,∀ k≤∑i:«ι»,Fintype.card (bank.Label i true),
         ∀ arity:Fin k→ℕ,(∀ j,arity j≤bank.momentArityBound) →
           NativeMomentStrataAt arity degree slots rejection else layouts) ∧
      let purchase:=fun (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle tolerance:ℕ→ℝ) (K upperBound:ℝ)=>
         let par:=parAt 0
         ∃ taylorEntry>0,(if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1) ∧
           (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
             let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
             K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance 0*h^(9/8:ℝ) ∧
             quote.spatialSourcePrice geometry par p N quote.initialJointFee sheetFees*(Real.sqrt (h^x)/w)^(p+1)≤tolerance 0*h^(9/8:ℝ) ∧
             Real.sqrt (h^x)≤w) ∧
         let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
         ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
           (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
           (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
             (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
             quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
         ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
         ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
           let initial:=weightInitialAllowance request mc
           let hp:=weightInitialAllowance_pos req mcPos
           let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
           let h₀ := installedQuarticAmplitude atlas chosen initial room positive
           (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
             ∀ budget:ℕ→ℝ,budget 0=initial 0 →
               installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
               ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                 amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                 128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
             ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
             ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
             ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
               (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
               (1+32) Λ geometricEntry H maxμ ∧
             ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
             ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
             ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
               ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
               ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
               quote.SpatialPrimaryWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                 (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                 (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                 (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                 geometry parAt (fun k h=>samplingRadius*h^(σangle k)) tolerance μpos μone initial hp room positive
                   L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      let use:=fun (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) =>
       ∀ tolerance:ℕ→ℝ,(∀stage,0<tolerance stage) → ∀K:ℝ,0≤K→
       let accept:=purchase parAt σangle tolerance K
       if allowCap then ∀ upperBound>0,accept upperBound else accept 1
      let scheduled:=fun (deg:ℕ→ℕ) (parAt:∀k,PhysicalFeedbackParameters n k)=>
        ∀tolerance:ℕ→ℝ,∀tpos:∀k,0<tolerance k,∀K:ℝ,0≤K→∀funded:bank.PrepaidGaussianBounds 3,
          ∀gap:(9/8:ℝ)<((deg 0+1:ℕ):ℝ)*(parAt 0).β,
          let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
          let first:=quote.initialMomentCap geometry (parAt 0) deg observer funded (tolerance 0) (tpos 0) gap
          purchase parAt (fun k=>(parAt k).β) tolerance K first
      let general:=∀parAt:∀stage,PhysicalFeedbackParameters n stage,∀σangle:ℕ→ℝ,
        (∀stage,0≤σangle stage)→use parAt σangle
      if allowCap then general ∧ bank.SpatialMomentStageHistory geometry
        (fun k=>(chosen.block (k+1)).grade) use (some scheduled) else general

include hh rawSmooth in
theorem OriginalFixedMomentSamplingAt.fixed_angular_spatial_installation
    {tol:ℝ} (sample:OriginalFixedMomentSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) (allowCap:Bool:=false)
    : OriginalFixedAngularSpatialInstallation (allowCap:=allowCap) (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (allowCap:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro degree
  obtain ⟨slots,slotsPos,densityBound,hbound,layouts⟩:=bank.initial_fixed_moment_layouts degree
  refine ⟨slots,slotsPos,densityBound,hbound,?_⟩
  change _ ∧ _
  constructor
  · cases allowCap
    · exact layouts
    · obtain ⟨rejection,positive,all⟩:=finite_native_moment_rejection _ _ degree slots
        (fun k hk arity ha=>(layouts k hk arity ha).1)
      exact ⟨layouts,rejection,positive,all⟩
  intro purchase use scheduled general
  suffices spent:general by
    cases allowCap
    · exact spent
    · refine ⟨spent,bank.spatial_moment_stage_history geometry (fun k=>(chosen.block (k+1)).grade) use spent scheduled ?_⟩
      intro deg params _ tolerances tpos K hK funded gap observer first
      exact spent params (fun k=>(params k).β) (fun k=>(params k).beta_pos.le) tolerances tpos K hK first
        (quote.initialMomentCap_pos geometry (params 0) deg observer funded (tolerances 0) (tpos 0) gap)
  intro parAt σangle nonnegative tolerance positiveTolerance K hK accept
  suffices paid:∀ upperBound>0,accept upperBound by
    cases allowCap
    · exact paid 1 zero_lt_one
    · exact paid
  intro upperBound upperPos par
  let eps:=tolerance 0
  have heps:0<eps:=positiveTolerance 0
  let p:=nativeGridFeedbackDepth n 0-520
  let N:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
  let calibrated:=quote.spatialSourcePrice geometry par p N quote.initialJointFee (quote.solvedSourceFees geometry)
  obtain ⟨taylor,hTaylor,capBound,ratios,first⟩:=entries par (max K calibrated) (min eps 1)
    (hK.trans (le_max_left _ _)) (lt_min heps zero_lt_one) upperBound upperPos
  have taylorOne:taylor≤1:=capBound.trans (min_le_left _ _)
  have limit:if allowCap then taylor≤min 1 upperBound else taylor≤1:=by
    cases allowCap
    · exact taylorOne
    · exact capBound
  have actual (h:ℝ) (hh:0<h) (used:h≤taylor) (x:ℝ)
      (band:x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) :
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      K*(Real.sqrt (h^x)/w)^(p+1)≤eps*h^(9/8:ℝ) ∧
      calibrated*(Real.sqrt (h^x)/w)^(p+1)≤eps*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w := by
    intro w
    have hw:0<w:=by dsimp only [w]; positivity
    have nonneg:0≤(Real.sqrt (h^x)/w)^(p+1):=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le) _
    have spent:=ratios h hh used x band
    have powerNN:=Real.rpow_nonneg hh.le (9/8:ℝ)
    have relaxed:=spent.trans (mul_le_mul_of_nonneg_right (min_le_left eps 1) powerNN)
    have one:1≤calibrated:=quote.one_le_spatialSourcePrice geometry par p N quote.initialJointFee (quote.solvedSourceFees geometry)
    have size:(Real.sqrt (h^x)/w)^(p+1)≤1:=calc
      _≤max K calibrated*(Real.sqrt (h^x)/w)^(p+1):=le_mul_of_one_le_left nonneg (one.trans (le_max_right _ _))
      _≤min eps 1*h^(9/8:ℝ):=spent
      _≤1:=by
        have low:=mul_le_mul_of_nonneg_right (min_le_right eps 1) powerNN
        rw [one_mul] at low
        exact low.trans (Real.rpow_le_one hh.le (used.trans taylorOne) (by norm_num))
    have ratio:Real.sqrt (h^x)/w≤1:=by
      by_contra! larger
      exact (not_lt_of_ge size) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans relaxed,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans relaxed,(div_le_one hw).1 ratio⟩
  refine ⟨taylor,hTaylor,limit,actual,?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=first
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.fixed_spatial_primary_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt σangle nonnegative tolerance positiveTolerance
    μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _))
    (fun h hh bound x band=>(actual h hh (bound.trans (numeric.2.2.2.1.trans (min_le_right _ _))) x band).2) windows

/-- The installed history with the augmented angular and radial source at every material point.
For each prescribed degree, the positive strata and their velocity allowance precede the first
amplitude. The density entry uses the actual radial Gaussian costs on both bands. -/
/-- The receiver consumes the original determinant allowance at this stage. -/
def OriginalChargedRowReturnAt {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ//0<s}) (h:ℝ) : Prop :=
  h≤originalChargedGridRowCap par C ∧
  let e:=blockExponent stage
  let w:=33*h^(e/2-e/640)/128
  ∀Δ x:ℝ,h^par.detLoss≤(C:ℝ)*Δ → (x=e ∨ x=e+2*par.β) →
    0<w ∧ w≤1 ∧ Real.sqrt (h^x)≤w ∧ Real.sqrt (h^x)/w≤Δ/2

private theorem originalChargedRowReturnAt_of_cap {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ//0<s}) {h:ℝ} (hp:0<h) (cap:h≤originalChargedGridRowCap par C) :
    OriginalChargedRowReturnAt par C h :=
  ⟨cap,(originalChargedGridRowCap_spec par C).2.2 h hp cap⟩

/-- The two numerical entries used by one stage. The first quoted source costs are
available before the first amplitude. At a positive stage the same functions read
the source costs supplied to the original successor-budget callback. -/
structure RegisteredRadialCharges where
  transferFee : ℕ → ℝ → ℝ → ℝ → ℝ≥0
  tolerance : ℕ → ℝ → ℝ → ℝ → {v:ℝ // 0<v}
  clusterEntry : ℕ → ℝ → ℝ → ℝ → {v:ℝ // 0<v}

private def trivialRadialCharges : RegisteredRadialCharges :=
  ⟨fun _ _ _ _=>0,fun _ _ _ _=>⟨1,one_pos⟩,fun _ _ _ _=>⟨1,one_pos⟩⟩

noncomputable def RegisteredRadialCharges.cap (charge:RegisteredRadialCharges) {L₁:Type*} [Fintype L₁]
    (atlas:BufferedScalarAtlas L₁ n M) (geometry:MixedPriceGeometry atlas)
    {k:ℕ} (par:PhysicalFeedbackParameters n k) (slow joint eps:ℝ) : {v:ℝ // 0<v} :=
  let chart:=original_charged_chart_displacement_near atlas geometry
  let fee:=charge.transferFee k slow joint eps
  let tol:=charge.tolerance k slow joint eps
  let cluster:=charge.clusterEntry k slow joint eps
  let paid:=exists_charged_lattice_reference_entry_with_span par chart.choose_spec.2.choose
    chart.choose fee tol chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property tol.property
  ⟨min (cluster:ℝ) paid.choose,lt_min cluster.property paid.choose_spec.1⟩

theorem RegisteredRadialCharges.cap_iff (charge:RegisteredRadialCharges) {L₁:Type*} [Fintype L₁]
    (atlas:BufferedScalarAtlas L₁ n M) (geometry:MixedPriceGeometry atlas)
    {k:ℕ} (par:PhysicalFeedbackParameters n k) (slow joint eps h:ℝ) :
    let chart:=original_charged_chart_displacement_near atlas geometry
    let fee:=charge.transferFee k slow joint eps
    let tol:=charge.tolerance k slow joint eps
    h≤(charge.cap atlas geometry par slow joint eps:ℝ) ↔
      h≤(charge.clusterEntry k slow joint eps:ℝ) ∧
      h≤(exists_charged_lattice_reference_entry_with_span par chart.choose_spec.2.choose
        chart.choose fee tol chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property tol.property).choose :=
  le_min_iff

/-- The collision, displacement and two-band count estimates are priced on the
same material atlas. The degree and the positive masses come from the fixed
book. All later grid counts leave the calibrated exponents unchanged. -/
theorem exists_calibrated_radial_charges {codim₁:ℕ} {Idx F₁:Type*}
    [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual:Module.Basis Idx ℝ (StrongDual ℝ Model)) (normal:Module.Basis Idx ℝ F₁)
    (geometry:MixedPriceGeometry atlas) (grade:ℕ→ℕ) (rates:ℕ→Fin 3→MixedInverseRates)
    (costs:ℕ→NativeGridSeedCosts) (dᵥ:ℕ) (exponent:{v:ℝ//0<v}) (ε₀:ℝ) (thin:0<ε₀)
    (sheets:ℕ) (slots:ℕ→ℕ) (reserve:ℕ→{v:ℝ≥0//0<v})
    (ordinary mixed transfer:ℕ→ℝ→ℝ→ℝ→ℝ≥0) (tolerance:ℕ→ℝ→ℝ→ℝ→{v:ℝ//0<v}) :
    let chart:=original_charged_chart_displacement_near atlas geometry
    let A:=chart.choose_spec.2.choose
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let dim:=fun _:Unit=>dᵥ
    let power:=fun _:Unit=>exponent
    let par:=fun k=>pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) j₀ dual normal atlas geometry k (grade k) (rates k)
      (calibratedSpatialMomentGaussianSeedCosts (costs k) atlas geometry k (grade k) 1 1 dim power 1 1 1 1)
    ∃charge:RegisteredRadialCharges,charge.transferFee=transfer ∧ charge.tolerance=tolerance ∧
      ∀k,(∀N nodes:ℕ,∀mass intensity shape frequency:ℝ≥0,
         pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) j₀ dual normal atlas geometry k (grade k) (rates k)
           (calibratedSpatialMomentGaussianSeedCosts (costs k) atlas geometry k (grade k) N nodes dim power
             mass intensity shape frequency)=par k) ∧
        ∀slow joint eps h:ℝ,0<h→h≤(charge.cap atlas geometry (par k) slow joint eps:ℝ) →
          let e:=blockExponent k
          let δ:=chart.choose
          let μ:=tolerance k slow joint eps
          let fee:=transfer k slow joint eps
          let halo:=span*h^(e/2-(par k).β)
          let w:=33*h^(e/2-e/640)/128
          let x:=fun t:Fin 2=>if t=0 then e else e+2*(par k).β
          let step:=fun t=>Real.sqrt (h^(x t))*h^(par k).β
          let c:=⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M «ι»*sheets*slots k:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
          let one:=(ordinary k slow joint eps:ℝ)*h^((par k).η-(par k).β)
          let two:=(mixed k slow joint eps:ℝ)*h^((exponent:ℝ)*(par k).η-2*(dᵥ:ℝ)*(par k).β)
          h≤(exists_charged_lattice_reference_entry_with_span (par k) A δ fee μ
            chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property μ.property).choose ∧
          h^((par k).η/2)<ε₀ ∧ 0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧
            Real.exp 1*(one/((reserve k).val:ℝ)+two/((reserve k).val:ℝ)^2)*
              ((4*(Fintype.card (Option (Fin 4→Fin 3))*c^4):ℕ)+1:ℝ)<1 := by
  classical
  intro chart A span dim power par
  have hA:0≤A:=zero_le_one.trans chart.choose_spec.2.choose_spec.1
  have nonneg:0≤span:=by dsimp only [span]; positivity
  let radius:ℝ≥0:=⟨span,nonneg⟩
  let quoted (k:ℕ) (slow joint eps:ℝ):=calibrated_quartic_cluster_entry (j₀:=j₀) (codim₁:=codim₁)
    dual normal geometry k (grade k) (rates k) (costs k) dᵥ exponent ε₀ thin
    (materialClusterRoomPrice (n:=n) M «ι») sheets (slots k) radius (ordinary k slow joint eps)
    (mixed k slow joint eps) (reserve k).val (reserve k).property
  let charge:RegisteredRadialCharges:=⟨transfer,tolerance,fun k slow joint eps=>
    ⟨(quoted k slow joint eps).2.choose,(quoted k slow joint eps).2.choose_spec.1⟩⟩
  refine ⟨charge,rfl,rfl,?_⟩
  intro k
  refine ⟨(quoted k 0 0 1).1,?_⟩
  intro slow joint eps h pos paid e δ μ fee halo w x step c one two
  have jointBound:=(charge.cap_iff atlas geometry (par k) slow joint eps h).mp paid
  exact ⟨jointBound.2,(quoted k slow joint eps).2.choose_spec.2.2 h pos jointBound.1⟩

def radialChargeRequest (registered:Bool) (P:RegisteredRadialCharges→Prop) : Prop :=
  if registered then ∀c,P c else P trivialRadialCharges

private theorem radialChargeRequest_of_all (registered:Bool) {P:RegisteredRadialCharges→Prop}
    (proved:∀c,P c) : radialChargeRequest registered P := by
  cases registered
  · exact proved trivialRadialCharges
  · exact proved

def registeredReturnAt (registered:Bool) (entry h:ℝ) (P:Prop) : Prop :=
  if registered then h≤entry ∧ P else P

private theorem registeredReturnAt_of_le (registered:Bool) {entry h:ℝ} {P:Prop}
    (small:h≤entry) (paid:P) : registeredReturnAt registered entry h P := by
  cases registered
  · exact paid
  · exact ⟨small,paid⟩

def OriginalRadialPrimaryInstallationFor (registered:Bool) {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∀ costs:ℕ→NativeGridSeedCosts,
      let detPrice:=fun k=>commonMaterialDeterminantPrice (costs k).determinant
      radialChargeRequest registered (fun charges=>
      let entry:=fun k slow joint eps=>(charges.cap atlas geometry (parAt k) slow joint eps:ℝ)
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          taylorEntry≤originalChargedGridRowCap par (detPrice 0) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee quote.initialJointFee
            (angular 0) coord tolerance h) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          ((0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧
            (∀h:ℝ,0<h→h≤h₀→registeredReturnAt registered
              (entry 0 quote.initialSlowFee quote.initialJointFee tolerance) h (OriginalChargedRowReturnAt par (detPrice 0) h)) ∧
            ((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤h₀→
              quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee
                quote.initialJointFee (angular 0) coord tolerance h)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithRowPrices (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 registeredReturnAt registered (entry k slow joint eps) h (OriginalChargedRowReturnAt parₖ (detPrice k) h) ∧
                 ((9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   quote.RadialPrimaryBudget geometry parₖ (depthₖ-520) (observer k) orders (degrees k)
                     slow joint (angular k) coord eps h))) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound)

def OriginalRadialPrimaryInstallationWithRowPrices {tol:ℝ} (r:ℝ) : Prop :=
  OriginalRadialPrimaryInstallationFor false (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
    (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r

def OriginalRadialDensityInstallationWithRowPrices {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      let angularFee:=quote.radialStageMomentFee geometry par p N J (degrees 0)
        quote.initialSlowFee quote.initialJointFee (angular 0) coord
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          (r*h^par.β)^(degrees 0+1)*angularFee≤tolerance*h^(9/8:ℝ) ∧
          ∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
            Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithRowPrices (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 (9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   (r*h^parₖ.β)^(degrees k+1)*quote.radialStageMomentFee geometry parₖ
                     (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord
                   ≤eps*h^(9/8:ℝ) ∧ ∀x:ℝ,(x=blockExponent k ∨ x=blockExponent k+2*parₖ.β) →
                     Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128)) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound

def OriginalRadialDensityInstallation {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      let angularFee:=quote.radialStageMomentFee geometry par p N J (degrees 0)
        quote.initialSlowFee quote.initialJointFee (angular 0) coord
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          (r*h^par.β)^(degrees 0+1)*angularFee≤tolerance*h^(9/8:ℝ) ∧
          ∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
            Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindows (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 (9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   (r*h^parₖ.β)^(degrees k+1)*quote.radialStageMomentFee geometry parₖ
                     (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord
                   ≤eps*h^(9/8:ℝ) ∧ ∀x:ℝ,(x=blockExponent k ∨ x=blockExponent k+2*parₖ.β) →
                     Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128)) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps (registered:Bool)
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalRadialPrimaryInstallationFor registered (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol costs detPrice
  apply radialChargeRequest_of_all
  intro charges entryAt accept cap capPos
  let sourceCap:=charges.cap atlas geometry par quote.initialSlowFee quote.initialJointFee tolerance
  let shared:=min cap (sourceCap:ℝ)
  have sharedPos:0<shared:=lt_min capPos sourceCap.property
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_primary_moment_entry geometry par N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min shared (min (originalChargedGridRowCap par (detPrice 0)) (min angleCap (originalChargedMeshCap atlas geometry 0))))
    (lt_min sharedPos (lt_min (originalChargedGridRowCap_spec par (detPrice 0)).1
      (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1)))
  have bothCap:taylor≤shared:=below.trans ((min_le_right _ _).trans (min_le_left _ _))
  have referencePaid:taylor≤sourceCap:=bothCap.trans (min_le_right _ _)
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _)) (bothCap.trans (min_le_left _ _))
  have combined:taylor≤min (originalChargedGridRowCap par (detPrice 0))
        (min angleCap (originalChargedMeshCap atlas geometry 0)):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rowPaid:taylor≤originalChargedGridRowCap par (detPrice 0):=combined.trans (min_le_left _ _)
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=combined.trans (min_le_right _ _)
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,rowPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  have firstSmall:h₀≤taylor:=numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨⟨numeric,fun h pos inc=>registeredReturnAt_of_le registered
      (inc.trans (firstSmall.trans referencePaid))
      (originalChargedRowReturnAt_of_cap par (detPrice 0) pos (inc.trans (firstSmall.trans rowPaid))),
    fun gap h pos inc=>spent gap h pos (inc.trans (firstSmall.trans angularPaid))⟩,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  have purchased:=quote.fixed_radial_density_windows_with_row_prices (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_primary_moment_entry geometry (parAt k)
    (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  have rowPos:0<originalChargedGridRowCap (parAt k) (detPrice k):=
    (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
  let sourceGate:=charges.cap atlas geometry (parAt k) slow joint eps
  let common:=min (originalChargedGridRowCap (parAt k) (detPrice k)) (sourceGate:ℝ)
  refine ⟨min entryₖ common,lt_min hₖ (lt_min rowPos sourceGate.property),?_⟩
  intro h pos used
  have paid:h≤common:=used.trans (min_le_right _ _)
  exact ⟨registeredReturnAt_of_le registered (paid.trans (min_le_right _ _))
    (originalChargedRowReturnAt_of_cap (parAt k) (detPrice k) pos (paid.trans (min_le_left _ _))),
    fun gap=>angularBound gap h pos (used.trans (min_le_left _ _))⟩

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalRadialPrimaryInstallationWithRowPrices (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps false (hh:=hh)
    (rawSmooth:=rawSmooth) sample tolPos charts compact metricPos isHaar mass unitCutoff refSmooth refImm
    rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities_with_row_prices
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalRadialDensityInstallationWithRowPrices (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices (keepRows:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol angularFee accept cap capPos
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_stage_moment_entry geometry par p N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min cap (min angleCap (originalChargedMeshCap atlas geometry 0)))
    (lt_min capPos (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1))
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _))
    (below.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  have purchased:=quote.fixed_radial_density_windows_with_row_prices (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_stage_moment_entry geometry (parAt k)
    (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  exact ⟨entryₖ,hₖ,fun h hh used gap=>angularBound gap h hh used⟩

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalRadialDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol angularFee accept cap capPos
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_stage_moment_entry geometry par p N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min cap (min angleCap (originalChargedMeshCap atlas geometry 0)))
    (lt_min capPos (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1))
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _))
    (below.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  have purchased:=quote.fixed_radial_density_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_stage_moment_entry geometry (parAt k)
    (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  exact ⟨entryₖ,hₖ,fun h hh used gap=>angularBound gap h hh used⟩

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_angular_spatial_primary
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) (allowCap:Bool:=false) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalFixedAngularSpatialInstallation (allowCap:=allowCap) (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_fixed_moment_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalFixedMomentSamplingAt.fixed_angular_spatial_installation (allowCap:=allowCap) (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_primary_budgets
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalRadialPrimaryInstallationWithRowPrices (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_registered_budgets
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalRadialPrimaryInstallationFor true (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets_with_caps true (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_density_with_row_prices
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalRadialDensityInstallationWithRowPrices (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities_with_row_prices (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

include hh rawSmooth in
theorem PreferredMeasuredGaussianProgram.installed_radial_density
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalRadialDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

end FirstReachedDensity

#print axioms OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows_with_row_prices
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_row_prices
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows_with_row_prices
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps_and_row_prices
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_primary_moment_entry
#print axioms OriginalQuadraticFixedMomentSamplingAt.installed_radial_primary_budgets
#print axioms PreferredMeasuredGaussianProgram.installed_radial_primary_budgets
#print axioms RegisteredRadialCharges.cap_iff
#print axioms exists_calibrated_radial_charges
#print axioms PreferredMeasuredGaussianProgram.installed_radial_registered_budgets
#print axioms OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities_with_row_prices
#print axioms PreferredMeasuredGaussianProgram.installed_radial_density_with_row_prices
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps
#print axioms OriginalTerminalTemplates.Anchors.radial_moment_jet_costs
#print axioms OriginalTerminalTemplates.Anchors.RadialAngularInventory.observer_estimate
#print axioms OriginalTerminalTemplates.Anchors.RadialAngularInventory.primary_return_on_registered_atoms
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_stage_moment_entry
#print axioms OriginalRadialRoomTrace.moment_strata
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows
#print axioms OriginalQuadraticFixedMomentSamplingAt.installed_radial_densities
#print axioms PreferredMeasuredGaussianProgram.installed_radial_density
#print axioms PreferredMeasuredGaussianProgram.installed_fixed_flight_density
#print axioms PreferredMeasuredGaussianProgram.installed_two_band_density
#print axioms OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation
#print axioms MaterialHaarRoom.radial_product_masses
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities
#print axioms PreferredMeasuredGaussianProgram.installed_angular_spatial_primary
#print axioms OriginalFixedMomentSamplingAt.fixed_angular_spatial_installation
#print axioms OriginalTerminalTemplates.Anchors.first_quoted_density_on_run

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
