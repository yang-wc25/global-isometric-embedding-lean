import CriticalEmbedding.Coefficients.NativeWeightedMaterialHost
import CriticalEmbedding.Coefficients.NativeAngularSheetMeans
import CriticalEmbedding.Coefficients.NativeJointMarkedMean
import CriticalEmbedding.Coefficients.NativeTemplateHaarPrices
import CriticalEmbedding.Coefficients.NativeMaterialTensorPullback
import CriticalEmbedding.Coefficients.NativeOriginalAngularQuadrature
import CriticalEmbedding.Coefficients.NativeMaskedMaterialSlots
import CriticalEmbedding.Coefficients.NativeFixedMomentAngularRemainder
import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps
import CriticalEmbedding.Coefficients.NativeSquaredMaterialPartition
import CriticalEmbedding.Coefficients.NativeWeightedMaterialJets
import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import CriticalEmbedding.Coefficients.NativeKernelGraphBounds
import CriticalEmbedding.Coefficients.NativeMaterialPackingBounds
import CriticalEmbedding.Coefficients.NativePrepaidShapeElection
import CriticalEmbedding.Convergence.Smoothing.FrozenAffineFramePrice
import CriticalEmbedding.Convergence.Smoothing.MixedDerivativeTransport
import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder
import CriticalEmbedding.Convergence.Smoothing.CompactNativeTransitions
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.Convergence.PhysicalSpatialParameterElection
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import CriticalEmbedding.Endpoint.AngularTaylorCubature
import CriticalEmbedding.Coefficients.NativeGaussianFullShapeGroup
import CriticalEmbedding.Coefficients.NativeMeasuredTerminalColumns
import CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.NativeOriginalAnalyticStarts
import CriticalEmbedding.Coefficients.NativeOriginalMaterialSpectralRoom
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Endpoint.MeanSamplingAssembly
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! All funded starts of one fixed elected trajectory carry the normal
columns and the terminal jet comparison at their original polar charts. -/

noncomputable section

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

local notation "shapeRoom" rooms a order charge radius held h η late => ElectedShapeChartRoom
  («D»:=«D») (seed:=seed) (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight)
  (weak:=weak) (fields:=fields) (h:=qFrame) material (atlas.chart ((rooms).chart a)) rawSmooth order
  (Metric.closedBall (atlas.chart ((rooms).chart a) a) ((rooms).radius a/8))
  (Metric.ball (atlas.chart ((rooms).chart a) a) ((rooms).radius a/4)) charge radius held h η late

local notation "fullMenu" => physicalTerminalLabels (Hdebit ε (fun _ => 1) 1 1 1)
local notation "columnRoom" h η cost => TwoColumnRoom (n:=n) (d:=criticalDim n) (p:=criticalDim n)
  (q:=qFrame) (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2) h η cost

/-- The strengthened branch records the initial normal frame for these same column readings. -/
def purchasedPolarColumns (keepNormals : Bool) (normalData columnData : Prop) : Prop :=
  if keepNormals then normalData ∧ columnData else columnData

/-- The analytic data and every local shape jet are carried by the
same graph, positive terminal scale and family of funded starts. -/
def OriginalMeasuredShapeHistoryFor {keepNormals : Bool} (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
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
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
          ∀ a∈rooms.centers,∀ center : Model,
            let i := rooms.chart a
            let win := starts i center
            purchasedPolarColumns keepNormals
              (OriginalPolarInitialNormalsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win)
              (OriginalPolarColumnsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win) ∧
            OriginalPolarShapeJetAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) material i a center win radius

def OriginalMeasuredShapeHistory (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  OriginalMeasuredShapeHistoryFor (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl

/-- Reuse both the chosen polar seeds and the late base selector. Each
jet is read on the source chart returned with the same base. -/
theorem OriginalTightPolarHistory.spend_shape_for {keepNormals : Bool}
    (radius L₀ α₀ ax R : ℝ) (j G : ℕ) (charge fund B₀ low P column bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (one : 1≤j) (order : j+1≤G) (hx : 0≤ax) (hl : 0<low) (hc : 0≤column) (hb : 0≤bill)
    (heldPos : 0<held) (posA : 0<A)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (tiny late : ℝ) (reader threshold : ↥rooms.centers→ℝ) :
    let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
      j bCount qFrame B₀ low hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨ax,hx⟩ 2
    (∀ a,shapeRoom rooms a.1 j charge radius held (costs a) tiny late) →
    (∀ a,columnRoom (costs a) (threshold a) (reader a)) →
    τ*(2*(1+(2:ℝ))*ax)≤1 →
    (∀ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) → ∀ a : ↥rooms.centers,
      A*totalRatio τ t≤tiny ∧ cap+τ+A*totalRatio τ t≤late ∧
      A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) →
    OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl →
    OriginalMeasuredShapeHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl := by
  intro costs chartRoom columnFit ratioSize actual h
  obtain ⟨seeds,hbase⟩ := h
  refine ⟨seeds,?_⟩
  intro ceiling positive
  obtain ⟨base,narrow,unitBase,table,width,p,e,payment,doors,entrance,heightOk,first,analyticAt,axisAt,
    error₀,init,fixed,cap,oldBound,reads,starts,components⟩ := hbase ceiling positive
  refine ⟨base,narrow,unitBase,table,width,p,e,payment,doors,entrance,heightOk,first,analyticAt,axisAt,
    error₀,init,fixed,cap,oldBound,reads,starts,components,?_⟩
  intro a ha center
  let k : ↥rooms.centers := ⟨a,ha⟩
  let i := rooms.chart a
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  let F := criticalF u
  let L := A/(base:ℝ)
  have rates := paid_chart_rate_identities U (recipe held) bank F _ t τ (entry/4) A base width p e payment
  have preg := original_prefix_smooth_immersions (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (doors:=doors) refSmooth refImm regular ranged heldPos solved
    (bCount+1) le_rfl
  have past : (previousWidth base width bCount:ℝ)≤base := by
    have ind (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        let l : Fin bCount := ⟨j,by omega⟩
        rw [show j+1=l.val+1 from rfl,previousWidth_succ]
        exact (payment.ordinary_nesting l).trans (ih (by omega))
    exact ind bCount le_rfl
  have amounts := actual cap oldBound k
  obtain ⟨post,cuts⟩ := axisAt a ha
  have acquired := funded_measured_columns_and_jet_with_normals (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (q:=q)
    (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    material a center (starts i center) j one order L B₀ low (div_pos posA base.property) hl
    ⟨column,hc⟩ ⟨bill,hb⟩ ⟨ax,hx⟩ (hist i) (fees i) radius tiny late (threshold k) (reader k)
    regular ranged outer layer solved heightOk.1 preg.1 preg.2 rates.1 rates.2.1 rates.2.2.1 rates.2.2.2
    ((payment.pulse_nesting.trans past).trans unitBase) ratioSize amounts.1 amounts.2.1 amounts.2.2.1 amounts.2.2.2
    (chartRoom k) (columnFit k) (components i center) (reads i) post cuts
  cases keepNormals with
  | false => exact acquired.2
  | true => exact ⟨⟨acquired.1,acquired.2.1⟩,acquired.2.2⟩

theorem OriginalTightPolarHistory.spend_shape
    (radius L₀ α₀ ax R : ℝ) (j G : ℕ) (charge fund B₀ low P column bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (one : 1≤j) (order : j+1≤G) (hx : 0≤ax) (hl : 0<low) (hc : 0≤column) (hb : 0≤bill)
    (heldPos : 0<held) (posA : 0<A)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (tiny late : ℝ) (reader threshold : ↥rooms.centers→ℝ) :
    let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
      j bCount qFrame B₀ low hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨ax,hx⟩ 2
    (∀ a,shapeRoom rooms a.1 j charge radius held (costs a) tiny late) →
    (∀ a,columnRoom (costs a) (threshold a) (reader a)) →
    τ*(2*(1+(2:ℝ))*ax)≤1 →
    (∀ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) → ∀ a : ↥rooms.centers,
      A*totalRatio τ t≤tiny ∧ cap+τ+A*totalRatio τ t≤late ∧
      A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) →
    OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl →
    OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl := by
  exact OriginalTightPolarHistory.spend_shape_for (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
    material radius L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl
    one order hx hl hc hb heldPos posA refSmooth refImm regular ranged outer layer solved
    tiny late reader threshold

/-- Choose the corrected maps at an arbitrarily small final base width.
The early allowance also applies to the marked map after smoothing. -/
theorem elect_original_measured_shape_history_observed_for {keepNormals : Bool} (tolerance : ℝ) (hTolerance : 0<tolerance)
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
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredShapeHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,elect⟩ :=
    elect_original_prepaid_shape_history_observed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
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
  obtain ⟨ax,hx,R,hR,B₀,low,hl,P,hP,column,hc,fund,hf,hist,fees,bill,hb,
    tiny,htiny,late,hlate,reader,threshold,_,_,roomPaid,roomTwo,pick⟩ := atHeld held large
  refine ⟨ax,hx,R,hR,B₀,low,hl,P,hP,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro tcap htcap acap hacap
  obtain ⟨τ,hτ,below,t,ht,maxA,maxPos,within,fee,hfee,atA⟩ := pick tcap htcap acap hacap
  refine ⟨τ,hτ,below,t,ht,maxA,maxPos,within,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,rate,bounds,history⟩ := atA A hA
  have strong := OriginalTightPolarHistory.spend_shape_for (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
    material tolerance L α ax R shapeOrder G charge fund B₀ low P column bill hist fees held τ t A fee η u pl
    hShape (le_max_left _ _) hx.le hl hc.le hb (zero_lt_one.trans_le (hmin.trans large)) hA.1
    refSmooth refImm regular ranged outer layer solved tiny late reader threshold roomPaid roomTwo rate bounds history
  exact ⟨η,hη,u,pl,strong⟩

theorem elect_original_measured_shape_history_observed (tolerance : ℝ) (hTolerance : 0<tolerance)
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
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  exact elect_original_measured_shape_history_observed_for (keepNormals:=false)
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) material tolerance hTolerance shapeOrder hShape
    unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices

/-- Retain the numerical statement for callers using the original quartic prices. -/
theorem elect_original_measured_shape_history (tolerance : ℝ) (hTolerance : 0<tolerance)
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
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,elect⟩ := elect_original_measured_shape_history_observed
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) material tolerance hTolerance shapeOrder hShape unitCutoff refSmooth refImm regular ranged
    hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,?_⟩
  intro δ hδ small comparison velocity
  obtain ⟨chosen,ticket,after⟩ := elect δ hδ small comparison velocity
  exact ⟨chosen,ticket.prices,after⟩

/-- At these paid widths and projection doors the height certificate and
the block entrance apply to the literal terminal installed map. -/
theorem OriginalInstalledHeight.measured_embedded_start
    (correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg))
    (fullHeight : OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
      (guard:=guard) (hg:=hg) (fun x => s • height x) cb db Fout terminalWidth αt := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := fullHeight
  obtain ⟨margin,closed⟩ := heightAt hdist
  have projected : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨smooth,closed,margin,?_,correction⟩
  rw [← projected]
  exact ⟨installed,len.symm ▸ (by omega : 2≤bCount+2)⟩

/-- Original four-part shape estimates, including the registered first
table and the height certificate in the same terminal history. -/
def MeasuredShapePurchaseFor {keepNormals : Bool} (tolerance : ℝ) (shapeOrder : ℕ) : Prop :=
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredShapeHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl

def MeasuredShapePurchase (tolerance : ℝ) (shapeOrder : ℕ) : Prop :=
  MeasuredShapePurchaseFor (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
    material tolerance shapeOrder

/-- The signed Gaussian neighborhoods and the terminal history of their
material rotation. The two finite room menus precede the shape tolerance. -/
def BufferedMeasuredPencilProgramFor {keepNormals : Bool} (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
          ∃ q∈W,∃ p∈W,extra p ∧ OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            ∀ order : ℕ,∃ r κ cap : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 → FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g
                orderₚ radius₁ B' imm q p sign order r κ cap) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchaseFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=names)
                  (material:=material) tolerance shapeOrder

def BufferedMeasuredPencilProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  BufferedMeasuredPencilProgramFor (keepNormals:=false) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
    (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (names:=names) (material:=material) imm

theorem BufferedGaussianProgram.to_measured_pencil_for {keepNormals : Bool} (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (large : physicalSchurThreshold≤n) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotation : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedMeasuredPencilProgramFor (keepNormals:=keepNormals) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (seed:=seed) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (cb:=cb) (db:=db)
      (g₀:=g₀) (dist:=dist) (lim:=lim) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (names:=names) (atlas:=atlas) (material:=material) imm := by
  obtain ⟨E,V,B',op,slab,sm,norm,comparison,live,pick⟩ := rotation
  refine ⟨E,V,B',op,slab,sm,norm,comparison,live,?_⟩
  intro extra ae W opened zero
  obtain ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,nonzero,rooms⟩ := pick extra ae W opened zero
  have hasGroup : 17*96≤n := (show 17*96≤1000000000000 by decide).trans
    (physicalSchurThreshold_spec large).1
  have charts := ElectedPulseGeometry.complex_charts_at_installed_rotation
    (rawSmooth := rawSmooth) imm geom hasGroup groups
  refine ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,nonzero,charts,?_⟩
  intro order
  obtain ⟨r,κ,cap,hr,hκ,hcap,signedRooms⟩ := rooms order
  refine ⟨r,κ,cap,hr,hκ,hcap,signedRooms,?_⟩
  intro tolerance positive shapeOrder one
  exact elect_original_measured_shape_history_observed_for (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
    material tolerance positive shapeOrder one unitCutoff href imm (fun i => (inner i).1) (fun i => (inner i).2)
    hsf hds hd outer layer firsts hn hz solved prices

theorem BufferedGaussianProgram.to_measured_pencil (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (large : physicalSchurThreshold≤n) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotation : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedMeasuredPencilProgram (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (seed:=seed) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (cb:=cb) (db:=db)
      (g₀:=g₀) (dist:=dist) (lim:=lim) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (names:=names) (atlas:=atlas) (material:=material) imm := by
  exact BufferedGaussianProgram.to_measured_pencil_for (keepNormals:=false) (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material)
    unitCutoff href imm inner hsf hds hd outer layer firsts hn hz solved prices large geom rotation

/-- Keep the integer table and the pulse parameter through the copy
election, the signed room estimates and the terminal shape estimates. -/
theorem NamedBufferedGaussianGraphFiber.elect_measured_pencil (large : physicalSchurThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),∃ code∈region,
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          ∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            BufferedMeasuredPencilProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material) imm := by
  classical
  intro raw' smoothRaw base'
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,copies,χ,code,inCode,?_⟩
  intro δ posδ J opened «near»
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial,stalls⟩ := pick δ posδ J opened «near»
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ δ
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  refine ⟨z,m,member,candidate,?_⟩
  intro upper positive
  obtain ⟨ε,interval,⟨solved,geom,buffer,prices⟩,firsts⟩ := buy upper positive
  refine ⟨ε,interval,solved,geom,firsts,prices,?_⟩
  exact BufferedGaussianProgram.to_measured_pencil (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material)
    unitCutoff href imm inner prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth
    sites.layout.selector_plateau layer firsts hn hz solved prices large geom buffer

open SignedPencils.P03 SignedPencils.P04

/-- Finite grouped coordinates for the original table at a fixed positive
pulse parameter. The sectors cover the whole angle and pulse fibre over
each member of a finite material cover. -/
def MeasuredGroupedFrames (floor : ℝ) : Prop :=
  nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b g δ C code ε floor ∧
  ∃ (base : Finset M) (center : M → «D».atlas.centers) (groups : M → Set M)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H : NativeHeldNormalAtlas (V:=CriticalEmbedding.E (n-1)) «D» raw z b m ρ θ d ds δ C code
      lowerₚ upperₚ ε f T),
    (∀ x₀,IsOpen (groups x₀) ∧ x₀∈groups x₀) ∧
    (∀ x,∃ x₀∈base,x∈groups x₀) ∧
    (∀ i:T.ids,i.val.1∈base ∧ T.center i=center i.val.1 ∧ H.anchor i=i.val.1) ∧
    ∀ x₀∈base,∀ x∈groups x₀,
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
      ∃ i:T.ids,i.val.1=x₀ ∧ (x,v)∈interior (T.core i)

include rawSmooth in
private theorem buy_grouped_measured_frames
    (large : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : Site → Set M) (width₀ : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K O d ds width₀)
    (main : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    ∃ cap floor : ℝ,0<cap ∧ 0<floor ∧ ∀ ε∈Ioc 0 cap,
      MeasuredGroupedFrames («D»:=«D») (raw:=raw) (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
        (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor := by
  have basic := NativeMainlineWindow.basic «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code main
  have ambient : 2*n-1=n+(n-1) := by omega
  obtain ⟨cap,floor,positive,good,grouped⟩ :=
    GroupedTerminalMarkAtlas.exists_grouped_registered_window
      (L:=n-1) (N:=2*n-1) (Reg:=Register n) (Lab:=Fin («D».beforePulse+1))
      (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) (S:=CriticalEmbedding.E ((n+1).choose 2))
      (F:=CriticalEmbedding.E (criticalDim n)) (q₁:=«D».beforePulse+1) (m₁:=count n)
      (s₁:=«D».beforePulse) (v₁:=n) (d₁:=n-1) (p₁:=n/20)
      («D»:=«D») (raw:=raw) (z:=z) (b:=b) (m:=m) (ρ:=ρ) (θ:=θ) (d:=d) (ds:=ds)
      (δ:=δ) (C:=C) (code:=code) (lo:=lowerₚ) (hi:=upperₚ) (f:=f) (sf:=sf) (hr:=rawSmooth)
      large rfl ambient sw choices K O width₀ sites g basic href imm
  refine ⟨cap,floor,positive,good,?_⟩
  intro ε interval
  obtain ⟨cost,base,center,groups,T,H,opened,cover,anchor,sectors,_⟩ := grouped ε interval
  exact ⟨cost,base,center,groups,T,H,opened,cover,anchor,sectors⟩

local notation "MaterialChart" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

include rawSmooth in
/-- Lift a late observation in the purchased material chart. The closed
representative and the nearby points in the open chart have the original
pulse speed and the two public bank phases. The measured frame at the
representative spans the kernel of its entire table. -/
theorem measured_terminal_grouped_mark
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H : NativeHeldNormalAtlas (V:=CriticalEmbedding.E (n-1)) «D» raw z b m ρ θ d ds δ C code
      lowerₚ upperₚ ε f T)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (i : «ι») (center y : Model) (inside : center+(terminalWidth:ℝ) • y∈(atlas.chart i).target) :
    let point := fun v : Model => (pull i) (center+(terminalWidth:ℝ) • v)
    let mark := fun v => registeredPhysicalPaidMark «D» raw (point v) terminalWidth (speed (point v))
    ∃ (j : T.ids) (a : HeldChartMark Model (n/20)) (t : Model → HeldChartMark Model (n/20)),
      a∈T.K j ∧ T.decode j a=mark y ∧
      ((H.frame j a).range=(nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε T j a).ker ∧
        Injective (H.frame j a) ∧ Surjective (nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code
          lowerₚ upperₚ ε T j a)) ∧
      ((∀ l,3≤Module.finrank ℝ
          (materialSpray (f:=f) radius₁ B (materialRawDecode q) ((T.decode j a).1,(T.decode j a).2.2) l).toLinearMap.range) ∧
        Surjective (materialCompression «D» raw z m ρ sf θ d ds ε δ C code
          (f:=f) radius₁ B (materialRawDecode q) (T.decode j a))) ∧
      (∃ (μ : MaterialChart → UnitMark) (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code
          (f:=f) orderₚ radius₁ B μ) (x : MaterialChart),∃ hx : (q,x)∈P.rawSource,
        sprayMark orderₚ (μ x)=T.decode j a ∧ P.regularSignedGroupFiber b imm q
          (x,(P.rawRead (q,x)).2) hx) ∧
      ContinuousAt t y ∧ t y=a ∧
      ∀ᶠ v in 𝓝 y, t v∈T.smoothDomain j ∧ t v∈T.U j ∧ T.decode j (t v)=mark v ∧
        point v∈nativePhysicalFrameWindow (I:=IM) f (H.anchor j) ∧
        (∀ k : Fin 2,∀ l : Fin (count n),∀ h : Fin 2,
          ((publicScalar (fundedTorusAxis n) z raw k l h (point v)/(terminalWidth:ℝ) : ℝ) : Real.Angle)=
            publicAngle (fundedTorusAxis n) z.elementary k l h (T.decode j (t v)).2.1) := by
  classical
  intro point mark
  have affine : Continuous (fun v : Model => center+(terminalWidth:ℝ) • v) :=
    continuous_const.add (continuous_const.smul continuous_id)
  have pointAt : ContinuousAt point y := ((atlas.chart i).symm.continuousAt inside).comp y affine.continuousAt
  have phasePaid := (contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)
  have pulseSmooth := incomingPulseMark_smooth innerData columns initial prior valid carry fields.1 phasePaid pulseWidth
  have speedContinuous : Continuous speed := continuous_subtype_rng.mpr pulseSmooth.continuous
  have pulseAt : ContinuousAt (fun v => speed (point v)) y :=
    speedContinuous.continuousAt.comp y pointAt
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (masterSlowMap (fundedTorusAxis n) raw) :=
    masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have each k : ContinuousAt (fun v => masterSlowMap (fundedTorusAxis n) raw (point v) k /
      (terminalWidth:ℝ)) y :=
    (((continuous_apply k).comp slow.continuous).div_const _).continuousAt.comp y pointAt
  obtain ⟨seed₀,rep⟩ := nativeClosedAngleMark_onto (mark y)
  obtain ⟨j,sector⟩ := T.covering seed₀
  have inCore : seed₀∈T.core j := interior_subset sector
  have foot : seed₀.1=point y := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) rep
  have chart : point y∈(extChartAt IM (T.center j:M)).source :=
    foot ▸ T.source j seed₀ inCore
  let a := nativeLiftCoordinates (I:=IM) (T.center j:M) seed₀
  have inK : a∈T.K j := ⟨seed₀,inCore,rfl⟩
  have actual : T.decode j a=mark y :=
    (nativeLiftDecode_coordinates (I:=IM) (T.center j:M) j.val.2.2 seed₀ (T.source j seed₀ inCore)).trans rep
  obtain ⟨t,cont,at₀,read⟩ := GroupedTerminalMarkAtlas.native_physical_mark_local_lift «D» raw
    (T.center j:M) terminalWidth y point (fun v => speed (point v)) seed₀ rep chart pointAt pulseAt each
  have decoded : ∀ᶠ v in 𝓝 y,T.decode j (t v)=mark v := read
  have localU : ∀ᶠ v in 𝓝 y,t v∈T.U j :=
    cont ((T.openU j).mem_nhds (by rw [at₀]; exact T.contained j seed₀ inCore))
  have localDomain : ∀ᶠ v in 𝓝 y,t v∈T.smoothDomain j :=
    cont ((T.smoothDomain_open j).mem_nhds (by rw [at₀]; exact T.K_subset_smoothDomain j inK))
  obtain ⟨centers,domains,μ,pieces,_,patch,_,covered,regular⟩ := groups
  obtain ⟨k,x,_,l,hmark,hx⟩ := covered (T.decode j a)
  refine ⟨j,a,t,inK,actual,H.full_kernel j a inK,rot.2.1 (T.decode j a),
    ⟨μ k,patch k l,x,hx,hmark,regular k l x hx⟩,cont,at₀,?_⟩
  filter_upwards [localU,localDomain,decoded] with v hU hdom eq
  have samePoint : (nativeOpenSlowPoint (I:=IM) (T.center j:M) (t v)).1=point v :=
    congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) eq
  refine ⟨hdom,hU,eq,samePoint ▸ H.foot_polar j (t v) hU,?_⟩
  intro k l h
  rw [eq]
  exact registered_physical_mark_angle «D» raw z (point v) terminalWidth (speed (point v)) k l h

/-- A positive polar observation always lies in the target of its previously
funded material chart, at every terminal center and scale of this history. -/
theorem measured_terminal_polar_target (a : M) (center y : Model)
    (observed : center+(terminalWidth:ℝ) • y∈Metric.ball
      (atlas.chart (rooms.chart a) a) (rooms.radius a/8)) :
    center+(terminalWidth:ℝ) • y∈(atlas.chart (rooms.chart a)).target := by
  have hr := rooms.positive a
  have inside := Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (show rooms.radius a/8≤rooms.radius a by linarith) observed)
  exact U.patch_target (rooms.chart a) ((rooms.supported a _ inside).1)

/-- All material, cutoff and prefix witnesses used with the elected integer
and epsilon. The grouped coordinates and the purchased trajectory share
the same raw table and the same protected copies. -/
def FundedGroupedPencilFiberFor {keepNormals : Bool}
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            BufferedMeasuredPencilProgramFor (keepNormals:=keepNormals) (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material) imm

def FundedGroupedPencilFiber
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
  FundedGroupedPencilFiberFor (keepNormals:=false) (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
    imm r Nmin f₀ hf₀ t old bank w region

/-- Select the grouped table and its positive score floor before the
H7 requests. The Gaussian election and the funded terminal history
use the same numerical amplitude and the same material rotation. -/
theorem NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data_for {keepNormals : Bool}
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    FundedGroupedPencilFiberFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
      imm r Nmin f₀ hf₀ t old bank w region := by
  classical
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,inCode,detect,?_⟩
  intro δ posδ J opened «near»
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial,stalls⟩ := pick δ posδ J opened «near»
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ δ
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  obtain ⟨cap,floor,capPos,floorPos,frames⟩ := buy_grouped_measured_frames
    (rawSmooth:=smoothRaw) ((le_max_right _ _).trans large) sw base' K O η sites main href imm
  refine ⟨z,m,member,candidate,main,mixed,directions,⟨initial,stalls⟩,floor,floorPos,?_⟩
  intro upper positive
  obtain ⟨ε,interval,⟨solved,geom,buffer,prices⟩,firsts⟩ := buy (min upper cap) (lt_min positive capPos)
  refine ⟨ε,⟨interval.1,interval.2.trans_le (min_le_left _ _)⟩,
    frames ε ⟨interval.1,interval.2.le.trans (min_le_right _ _)⟩,solved,geom,firsts,prices,?_⟩
  exact BufferedGaussianProgram.to_measured_pencil_for (keepNormals:=keepNormals) (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material)
    unitCutoff href imm inner prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth
    sites.layout.selector_plateau layer firsts hn hz solved prices ((le_max_left _ _).trans large) geom buffer

theorem NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
      imm r Nmin f₀ hf₀ t old bank w region := by
  exact NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data_for (keepNormals:=false) (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
    large unitCutoff href imm r Nmin f₀ hf₀ t old bank library w region fiber

/-- Read the measured pulse from the full elected material and its original cutoff data. -/
theorem NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),∃ code∈region,
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            BufferedMeasuredPencilProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material) imm := by
  intro raw' smoothRaw base'
  have all := NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data
    (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
    large unitCutoff href imm r Nmin f₀ hf₀ t old bank library w region fiber
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,_,_,_,K,O,d,ds,η,sites,copies,χ,
    _,_,_,code,inCode,_,pick⟩ := all
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,copies,χ,code,inCode,?_⟩
  intro δ posδ J opened «near»
  obtain ⟨z,m,member,candidate,_,_,_,_,floor,positive,buy⟩ := pick δ posδ J opened «near»
  exact ⟨z,m,member,candidate,floor,positive,buy⟩

section GroupedNominal

open SignedPencils SignedPencils.P03 SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

/-- Inverse of the spray's affine reparameterization on the actual pulse
band. The material point and every torus component are retained. -/
def groupedUnitMark (k : PaidMark n M lowerₚ upperₚ) : UnitMark :=
  ((k.1,physicalPulseCoordinate (materialPulseInterval 4).2.1 k.2.2),k.2.1)

private theorem groupedUnitMark_spray (v : UnitMark) :
    groupedUnitMark (sprayMark orderₚ v)=v := by
  rcases v with ⟨⟨x,t₀⟩,angle⟩
  have atTime : physicalPulseCoordinate (materialPulseInterval 4).2.1
      (sprayPulse lowerₚ upperₚ orderₚ t₀)=t₀ := by
    apply Subtype.ext
    change (lowerₚ+(upperₚ-lowerₚ)*(t₀:ℝ)-lowerₚ)/(upperₚ-lowerₚ)=t₀
    field_simp [(sub_pos.mpr (materialPulseInterval 4).2.1).ne'] <;> ring
  exact congrArg (fun t : Time => ((x,t),angle)) atTime

/-- The full nominal operator in the material chart actually used by
the terminal state. Its normal coordinates and their ordering are supplied
by that state's complete seed. The field uses the already chosen rotation. -/
def groupedNominalRow (k : PaidMark n M lowerₚ upperₚ) {h r : ℕ}
    (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm k.1)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) {c : M}
    (chart : k.1∈(extChartAt IM c).source) : Fibre→L[ℝ] CriticalEmbedding.E h :=
  chartNamedShape tensor chart
    (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=orderₚ) radius₁ B
      (groupedUnitMark k) order basis q).toLinearMap

include spray in
/-- The original signed chart supplies the compression preimages at
the fixed material parameter. Coordinate changes leave the entire nominal
row onto for every late orthonormal normal frame. -/
theorem groupedNominalRow_surjective (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (k : PaidMark n M lowerₚ upperₚ) {h r : ℕ} (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm k.1) (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    {c : M} (chart : k.1∈(extChartAt IM c).source) :
    Surjective (groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
      k order basis tensor chart) := by
  classical
  let ontoAt (v : UnitMark) := ∀ (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm v.1.1)
    (hc : v.1.1∈(extChartAt IM c).source),Surjective (chartNamedShape tensor hc
      (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=orderₚ) radius₁ B
        v order frame q).toLinearMap)
  obtain ⟨centers,domains,μ,pieces,_,patch,_,covered,regular⟩ := groups
  obtain ⟨i,x,_,l,same,source⟩ := covered k
  let P := patch i l
  obtain ⟨onto,_⟩ := regular i l x source
  have hΓ := (((geom.choose_spec.2.2.1 (sprayMark orderₚ (μ i x))).1).1).1
  have surj : ontoAt (μ i x) := by
    intro frame hc
    exact (P.gaussian_full_shape_pencil b (materialPulseInterval 4).2.1 spray q x source
      imm onto hΓ order frame tensor hc).1
  have unitEq : μ i x=groupedUnitMark k :=
    (groupedUnitMark_spray (μ i x)).symm.trans (congrArg groupedUnitMark same)
  exact (unitEq ▸ surj : ontoAt (groupedUnitMark k)) basis chart

/-- At a true pulse field the angle, held operator and every one of the
residual columns of the named Gaussian packet agree with the installed
table. This equality holds for the full stress space. -/
theorem groupedNominalRow_at_pulse (pulse : M → Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    {h r : ℕ} (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm x) (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    {c : M} (chart : x∈(extChartAt IM c).source) :
    let mark : PaidMark n M lowerₚ upperₚ := (x,angle,pulse x)
    let held := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let cols := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B
      spray (materialRawDecode q) (fun v => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse v))
    let residual := originalFourierResidual «D» raw z sf ds x (fun l => (cols l x).toLinearMap) angle
    groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark order basis tensor chart =
      chartNamedShape tensor chart (completePacketOperator order basis held residual) := by
  intro mark held cols residual
  have column (l : OldLine n) :
      materialMarkColumn (f:=f) orderₚ radius₁ B (groupedUnitMark mark) q l=cols l x := by
    rw [materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 radius₁ B spray]
    simp only [groupedUnitMark,mark,sprayPulse_physicalPulseCoordinate] <;> rfl
  have sameHeld :
      (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε (sprayMark orderₚ (groupedUnitMark mark))).toLinearMap=held := by
    exact congrArg (fun v : Icc lowerₚ upperₚ =>
      nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (x,angle,v))
      (sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))
  have sameResidual :
      originalFourierResidual «D» raw z sf ds x (fun l =>
        (materialMarkColumn (f:=f) orderₚ radius₁ B (groupedUnitMark mark) q l).toLinearMap) angle=residual :=
    congrArg (fun columns => originalFourierResidual «D» raw z sf ds x columns angle)
      (funext fun l => congrArg (fun L : FourEnergy →L[ℝ] Nrm x => L.toLinearMap) (column l))
  apply congrArg (chartNamedShape tensor chart)
  change completePacketOperator order basis _ _ = _
  rw [sameHeld,sameResidual]

variable (selectedSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)

include rawSmooth b in
/-- Evaluate the purchased model on the exact Gaussian nominal row at a
positive-scale observation. Both coordinate bases come from its selected
polar seed. The incoming pulse uses the same widths and projection doors. -/
theorem purchased_polar_nominal_value
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1}) :
    let x := (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)
    let mark := registeredPhysicalPaidMark «D» raw x terminalWidth (speed x)
    originalPolarTerminalModel (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=selectedSeeds) (terminalWidth:=terminalWidth) tensor i a center y =
      groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
        (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
        mark names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy) := by
  intro x mark
  have eq₀ := groupedNominalRow_at_pulse («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B) (q:=q) (spray:=spray) speed x (physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw)
      terminalWidth x) names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)
  rw [show groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark names
    (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)=_ from eq₀]
  have invEq : (pull i)=((extChartAt IM c).symm : Model→M) :=
    congrArg (fun tab : PartialEquiv M Model => (tab.symm : Model→M)) preferred
  have rows := elected_packet_tensor_original
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength) (weight:=weight)
    (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth) (hh:=inventoryHeight_smooth «D» hh)
    (hi:=place.immersive) (door:=place.door) (weak:=weak) (fields:=fields) (radii:=width) (slopes:=α)
    (rp:=pulseWidth) (up:=αp) (gap:=doors) (names:=names) (S:=selectedSeeds.original a)
    (basis:=selectedSeeds.basis a) (same:=selectedSeeds.original_columns a)
    (horizontal:=selectedSeeds.horizontal_read a) (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray)
    (rotation:=materialRawDecode q) (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor rawSmooth solved.2.1 hs ranged marked b c center terminalWidth y hy
  apply ContinuousLinearMap.ext
  intro Q₀
  ext h
  simpa only [originalPolarTerminalModel,invEq] using rows Q₀ h


include rawSmooth in
/-- Each model value of the funded history is realized on a compact grouped
core. The material tensor, chosen normal basis and full output are the ones
in the terminal chart of the history at this observation. -/
theorem purchased_polar_grouped_value
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q) :
    let x := (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)
    let mark := registeredPhysicalPaidMark «D» raw x terminalWidth (speed x)
    let model := originalPolarTerminalModel (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=selectedSeeds) (terminalWidth:=terminalWidth) tensor i a center y
    let nominal := fun (k : PaidMark n M lowerₚ upperₚ) (atX : k.1=x) =>
      groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
        (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) k names
        (selectedSeeds.basis a k.1) tensor (atX.symm ▸ (extChartAt IM c).map_target hy)
    ∃ (j : T.ids) (v : HeldChartMark Model (n/20)) (atMark : T.decode j v=mark),
      v∈T.K j ∧ model=nominal (T.decode j v) (congrArg Prod.fst atMark) ∧ Surjective model := by
  classical
  intro x mark model nominal
  obtain ⟨seed₀,rep⟩ := nativeClosedAngleMark_onto mark
  obtain ⟨j,sector⟩ := T.covering seed₀
  have hK := interior_subset sector
  let v := nativeLiftCoordinates (I:=IM) (T.center j:M) seed₀
  have member : v∈T.K j := ⟨seed₀,hK,rfl⟩
  have decoder : T.decode j v=mark :=
    (nativeLiftDecode_coordinates (I:=IM) (T.center j:M) j.val.2.2 seed₀ (T.source j seed₀ hK)).trans rep
  have modelEq : model=nominal mark rfl := purchased_polar_nominal_value
    (b:=b) (rawSmooth:=rawSmooth) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (selectedSeeds:=selectedSeeds) (terminalWidth:=terminalWidth) i c a preferred tensor center y
    hy solved hs ranged marked
  have onto : Surjective (nominal mark rfl) := groupedNominalRow_surjective
    (spray:=spray) imm rad geom groups mark names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)
  have same (k : PaidMark n M lowerₚ upperₚ) (hk : k=mark) :
      model=nominal k (congrArg Prod.fst hk) := by
    subst k
    exact modelEq
  exact ⟨j,v,decoder,member,same _ decoder,modelEq.symm ▸ onto⟩

end GroupedNominal

section SmoothGroupedLift

open SignedPencils.P03 SignedPencils.P04

include rawSmooth in
/-- A single real angle lift at a funded observation. Each lifted torus
coordinate differs from the true real phase by a constant. Its derivative
and the derivative of the physical pulse therefore use their original
normalizations. -/
theorem smooth_terminal_grouped_coordinates
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (i : «ι») (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(atlas.chart i).target) :
    let point := fun v : Model => (pull i) (center+(terminalWidth:ℝ) • v)
    let φ := fun (v : Model) (l : Fin (n/20)) =>
      masterSlowMap (fundedTorusAxis n) raw (point v) l/(terminalWidth:ℝ)
    let mark := fun v => registeredPhysicalPaidMark «D» raw (point v) terminalWidth (speed (point v))
    ∃ (j : T.ids) (t : Model → HeldChartMark Model (n/20)),
      t y∈T.K j ∧ T.decode j (t y)=mark y ∧ ContDiffAt ℝ ∞ t y ∧
      (∀ v : Model,(t v).2.2=(speed (point v):ℝ)) ∧
      (∀ l,fderiv ℝ (fun v => (t v).2.1 l) y=fderiv ℝ (fun v => φ v l) y) ∧
      ∀ᶠ v in 𝓝 y,t v∈T.U j ∧ t v∈T.smoothDomain j ∧ T.decode j (t v)=mark v := by
  classical
  intro point φ mark
  obtain ⟨s₀,rep⟩ := nativeClosedAngleMark_onto (mark y)
  obtain ⟨j,sector⟩ := T.covering s₀
  have core := interior_subset sector
  let c := (T.center j:M)
  have foot : s₀.1=point y := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) rep
  have atPulse : s₀.2.2=speed (point y) := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.2.2) rep
  have angleRep (l : Fin (n/20)) : ((s₀.2.1 l:ℝ):Real.Angle)=(φ y l:Real.Angle) :=
    congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.2.1 l) rep
  have inChart : point y∈(extChartAt IM c).source := foot ▸ T.source j s₀ core
  have affine : ContDiff ℝ ∞ (fun v : Model => center+(terminalWidth:ℝ) • v) :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  have pointReg : ContMDiffAt IM IM ∞ point y :=
    (contMDiffAt_symm_of_mem_maximalAtlas (atlas.smoothChart i) hy).comp y affine.contDiffAt.contMDiffAt
  have econ : ContMDiffAt IM IM ∞ (extChartAt IM c) (point y) := by
    apply (contMDiffOn_extChartAt (I:=IM) (x:=c)).contMDiffAt
    apply (chartAt Model c).open_source.mem_nhds
    simpa only [extChartAt_source] using inChart
  have psi := (contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)
  have pulse := incomingPulseMark_smooth innerData columns initial prior valid carry fields.1 psi pulseWidth
  have smoothSlow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (masterSlowMap (fundedTorusAxis n) raw) :=
    masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have smoothφ (l : Fin (n/20)) : ContDiffAt ℝ ∞ (fun v => φ v l) y :=
    (((contMDiff_pi_module_iff.mp smoothSlow l) (point y)).comp y pointReg).contDiffAt.div_const _
  let θ₀ := fun (l : Fin (n/20)) => (s₀.2.1 l:ℝ)
  let θv := fun (v : Model) (l : Fin (n/20)) => θ₀ l+(φ v l-φ y l)
  let t : Model → HeldChartMark Model (n/20) :=
    fun v => (extChartAt IM c (point v),θv v,(speed (point v):ℝ))
  have angleSmooth : ContDiffAt ℝ ∞ θv y :=
    contDiffAt_pi.mpr fun l => contDiffAt_const.add ((smoothφ l).sub contDiffAt_const)
  have smooth : ContDiffAt ℝ ∞ t y :=
    (econ.comp y pointReg).contDiffAt.prodMk
      (angleSmooth.prodMk (((pulse (point y)).comp y pointReg).contDiffAt))
  have anchor : t y=nativeLiftCoordinates (I:=IM) c s₀ := by
    have atAngle : θv y=θ₀ := by funext l; simp only [θv,sub_self,add_zero]
    change (extChartAt IM c (point y),θv y,(speed (point y):ℝ))=
      (extChartAt IM c s₀.1,θ₀,(s₀.2.2:ℝ))
    rw [atAngle,foot,atPulse]
  have inK : t y∈T.K j := ⟨s₀,core,anchor.symm⟩
  have inU : t y∈T.U j := anchor.symm ▸ T.contained j s₀ core
  have actual : T.decode j (t y)=mark y := by
    rw [anchor]
    exact (nativeLiftDecode_coordinates (I:=IM) c j.val.2.2 s₀ (T.source j s₀ core)).trans rep
  have inMother : ∀ᶠ v in 𝓝 y,point v∈(extChartAt IM c).source :=
    pointReg.continuousAt ((isOpen_extChartAt_source (I:=IM) c).mem_nhds inChart)
  have smoothDomain := smooth.continuousAt ((T.smoothDomain_open j).mem_nhds (T.K_subset_smoothDomain j inK))
  have usable := smooth.continuousAt ((T.openU j).mem_nhds inU)
  refine ⟨j,t,inK,actual,smooth,fun _ => rfl,?_,?_⟩
  · intro l
    simp only [t,θv,fderiv_const_add,fderiv_sub_const]
  · filter_upwards [inMother,usable,smoothDomain] with v hv hU hD
    refine ⟨hU,hD,?_⟩
    have ang (l : Fin (n/20)) : (θv v l:Real.Angle)=(φ v l:Real.Angle) := by
      simp only [θv,θ₀,Real.Angle.coe_add,Real.Angle.coe_sub,angleRep l]
      abel
    change ((extChartAt IM c).symm (extChartAt IM c (point v)),(fun l => (θv v l:Real.Angle)),
      projIcc lowerₚ upperₚ _ (speed (point v):ℝ)) =
      (point v,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) terminalWidth (point v),speed (point v))
    rw [(extChartAt IM c).left_inv hv,projIcc_val]
    exact congrArg (fun u₀ : Fin (n/20) → Real.Angle => (point v,u₀,speed (point v))) (funext ang)

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

/-- The grouped row is defined on its open chart domain. The value outside
the material source only makes it a total map for the ambient derivative. -/
def groupedSectorNominal (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (j : T.ids)
    {h r : ℕ} (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : ∀ x : M,CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm x)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (c : M)
    (v : HeldChartMark Model (n/20)) : Fibre→L[ℝ] CriticalEmbedding.E h :=
  let mark := T.decode j v
  if hc : mark.1∈(extChartAt IM c).source then
    groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
      mark order (basis mark.1) tensor hc
  else 0

variable (fixedSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)

include rawSmooth b in
/-- The full physical model agrees on a neighborhood with one fixed
grouped chart composed with the true smooth lifted mark. The derivative
is the full material derivative, including the changing pulse and basis. -/
theorem purchased_polar_grouped_germ
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1}) :
    let point := fun v : Model => (extChartAt IM c).symm (center+(terminalWidth:ℝ) • v)
    let mark := fun v => registeredPhysicalPaidMark «D» raw (point v) terminalWidth (speed (point v))
    let model := originalPolarTerminalModel (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
      (q:=q) (seeds:=fixedSeeds) (terminalWidth:=terminalWidth) tensor i a center
    ∃ (j : T.ids) (t : Model → HeldChartMark Model (n/20)),
      let nominal := groupedSectorNominal («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
        (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
        T j names (fixedSeeds.basis a) tensor c
      t y∈T.K j ∧ T.decode j (t y)=mark y ∧ ContDiffAt ℝ ∞ t y ∧
        (∀ᶠ v in 𝓝 y,t v∈T.U j ∧ t v∈T.smoothDomain j ∧ T.decode j (t v)=mark v) ∧
        model=ᶠ[𝓝 y] nominal ∘ t ∧ fderiv ℝ model y=fderiv ℝ (nominal ∘ t) y := by
  classical
  intro point mark model
  have invEq : (pull i)=((extChartAt IM c).symm : Model→M) :=
    congrArg (fun tab : PartialEquiv M Model => (tab.symm : Model→M)) preferred
  have inChart : center+(terminalWidth:ℝ) • y∈(atlas.chart i).target := by
    simpa only [←preferred] using hy
  obtain ⟨j,t,inK,dec,regular,_,_,«near»⟩ := smooth_terminal_grouped_coordinates
    (hh:=hh) (place:=place) (rawSmooth:=rawSmooth) (doors:=doors) (terminalWidth:=terminalWidth)
    (atlas:=atlas) T solved i center y inChart
  refine ⟨j,t,?_⟩
  intro nominal
  have actual : T.decode j (t y)=mark y := by simpa only [point,mark,invEq] using dec
  have nearby : ∀ᶠ v in 𝓝 y,t v∈T.U j ∧ t v∈T.smoothDomain j ∧ T.decode j (t v)=mark v := by
    simpa only [point,mark,invEq] using «near»
  have inTarget : ∀ᶠ v in 𝓝 y,center+(terminalWidth:ℝ) • v∈(extChartAt IM c).target :=
    (continuous_const.add (continuous_const.smul continuous_id)).continuousAt
      ((isOpen_extChartAt_target (I:=IM) c).mem_nhds hy)
  have same : model=ᶠ[𝓝 y] nominal ∘ t := by
    filter_upwards [nearby,inTarget] with v hv hTarget
    have read := purchased_polar_nominal_value
      (b:=b) (rawSmooth:=rawSmooth) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
      (q:=q) (selectedSeeds:=fixedSeeds) (terminalWidth:=terminalWidth)
      i c a preferred tensor center v hTarget solved hs ranged marked
    have hsource : (mark v).1∈(extChartAt IM c).source := (extChartAt IM c).map_target hTarget
    change model v=groupedSectorNominal («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
      T j names (fixedSeeds.basis a) tensor c (t v)
    unfold groupedSectorNominal
    rw [hv.2.2]
    simpa only [dif_pos hsource] using read
  exact ⟨inK,actual,regular,nearby,same,same.fderiv_eq⟩

end SmoothGroupedLift

section PurchasedTerminalWidths

/-- Correction, height, rows and all funded chart windows at the specified
widths, for the original seed and the same projection doors. -/
def MeasuredTerminalRunFor {keepNormals : Bool} (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Scale) (width : Fin bCount → Scale) (p e : Scale) : Prop :=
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
      OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
      OriginalPolarAxisRows (hh:=hh) (fields:=fields) (rooms:=rooms) (names:=names)
        G held τ t A fee η u pl seeds base width p axisPrice ∧
      ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
        FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (entry/4) A
          base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
        (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
          (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
        ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
          (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(∀ i center,
          FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
            i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
        ∀ a∈rooms.centers,∀ center : Model,
          let i := rooms.chart a
          let win := starts i center
          purchasedPolarColumns keepNormals
            (OriginalPolarInitialNormalsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win)
            (OriginalPolarColumnsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win) ∧
          OriginalPolarShapeJetAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) material i a center win radius

def MeasuredTerminalRun (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Scale) (width : Fin bCount → Scale) (p e : Scale) : Prop :=
  MeasuredTerminalRunFor (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e

/-- Forget just the initial frame identities. The projection doors, cap,
and all initial windows are the witnesses in the supplied strong run. -/
theorem MeasuredTerminalRunFor.forget_initial_normals (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Scale) (width : Fin bCount → Scale) (p e : Scale) :
    MeasuredTerminalRunFor (keepNormals:=true) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e →
    MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e := by
  rintro ⟨payment,runDoors,entrance,heightOk,first,analyticAt,axisAt,err,init,fixed,
    savedCap,savedBound,reads,starts,windows,atPolar⟩
  refine ⟨payment,runDoors,entrance,heightOk,first,analyticAt,axisAt,err,init,fixed,
    savedCap,savedBound,reads,starts,windows,?_⟩
  intro a ha center
  exact ⟨(atPolar a ha center).1.2,(atPolar a ha center).2⟩

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- The last absolute width is fixed by the chosen polar seeds before
the user supplies a base-width ceiling. The error is measured on the
actual funded chart of every polar center. -/
def PricedMeasuredTerminalHistoryFor {keepNormals : Bool}
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
        ∃ (width : Fin bCount→Scale) (p e : Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredTerminalRunFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e

def PricedMeasuredTerminalHistory
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  PricedMeasuredTerminalHistoryFor (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl

/-- One request to the original base selector pays the geometric error
at every center. Pulse and terminal widths remain the ones in the
prefix payment and the same run retains all of its projection doors. -/
theorem OriginalMeasuredShapeHistoryFor.select_terminal_widths {keepNormals : Bool}
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (unitRatio : τ≤1)
    (history : OriginalMeasuredShapeHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    τ<early.choose →
    PricedMeasuredTerminalHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  intro valid outputPrice early ratioSmall
  obtain ⟨seeds,chooseBase⟩ := history
  obtain ⟨_,last,lastPos,allCenters⟩ := seeds.original_terminal_width
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    tensor basis₀ href imm rawSmooth hd hflag hsite solve.2.1 smoothWeight chart charts
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,small,unit,tables,width,p,e,run⟩ :=
    chooseBase (min desiredBound (last/2)) (lt_min boundPos (half_pos lastPos))
  have payment := run.1
  have prior (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin bCount := ⟨j,by omega⟩
      rw [show j+1=l.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have allWidth (l : Fin bCount) : (width l:ℝ)≤base :=
    (payment.ordinary_nesting l).trans (prior l.val l.isLt.le)
  have pulse : (p:ℝ)≤base := payment.pulse_nesting.trans (prior bCount le_rfl)
  have ratio : (e:ℝ)/(p:ℝ)=τ :=
    (paid_chart_rate_identities U (recipe held) (criticalHistoryColumns «D» h₇ (col held u pl))
      (criticalF u) grade t τ (entry/4) A base width p e payment).2.2.2.symm
  have terminal : (e:ℝ)≤p := by
    simpa only [one_mul] using (div_le_iff₀ p.property).mp (ratio.trans_le unitRatio)
  have lastHalf := small.trans (min_le_right _ _)
  have smaller := lt_of_le_of_lt (terminal.trans (pulse.trans lastHalf)) (half_lt_self lastPos)
  exact ⟨base,small.trans (min_le_left _ _),unit,lastHalf,tables,width,p,e,allWidth,
    pulse,terminal,ratio,smaller,allCenters e p (ratio.trans_lt ratioSmall) smaller,run⟩

theorem OriginalMeasuredShapeHistory.select_terminal_widths
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (unitRatio : τ≤1)
    (history : OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    τ<early.choose →
    PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  exact OriginalMeasuredShapeHistoryFor.select_terminal_widths (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl unitRatio history

/-- The purchased program chooses its ratio against the original cutoff
atlas before it chooses the amplitudes, material graph or polar seeds.
Each later width request uses the terminal run selected by that program. -/
theorem MeasuredShapePurchaseFor.purchase_terminal_widths_observed {keepNormals : Bool}
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchaseFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor tolerance shapeOrder) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedMeasuredTerminalHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro valid outputPrice early
  have ratioPos : 0<early.choose := early.choose_spec.1
  obtain ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,elect⟩ := purchase
  refine ⟨ratioPos,cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,?_⟩
  intro room roomPos cap compare velocity
  obtain ⟨chosen,quartic,mc,mcPos,metric,atRequest⟩ := elect room roomPos cap compare velocity
  refine ⟨chosen,quartic,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨ax,hx,initialPrice,hR,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,pick⟩ :=
    atHeld held large
  refine ⟨ax,hx,initialPrice,hR,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap hRatio amplitudeCap hAmplitude
  obtain ⟨τ,hτ,below,t,ht,maxA,hmax,within,fee,hfee,atA⟩ :=
    pick (min ratioCap (early.choose/2)) (lt_min hRatio (half_pos ratioPos)) amplitudeCap hAmplitude
  have strict : τ<early.choose :=
    lt_of_le_of_lt (below.trans (min_le_right _ _)) (half_lt_self ratioPos)
  refine ⟨τ,hτ,below.trans (min_le_left _ _),strict,t,ht,maxA,hmax,within,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,place,history⟩ := atA A hA
  refine ⟨η,hη,u,place,?_⟩
  exact OriginalMeasuredShapeHistoryFor.select_terminal_widths (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=roomPos) (U:=collar) (names:=names) (rooms:=regions)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
    tolerance L α ax initialPrice shapeOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u place hτ.2 history strict

/-- The shape, initial normals and analytic quartic source share the same physical terminal widths. -/
def MeasuredQuarticTerminalRun (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Scale) (width : Fin bCount → Scale) (p e : Scale) : Prop :=
  MeasuredTerminalRunFor (keepNormals:=true) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e ∧
  ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n)
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) j).F
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) (j+1)).F,
    OriginalMeasuredFeedbackAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) G L₀ α₀

/-- Transfer the receipt to the door proof carried by any projection of this very run. -/
theorem MeasuredQuarticTerminalRun.feedback_for_doors (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Scale) (width : Fin bCount → Scale) (p e : Scale)
    (paid : MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e)
    (doors : ∀ j≤bCount,ProjectionDoor (n:=n)
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) j).F
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) (j+1)).F) :
    OriginalMeasuredFeedbackAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) G L₀ α₀ := by
  obtain ⟨earlier,rows⟩:=paid.2
  have same : earlier=doors := Subsingleton.elim _ _
  exact same ▸ rows

def PricedQuarticTerminalHistory
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
        ∃ (width : Fin bCount→Scale) (p e : Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e

theorem OriginalTightFeedbackHistory.spend_terminal
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (one : 1≤shapeOrder) (order : shapeOrder+1≤G) (hx : 0≤axisPrice) (hl : 0<lower) (hc : 0≤column) (hb : 0≤bill)
    (heldPos : 0<held) (posA : 0<A)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (unitRatio : τ≤1) (tiny late : ℝ) (reader threshold : ↥rooms.centers→ℝ)
    (history : OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    τ<early.choose →
    let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
      shapeOrder bCount qFrame upper lower hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ 2
    (∀ a:↥rooms.centers,ElectedShapeChartRoom
      («D»:=«D») (seed:=seed) (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight)
      (weak:=weak) (fields:=fields) (h:=qFrame) tensor (atlas.chart (rooms.chart a.1)) rawSmooth shapeOrder
      (Metric.closedBall (atlas.chart (rooms.chart a.1) a.1) (rooms.radius a.1/8))
      (Metric.ball (atlas.chart (rooms.chart a.1) a.1) (rooms.radius a.1/4)) charge radius held (costs a) tiny late) →
    (∀ a,columnRoom (costs a) (threshold a) (reader a)) →
    τ*(2*(1+(2:ℝ))*axisPrice)≤1 →
    (∀ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) → ∀ a : ↥rooms.centers,
      A*totalRatio τ t≤tiny ∧ cap+τ+A*totalRatio τ t≤late ∧
      A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) →
    PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  intro valid outputPrice early ratioSmall costs chartRoom columnFit ratioSize actualFees
  obtain ⟨seeds,chooseBase⟩ := history
  obtain ⟨_,last,lastPos,allCenters⟩ := seeds.original_terminal_width
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    tensor basis₀ href imm rawSmooth hd hflag hsite solve.2.1 smoothWeight chart charts
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,small,unit,tables,width,p,e,payment,doors,entrance,heightOk,first,feedback,axisAt,
    error₀,init,fixed,cap,oldBound,reads,starts,components⟩ :=
    chooseBase (min desiredBound (last/2)) (lt_min boundPos (half_pos lastPos))
  have prior (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin bCount := ⟨j,by omega⟩
      rw [show j+1=l.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have allWidth (l : Fin bCount) : (width l:ℝ)≤base :=
    (payment.ordinary_nesting l).trans (prior l.val l.isLt.le)
  have pulse : (p:ℝ)≤base := payment.pulse_nesting.trans (prior bCount le_rfl)
  have ratio : (e:ℝ)/(p:ℝ)=τ :=
    (paid_chart_rate_identities U (recipe held) (criticalHistoryColumns «D» h₇ (col held u pl))
      (criticalF u) grade t τ (entry/4) A base width p e payment).2.2.2.symm
  have terminal : (e:ℝ)≤p := by
    simpa only [one_mul] using (div_le_iff₀ p.property).mp (ratio.trans_le unitRatio)
  have lastHalf := small.trans (min_le_right _ _)
  have smaller := lt_of_le_of_lt (terminal.trans (pulse.trans lastHalf)) (half_lt_self lastPos)
  refine ⟨base,small.trans (min_le_left _ _),unit,lastHalf,tables,width,p,e,allWidth,
    pulse,terminal,ratio,smaller,allCenters e p (ratio.trans_lt ratioSmall) smaller,?_,⟨doors,feedback⟩⟩
  refine ⟨payment,doors,entrance,heightOk,first,?_,axisAt,error₀,init,fixed,cap,oldBound,reads,starts,components,?_⟩
  · intro c
    obtain ⟨s₁,hi⟩:=feedback.2 c
    exact ⟨s₁,hi.ordinary⟩
  intro a ha center
  let k : ↥rooms.centers := ⟨a,ha⟩
  let i := rooms.chart a
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  let F := criticalF u
  let L := A/(base:ℝ)
  have rates := paid_chart_rate_identities U (recipe held) bank F _ t τ (entry/4) A base width p e payment
  have preg := original_prefix_smooth_immersions (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (doors:=doors) href imm regular ranged heldPos solve
    (bCount+1) le_rfl
  have past := prior bCount le_rfl
  have amounts := actualFees cap oldBound k
  obtain ⟨post,cuts⟩ := axisAt a ha
  have acquired := funded_measured_columns_and_jet_with_normals (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (q:=q)
    (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor a center (starts i center) shapeOrder one order L upper lower (div_pos posA base.property) hl
    ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ (hist i) (fees i) radius tiny late (threshold k) (reader k)
    regular ranged outer layer solve heightOk.1 preg.1 preg.2 rates.1 rates.2.1 rates.2.2.1 rates.2.2.2
    ((payment.pulse_nesting.trans past).trans unit) ratioSize amounts.1 amounts.2.1 amounts.2.2.1 amounts.2.2.2
    (chartRoom k) (columnFit k) (components i center) (reads i) post cuts
  exact ⟨⟨acquired.1,acquired.2.1⟩,acquired.2.2⟩

/-- The original quartic installation purchase, including the common block
prices, all orders of the reached source, and the selected width history. -/
def OriginalQuarticShapePurchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    : Prop :=
    let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
         quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl

theorem elect_full_quartic_measured_terminal
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (hTolerance:0<tolerance) (hShape:1≤shapeOrder) (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
         quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  intro fullOrder valid outputPrice early
  have ratioPos : 0<early.choose := early.choose_spec.1
  obtain ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,elect⟩ := elect_full_quartic_prepaid_shape_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) tensor tolerance hTolerance shapeOrder hShape unitCutoff href imm regular ranged
    hflag hsite hd outer layer firsts hn hz solve prices
  refine ⟨ratioPos,cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,?_⟩
  intro room roomPos cap compare velocity
  obtain ⟨chosen,quartic,high,orders,mc,mcPos,metric,atRequest⟩ := elect room roomPos cap compare velocity
  refine ⟨chosen,quartic,high,orders,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨ax,hx,initialPrice,hR,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,
    tiny,htiny,late,hlate,reader,threshold,_,_,shape,columnFit,pick⟩ :=
    atHeld held large
  refine ⟨ax,hx,initialPrice,hR,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap hRatio amplitudeCap hAmplitude
  obtain ⟨τ,hτ,below,t,ht,maxA,hmax,within,fee,hfee,atA⟩ :=
    pick (min ratioCap (early.choose/2)) (lt_min hRatio (half_pos ratioPos)) amplitudeCap hAmplitude
  have strict : τ<early.choose :=
    lt_of_le_of_lt (below.trans (min_le_right _ _)) (half_lt_self ratioPos)
  refine ⟨τ,hτ,below.trans (min_le_left _ _),strict,t,ht,maxA,hmax,within,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,place,rate,feesAt,history⟩ := atA A hA
  refine ⟨η,hη,u,place,?_⟩
  exact OriginalTightFeedbackHistory.spend_terminal (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=roomPos) (U:=collar) (names:=names) (rooms:=regions)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
    tolerance L α ax initialPrice fullOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u place (hShape.trans (le_max_left _ _)) (le_max_left _ _)
    hx.le hl hc.le hb (zero_lt_one.trans_le (hmin.trans large)) hA.1 regular ranged outer layer
    hτ.2 tiny late reader threshold history strict shape columnFit rate feesAt

theorem MeasuredShapePurchase.purchase_terminal_widths_observed
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor tolerance shapeOrder) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  exact MeasuredShapePurchaseFor.purchase_terminal_widths_observed (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
    tolerance shapeOrder purchase

/-- Retain the numerical statement for callers using the original quartic prices. -/
theorem MeasuredShapePurchase.purchase_terminal_widths
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor tolerance shapeOrder) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro valid outputPrice early
  obtain ⟨ratio,cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,elect⟩ :=
    MeasuredShapePurchase.purchase_terminal_widths_observed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
      tolerance shapeOrder purchase
  refine ⟨ratio,cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,?_⟩
  intro δ hδ small comparison velocity
  obtain ⟨chosen,ticket,after⟩ := elect δ hδ small comparison velocity
  exact ⟨chosen,ticket.prices,after⟩


/-- Complete divided jets of the installed physical map in its original
charts, including all the observations of each elected terminal center. -/
def InstalledReferenceCurvatureAt (order:ℕ) (early late:ℝ) : Prop :=
  ∀ i:«ι»,∀ center y:Model,y∈atlas.observationSet (fun _=>center) terminalWidth i →
    ∀ k≤order,‖αt⁻¹ • iteratedFDeriv ℝ (k+2)
      (nativePosition (Fout ∘ (pull i)) center terminalWidth) y‖≤early+1+(if k=0 then late else 1)

/-- Use exactly the funded starts stored in the measured quartic run. The
terminal bill precedes all held strengths and requests. Later prefix tables
supply a ratio ceiling and a Hessian price, and the responding graph
supplies a base ceiling. Only the Hessian retains the later prefix price. -/
theorem original_measured_reference_curvature_purchase_before_request (J:ℕ) (charge:ℝ) (cost:0≤charge)
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (solved:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) :
    ∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (held upper lower initPrice stages:ℝ),0<lower → 0≤initPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc 0 1 → τ≤rmax → (∀ j,t j∈Ioc 0 1) →
      ∀ (A fee η:ℝ),A∈Ioc 0 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∃ bmax>0,∀ (seeds:seedBank held u pl) (base:Scale) (width:Fin bCount→Scale)
        (p e:Scale), (base:ℝ)≤bmax → (base:ℝ)≤1 →
        ∀ (radius L₀ α₀ axes:ℝ) (shapeOrder G:ℕ) (fund column oldBill:ℝ)
          (fees:«ι»→FundedShapeCaps),J+1≤G →
        MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          material radius L₀ α₀ axes initPrice shapeOrder G charge fund upper lower stages column oldBill
          hist fees held τ t A fee η u pl seeds base width p e →
        let seq₀:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
          width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
        ∀ doors₀:∀ j≤bCount,ProjectionDoor (n:=n) (seq₀ j).F (seq₀ (j+1)).F,
          InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₀)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early H := by
  classical
  obtain ⟨early,earlyPos,chartPrices⟩:=elected_original_atlas_terminal_price_before_history
    («D»:=«D») (seed:=seed) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (atlas₁:=atlas) (B₁:=B) (spr₁:=spray) (q₁:=q)
    (J+1) U charge cost rawSmooth hflag hd hsite
  refine ⟨early,earlyPos,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initPrice stages lo iniNN stNN hist
  have ph:=contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨H,hH,r₁,hr₁,prefix⟩:=original_prefix_window_before_chart_grade U (recipe held)
    (fun i=>ph i.castSucc) (ph (Fin.last bCount)) J upper lower initPrice stages lo iniNN stNN
  obtain ⟨r₂,hr₂,s₂,hs₂,terminal⟩:=chartPrices hist
  refine ⟨H,hH,min r₁ r₂,lt_min hr₁ hr₂,s₂,hs₂,?_⟩
  intro τ t ht under rates A fee η aSmall amp u pl
  let bank:=criticalHistoryColumns «D» h₇ (col held u pl)
  let F:=criticalF u
  obtain ⟨bmax,hbmax,graph⟩:=prefix A τ t aSmall ht (under.trans (min_le_left _ _))
    rates bank F pl.graph_smooth
  refine ⟨bmax,hbmax,?_⟩
  intro seeds base width p e bsmall unitBase radius L₀ α₀ axes shapeOrder G fund column oldBill fees
    gradeOK measured seq₀ doors₀
  obtain ⟨payment,runDoors,_,_,_,_,_,err,ini,stagesAt,cap,_,_,starts,windows,_⟩:=measured.1
  have same:runDoors=doors₀:=Subsingleton.elim _ _
  subst runDoors
  intro i center y seen k hk
  obtain ⟨good,covered,_,_,old,_,whole,_⟩:=windows i center
  have visible:center+(e:ℝ) • y∈tsupport (atlas.cutoff i):=by
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) center e) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have jets:=terminal i (ord t) (pulseR t) (termR τ t) held _ _ _ rfl
    (original_window_lower_order good gradeOK) covered (under.trans (min_le_right _ _)) amp
  exact graph G gradeOK (installedQuarticAmplitude atlas blocks₁ analytic₁ guard₁ hg₁/4) err column base width p e bsmall unitBase ini stagesAt payment i center
    (Register n) _ (Fin bCount) (Fin 2) _ _ _ _ good rfl old _ _ whole early jets
    y visible (U.observes i visible) k hk


/-- Specialize the uniform purchase to an already supplied sequence of
requests. The earlier curvature bound is the same witness used by the
version quantified before all blocks and requests. -/
theorem original_measured_reference_curvature_purchase (J:ℕ) (charge:ℝ) (cost:0≤charge)
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (solved:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) :
    ∃ early>0,∀ (held upper lower initPrice stages:ℝ),0<lower → 0≤initPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc 0 1 → τ≤rmax → (∀ j,t j∈Ioc 0 1) →
      ∀ (A fee η:ℝ),A∈Ioc 0 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∃ bmax>0,∀ (seeds:seedBank held u pl) (base:Scale) (width:Fin bCount→Scale)
        (p e:Scale), (base:ℝ)≤bmax → (base:ℝ)≤1 →
        ∀ (radius L₀ α₀ axes:ℝ) (shapeOrder G:ℕ) (fund column oldBill:ℝ)
          (fees:«ι»→FundedShapeCaps),J+1≤G →
        MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
          (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
          material radius L₀ α₀ axes initPrice shapeOrder G charge fund upper lower stages column oldBill
          hist fees held τ t A fee η u pl seeds base width p e →
        let seq₀:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
          width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
        ∀ doors₀:∀ j≤bCount,ProjectionDoor (n:=n) (seq₀ j).F (seq₀ (j+1)).F,
          InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₀)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early H := by
  obtain ⟨early,positive,paid⟩:=original_measured_reference_curvature_purchase_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms) (material:=material) J charge cost hflag hsite hd solved
  exact ⟨early,positive,paid blocks analytic hα guard hg⟩

/-- A purchased history retains its original graph, polar seeds and funded
starts, with the divided curvature bound on the same physical map. -/
def PricedQuarticTerminalHistoryWithCurvature
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (J:ℕ) (early late:ℝ) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
        ∃ (width : Fin bCount→Scale) (p e : Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e ∧
          let seq₁:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
            width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
          ∀ doors₁:∀ j≤bCount,ProjectionDoor (n:=n) (seq₁ j).F (seq₁ (j+1)).F,
            InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early late

/-- Impose the curvature ceiling through the original base-width choice.
All comparisons are carried by the same widths and projection doors. -/
theorem PricedQuarticTerminalHistory.with_curvature
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (J:ℕ) (early late bmax:ℝ) (bpos:0<bmax)
    (history:PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl)
    (curvature:∀ (seeds:seedBank held u pl) (base:Scale) (width:Fin bCount→Scale) (p e:Scale),
      (base:ℝ)≤bmax → (base:ℝ)≤1 →
      MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e →
      let seq₁:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
      ∀ doors₁:∀ j≤bCount,ProjectionDoor (n:=n) (seq₁ j).F (seq₁ (j+1)).F,
        InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early late) :
    PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early late := by
  obtain ⟨seeds,last,lastPos,chooseBase⟩:=history
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,under,unit,lastBound,tables,width,p,e,ordinary,pulse,terminal,ratio,small,comparison,run⟩:=
    chooseBase (min desiredBound bmax) (lt_min boundPos bpos)
  refine ⟨base,under.trans (min_le_left _ _),unit,lastBound,tables,width,p,e,
    ordinary,pulse,terminal,ratio,small,comparison,run,?_⟩
  exact curvature seeds base width p e (under.trans (min_le_right _ _)) unit run

/-- The terminal curvature price is fixed before every request sequence.
The later choices of ratio, amplitude and base width attach that same
price to the full original terminal history. -/
theorem original_measured_reference_curvature_history_before_request
    (tensor:Fibre≃ₗ[ℝ]SymmetricSquare Model) (basis₀:Module.Basis (Fin n) ℝ Model)
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart:«ι»→M) (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (packetRadius:ℝ) (J:ℕ) (charge:ℝ) (cost:0≤charge) :
    ∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (held upper lower initialPrice stages:ℝ),0<lower → 0≤initialPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc 0 1 → τ≤rmax → (∀ j,t j∈Ioc 0 1) →
      ∀ (A fee η:ℝ),A∈Ioc 0 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∀ (radius L₀ α₀ axisPrice:ℝ) (shapeOrder G:ℕ) (fund column bill:ℝ)
        (fees:«ι»→FundedShapeCaps),J+1≤G →
      PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl →
      PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early H := by
  obtain ⟨early,positive,bought⟩:=original_measured_reference_curvature_purchase_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms) (material:=tensor) J charge cost hflag hsite hd solve
  refine ⟨early,positive,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages lo initialNN stagesNN hist
  obtain ⟨H,hH,rmax,hr,amax,ha,consume⟩:=
    bought blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages lo initialNN stagesNN hist
  refine ⟨H,hH,rmax,hr,amax,ha,?_⟩
  intro τ t ht under rates A fee η aSmall amp u pl radius L₀ α₀ axisPrice shapeOrder G fund column bill fees gradeOK history
  obtain ⟨bmax,hbmax,atBase⟩:=consume τ t ht under rates A fee η aSmall amp u pl
  apply PricedQuarticTerminalHistory.with_curvature
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
    (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u pl J early H bmax hbmax history
  intro seeds base width p e small unit run
  exact atBase seeds base width p e small unit radius L₀ α₀ axisPrice shapeOrder G fund column bill fees gradeOK run


/-- On a fixed original collar, pay the shape and two-column schedules
before choosing any held strength or request sequence. The supplied
history chooser is used with smaller ratio and amplitude ceilings, so
the transfer blocks, initial amplitude and reference data are retained. -/
theorem original_fixed_collar_terminal_purchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (packetPositive:0<packetRadius) (radius:ℝ) (radiusPositive:0<radius)
    (shapeOrder:ℕ) (shapePositive:1≤shapeOrder) (charge:ℝ) (chargeNonnegative:0≤charge)
    (regular:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) :
    ∃ minimum≥(1:ℝ),∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (G:ℕ),shapeOrder+1≤G → ∀ held≥minimum,
      ∀ (L₀ α₀ axisPrice initialPrice upper lower stages column bill fund:ℝ),
      0≤axisPrice → 0<lower → 0≤column → 0≤bill →
      ∀ (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps),
      (∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
          hist fees held τ t A fee η u pl) →
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  classical
  let Idx:=↥rooms.centers
  let ec (a:Idx):=atlas.chart (rooms.chart a.1)
  let K (a:Idx):=Metric.closedBall ((ec a) a.1) (rooms.radius a.1/8)
  let Ω (a:Idx):=Metric.ball ((ec a) a.1) (rooms.radius a.1/4)
  have nested (a:Idx):K a⊆Ω a:=
    Metric.closedBall_subset_ball (by dsimp only [K,Ω]; linarith [rooms.positive a.1])
  have target (a:Idx):Ω a⊆(ec a).target:=by
    intro x hx
    have hr:=rooms.positive a.1
    have inside:=rooms.supported a.1 x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a.1/4≤rooms.radius a.1 by linarith) hx))
    exact U.patch_target _ inside.1
  obtain ⟨minimum,oneMinimum,summer⟩:=exists_elected_shape_atlas_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (h:=qFrame) tensor rawSmooth ec (fun a=>atlas.smoothChart (rooms.chart a.1))
    shapeOrder shapePositive K Ω (fun _=>isCompact_closedBall _ _) (fun _=>Metric.isOpen_ball)
    nested target (fun _=>charge) (fun _=>radius) (fun _=>chargeNonnegative) (fun _=>radiusPositive)
  refine ⟨minimum,oneMinimum,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hl hc hb hist fees chooseHistory
  let costs:=fun a:↥rooms.centers=>fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
    shapeOrder bCount qFrame upper lower hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ 2
  obtain ⟨tiny,htiny,late,hlate,shape⟩:=summer held large costs
  obtain ⟨reader,threshold,readerPos,thresholdPos,columnFit,t₀,posT,aMax,posA,_,_,spend⟩:=
    finite_two_column_schedule (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame)
      (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2)
      costs axisPrice tiny late hx htiny hlate
  let valid (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  let outputPrice:=completePacketOutputBound bCount ((2*n-1)-n)
  let ratioPurchase:=original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _=>1)
    (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
    (fun i x=>(fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos packetPositive (by norm_num))
  have ratioPositive:0<ratioPurchase.choose:=ratioPurchase.choose_spec.1
  intro ratioCap ratioCapPos amplitudeCap amplitudeCapPos
  obtain ⟨τ,hτ,under,t,ht,maxA,maxAPos,ampUnder,fee,feePos,pickGraph⟩:=
    chooseHistory (min ratioCap (min t₀ (ratioPurchase.choose/2)))
      (lt_min ratioCapPos (lt_min posT (half_pos ratioPositive)))
      (min amplitudeCap aMax) (lt_min amplitudeCapPos posA)
  have scheduleRatio:τ≤t₀:=under.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ratioSmall:τ<ratioPurchase.choose:=lt_of_le_of_lt
    (under.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self ratioPositive)
  refine ⟨τ,hτ,under.trans (min_le_left _ _),t,ht,maxA,maxAPos,
    ampUnder.trans (min_le_left _ _),fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=pickGraph A hA
  let initialAmplitude:=installedQuarticAmplitude atlas blocks₁ analytic₁ guard₁ hg₁
  have ampOne:initialAmplitude≤1:=
    (installedQuarticAmplitude_spec atlas blocks₁ analytic₁ hα₁ guard₁ hg₁).2.1.le
  have selected (old:ℝ) (bound:old≤τ^2*(initialAmplitude/4)/((bCount:ℝ)+2)):=
    spend τ A initialAmplitude old t ⟨hτ.1,scheduleRatio⟩
      ⟨hA.1,(hA.2.le.trans ampUnder).trans (min_le_right _ _)⟩ ht ampOne bound
  have rate:τ*(2*(1+(2:ℝ))*axisPrice)≤1:=
    (selected (τ^2*(initialAmplitude/4)/((bCount:ℝ)+2)) le_rfl).1
  refine ⟨η,hη,u,pl,?_⟩
  exact OriginalTightFeedbackHistory.spend_terminal
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
    (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius packetPositive
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u pl shapePositive enough hx hl hc hb
    (zero_lt_one.trans_le (oneMinimum.trans large)) hA.1 regular ranged outer layer
    hτ.2 tiny late reader threshold history ratioSmall shape columnFit rate
    (fun old bound=>(selected old bound).2)


/-- Choose the fixed collar's held threshold and curvature price before
all requests. Every later physical map is selected once from the supplied
history family, with its original funded widths and the same early price. -/
theorem original_fixed_collar_curvature_purchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (packetPositive:0<packetRadius) (radius:ℝ) (radiusPositive:0<radius)
    (shapeOrder J:ℕ) (shapePositive:1≤shapeOrder) (charge:ℝ) (chargeNonnegative:0≤charge)
    (regular:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) :
    ∃ minimum≥(1:ℝ),∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (G:ℕ),shapeOrder+1≤G → J+1≤G → ∀ held≥minimum,
      ∀ (L₀ α₀ axisPrice initialPrice upper lower stages column bill fund:ℝ),
      0≤axisPrice → 0≤initialPrice → 0<lower → 0≤stages → 0≤column → 0≤bill →
      ∀ (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps),
      (∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
          hist fees held τ t A fee η u pl) →
      ∃ H>0,
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early H := by
  obtain ⟨minimum,oneMinimum,payTerminal⟩:=original_fixed_collar_terminal_purchase
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius packetPositive
    radius radiusPositive shapeOrder shapePositive charge chargeNonnegative regular ranged outer layer
  obtain ⟨early,earlyPos,payCurvature⟩:=original_measured_reference_curvature_history_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius J charge chargeNonnegative
  refine ⟨minimum,oneMinimum,early,earlyPos,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough high held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hi hl hs hc hb hist fees chooseHistory
  have priced:=payTerminal blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hl hc hb hist fees chooseHistory
  obtain ⟨H,hH,rmax,hr,amax,ha,curve⟩:=
    payCurvature blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages hl hi hs hist
  refine ⟨H,hH,?_⟩
  intro ratioCap ratioPositive amplitudeCap amplitudePositive
  obtain ⟨τ,hτ,under,t,ht,maxA,maxAPos,ampUnder,fee,feePos,pickGraph⟩:=
    priced (min ratioCap rmax) (lt_min ratioPositive hr)
      (min amplitudeCap (min 1 amax)) (lt_min amplitudePositive (lt_min zero_lt_one ha))
  refine ⟨τ,hτ,under.trans (min_le_left _ _),t,ht,maxA,maxAPos,
    ampUnder.trans (min_le_left _ _),fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=pickGraph A hA
  have unitA:A≤1:=
    hA.2.le.trans (ampUnder.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ampA:A≤amax:=
    hA.2.le.trans (ampUnder.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have amp:A*termR τ t≤amax:=
    (mul_le_of_le_one_right hA.1.le ratioOne).trans ampA
  refine ⟨η,hη,u,pl,?_⟩
  exact curve τ t hτ (under.trans (min_le_right _ _)) ht A fee η ⟨hA.1,unitA⟩ amp u pl
    radius L₀ α₀ axisPrice shapeOrder G fund column bill fees high history


def MeasuredQuarticTerminalRunWithObserver (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (observer:ℕ→ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Scale) (width : Fin bCount → Scale) (p e : Scale) : Prop :=
  MeasuredTerminalRunFor (keepNormals:=true) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e ∧
  ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n)
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) j).F
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) (j+1)).F,
    OriginalMeasuredFeedbackAtObserver (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) G observer L₀ α₀

/-- The legacy reader uses the same concrete widths and the same paid doors. -/
theorem MeasuredQuarticTerminalRunWithObserver.to_measured (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (observer:ℕ→ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Scale) (width : Fin bCount → Scale) (p e : Scale)
    (paid : MeasuredQuarticTerminalRunWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e) :
    MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e := by
  obtain ⟨run,doors,rows⟩ := paid
  exact ⟨run,doors,rows.to_measured⟩


def PricedQuarticTerminalHistoryWithObserver
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (observer:ℕ→ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
        ∃ (width : Fin bCount→Scale) (p e : Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredQuarticTerminalRunWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e

theorem OriginalTightFeedbackHistoryWithObserver.spend_terminal
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (observer:ℕ→ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (one : 1≤shapeOrder) (order : shapeOrder+1≤G) (hx : 0≤axisPrice) (hl : 0<lower) (hc : 0≤column) (hb : 0≤bill)
    (heldPos : 0<held) (posA : 0<A)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (unitRatio : τ≤1) (tiny late : ℝ) (reader threshold : ↥rooms.centers→ℝ)
    (history : OriginalTightFeedbackHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    τ<early.choose →
    let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
      shapeOrder bCount qFrame upper lower hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ 2
    (∀ a:↥rooms.centers,ElectedShapeChartRoom
      («D»:=«D») (seed:=seed) (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight)
      (weak:=weak) (fields:=fields) (h:=qFrame) tensor (atlas.chart (rooms.chart a.1)) rawSmooth shapeOrder
      (Metric.closedBall (atlas.chart (rooms.chart a.1) a.1) (rooms.radius a.1/8))
      (Metric.ball (atlas.chart (rooms.chart a.1) a.1) (rooms.radius a.1/4)) charge radius held (costs a) tiny late) →
    (∀ a,columnRoom (costs a) (threshold a) (reader a)) →
    τ*(2*(1+(2:ℝ))*axisPrice)≤1 →
    (∀ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) → ∀ a : ↥rooms.centers,
      A*totalRatio τ t≤tiny ∧ cap+τ+A*totalRatio τ t≤late ∧
      A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) →
    PricedQuarticTerminalHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  intro valid outputPrice early ratioSmall costs chartRoom columnFit ratioSize actualFees
  obtain ⟨seeds,chooseBase⟩ := history
  obtain ⟨_,last,lastPos,allCenters⟩ := seeds.original_terminal_width
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    tensor basis₀ href imm rawSmooth hd hflag hsite solve.2.1 smoothWeight chart charts
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,small,unit,tables,width,p,e,payment,doors,entrance,heightOk,first,feedback,axisAt,
    error₀,init,fixed,cap,oldBound,reads,starts,components⟩ :=
    chooseBase (min desiredBound (last/2)) (lt_min boundPos (half_pos lastPos))
  have prior (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin bCount := ⟨j,by omega⟩
      rw [show j+1=l.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have allWidth (l : Fin bCount) : (width l:ℝ)≤base :=
    (payment.ordinary_nesting l).trans (prior l.val l.isLt.le)
  have pulse : (p:ℝ)≤base := payment.pulse_nesting.trans (prior bCount le_rfl)
  have ratio : (e:ℝ)/(p:ℝ)=τ :=
    (paid_chart_rate_identities U (recipe held) (criticalHistoryColumns «D» h₇ (col held u pl))
      (criticalF u) grade t τ (entry/4) A base width p e payment).2.2.2.symm
  have terminal : (e:ℝ)≤p := by
    simpa only [one_mul] using (div_le_iff₀ p.property).mp (ratio.trans_le unitRatio)
  have lastHalf := small.trans (min_le_right _ _)
  have smaller := lt_of_le_of_lt (terminal.trans (pulse.trans lastHalf)) (half_lt_self lastPos)
  refine ⟨base,small.trans (min_le_left _ _),unit,lastHalf,tables,width,p,e,allWidth,
    pulse,terminal,ratio,smaller,allCenters e p (ratio.trans_lt ratioSmall) smaller,?_,⟨doors,feedback⟩⟩
  refine ⟨payment,doors,entrance,heightOk,first,?_,axisAt,error₀,init,fixed,cap,oldBound,reads,starts,components,?_⟩
  · intro c
    obtain ⟨s₁,hi⟩:=feedback.to_measured.2 c
    exact ⟨s₁,hi.ordinary⟩
  intro a ha center
  let k : ↥rooms.centers := ⟨a,ha⟩
  let i := rooms.chart a
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  let F := criticalF u
  let L := A/(base:ℝ)
  have rates := paid_chart_rate_identities U (recipe held) bank F _ t τ (entry/4) A base width p e payment
  have preg := original_prefix_smooth_immersions (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (doors:=doors) href imm regular ranged heldPos solve
    (bCount+1) le_rfl
  have past := prior bCount le_rfl
  have amounts := actualFees cap oldBound k
  obtain ⟨post,cuts⟩ := axisAt a ha
  have acquired := funded_measured_columns_and_jet_with_normals (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (q:=q)
    (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor a center (starts i center) shapeOrder one order L upper lower (div_pos posA base.property) hl
    ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ (hist i) (fees i) radius tiny late (threshold k) (reader k)
    regular ranged outer layer solve heightOk.1 preg.1 preg.2 rates.1 rates.2.1 rates.2.2.1 rates.2.2.2
    ((payment.pulse_nesting.trans past).trans unit) ratioSize amounts.1 amounts.2.1 amounts.2.2.1 amounts.2.2.2
    (chartRoom k) (columnFit k) (components i center) (reads i) post cuts
  exact ⟨⟨acquired.1,acquired.2.1⟩,acquired.2.2⟩

def PricedQuarticTerminalHistoryWithObserverAndCurvature
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (observer:ℕ→ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (J:ℕ) (early late:ℝ) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
        ∃ (width : Fin bCount→Scale) (p e : Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredQuarticTerminalRunWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e ∧
          let seq₁:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
            width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
          ∀ doors₁:∀ j≤bCount,ProjectionDoor (n:=n) (seq₁ j).F (seq₁ (j+1)).F,
            InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early late

theorem PricedQuarticTerminalHistoryWithObserver.with_curvature
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (observer:ℕ→ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (J:ℕ) (early late bmax:ℝ) (bpos:0<bmax)
    (history:PricedQuarticTerminalHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl)
    (curvature:∀ (seeds:seedBank held u pl) (base:Scale) (width:Fin bCount→Scale) (p e:Scale),
      (base:ℝ)≤bmax → (base:ℝ)≤1 →
      MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e →
      let seq₁:=realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
      ∀ doors₁:∀ j≤bCount,ProjectionDoor (n:=n) (seq₁ j).F (seq₁ (j+1)).F,
        InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early late) :
    PricedQuarticTerminalHistoryWithObserverAndCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early late := by
  obtain ⟨seeds,last,lastPos,chooseBase⟩:=history
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,under,unit,lastBound,tables,width,p,e,ordinary,pulse,terminal,ratio,small,comparison,run⟩:=
    chooseBase (min desiredBound bmax) (lt_min boundPos bpos)
  refine ⟨base,under.trans (min_le_left _ _),unit,lastBound,tables,width,p,e,
    ordinary,pulse,terminal,ratio,small,comparison,run,?_⟩
  exact curvature seeds base width p e (under.trans (min_le_right _ _)) unit (MeasuredQuarticTerminalRunWithObserver.to_measured (material:=tensor)
     radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
     hist fees held τ t A fee η u pl seeds base width p e run)

theorem original_observer_reference_curvature_history_before_request
    (tensor:Fibre≃ₗ[ℝ]SymmetricSquare Model) (basis₀:Module.Basis (Fin n) ℝ Model)
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart:«ι»→M) (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (packetRadius:ℝ) (J:ℕ) (charge:ℝ) (cost:0≤charge) :
    ∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (held upper lower initialPrice stages:ℝ),0<lower → 0≤initialPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc 0 1 → τ≤rmax → (∀ j,t j∈Ioc 0 1) →
      ∀ (A fee η:ℝ),A∈Ioc 0 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∀ (radius L₀ α₀ axisPrice:ℝ) (shapeOrder G:ℕ) (observer:ℕ→ℕ) (fund column bill:ℝ)
        (fees:«ι»→FundedShapeCaps),J+1≤G →
      PricedQuarticTerminalHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl →
      PricedQuarticTerminalHistoryWithObserverAndCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early H := by
  obtain ⟨early,positive,bought⟩:=original_measured_reference_curvature_purchase_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms) (material:=tensor) J charge cost hflag hsite hd solve
  refine ⟨early,positive,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages lo initialNN stagesNN hist
  obtain ⟨H,hH,rmax,hr,amax,ha,consume⟩:=
    bought blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages lo initialNN stagesNN hist
  refine ⟨H,hH,rmax,hr,amax,ha,?_⟩
  intro τ t ht under rates A fee η aSmall amp u pl radius L₀ α₀ axisPrice shapeOrder G observer fund column bill fees gradeOK history
  obtain ⟨bmax,hbmax,atBase⟩:=consume τ t ht under rates A fee η aSmall amp u pl
  apply PricedQuarticTerminalHistoryWithObserver.with_curvature
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
    (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
    radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
    hist fees held τ t A fee η u pl J early H bmax hbmax history
  intro seeds base width p e small unit run
  exact atBase seeds base width p e small unit radius L₀ α₀ axisPrice shapeOrder G fund column bill fees gradeOK run

theorem original_fixed_collar_observer_terminal_purchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (packetPositive:0<packetRadius) (radius:ℝ) (radiusPositive:0<radius)
    (shapeOrder:ℕ) (shapePositive:1≤shapeOrder) (charge:ℝ) (chargeNonnegative:0≤charge)
    (regular:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) :
    ∃ minimum≥(1:ℝ),∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (G:ℕ) (observer:ℕ→ℕ),shapeOrder+1≤G → ∀ held≥minimum,
      ∀ (L₀ α₀ axisPrice initialPrice upper lower stages column bill fund:ℝ),
      0≤axisPrice → 0<lower → 0≤column → 0≤bill →
      ∀ (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps),
      (∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightFeedbackHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
          hist fees held τ t A fee η u pl) →
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          PricedQuarticTerminalHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  classical
  let Idx:=↥rooms.centers
  let ec (a:Idx):=atlas.chart (rooms.chart a.1)
  let K (a:Idx):=Metric.closedBall ((ec a) a.1) (rooms.radius a.1/8)
  let Ω (a:Idx):=Metric.ball ((ec a) a.1) (rooms.radius a.1/4)
  have nested (a:Idx):K a⊆Ω a:=
    Metric.closedBall_subset_ball (by dsimp only [K,Ω]; linarith [rooms.positive a.1])
  have target (a:Idx):Ω a⊆(ec a).target:=by
    intro x hx
    have hr:=rooms.positive a.1
    have inside:=rooms.supported a.1 x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a.1/4≤rooms.radius a.1 by linarith) hx))
    exact U.patch_target _ inside.1
  obtain ⟨minimum,oneMinimum,summer⟩:=exists_elected_shape_atlas_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (h:=qFrame) tensor rawSmooth ec (fun a=>atlas.smoothChart (rooms.chart a.1))
    shapeOrder shapePositive K Ω (fun _=>isCompact_closedBall _ _) (fun _=>Metric.isOpen_ball)
    nested target (fun _=>charge) (fun _=>radius) (fun _=>chargeNonnegative) (fun _=>radiusPositive)
  refine ⟨minimum,oneMinimum,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ G observer enough held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hl hc hb hist fees chooseHistory
  let costs:=fun a:↥rooms.centers=>fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
    shapeOrder bCount qFrame upper lower hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ 2
  obtain ⟨tiny,htiny,late,hlate,shape⟩:=summer held large costs
  obtain ⟨reader,threshold,readerPos,thresholdPos,columnFit,t₀,posT,aMax,posA,_,_,spend⟩:=
    finite_two_column_schedule (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame)
      (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2)
      costs axisPrice tiny late hx htiny hlate
  let valid (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  let outputPrice:=completePacketOutputBound bCount ((2*n-1)-n)
  let ratioPurchase:=original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _=>1)
    (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
    (fun i x=>(fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos packetPositive (by norm_num))
  have ratioPositive:0<ratioPurchase.choose:=ratioPurchase.choose_spec.1
  intro ratioCap ratioCapPos amplitudeCap amplitudeCapPos
  obtain ⟨τ,hτ,under,t,ht,maxA,maxAPos,ampUnder,fee,feePos,pickGraph⟩:=
    chooseHistory (min ratioCap (min t₀ (ratioPurchase.choose/2)))
      (lt_min ratioCapPos (lt_min posT (half_pos ratioPositive)))
      (min amplitudeCap aMax) (lt_min amplitudeCapPos posA)
  have scheduleRatio:τ≤t₀:=under.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ratioSmall:τ<ratioPurchase.choose:=lt_of_le_of_lt
    (under.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self ratioPositive)
  refine ⟨τ,hτ,under.trans (min_le_left _ _),t,ht,maxA,maxAPos,
    ampUnder.trans (min_le_left _ _),fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=pickGraph A hA
  let initialAmplitude:=installedQuarticAmplitude atlas blocks₁ analytic₁ guard₁ hg₁
  have ampOne:initialAmplitude≤1:=
    (installedQuarticAmplitude_spec atlas blocks₁ analytic₁ hα₁ guard₁ hg₁).2.1.le
  have selected (old:ℝ) (bound:old≤τ^2*(initialAmplitude/4)/((bCount:ℝ)+2)):=
    spend τ A initialAmplitude old t ⟨hτ.1,scheduleRatio⟩
      ⟨hA.1,(hA.2.le.trans ampUnder).trans (min_le_right _ _)⟩ ht ampOne bound
  have rate:τ*(2*(1+(2:ℝ))*axisPrice)≤1:=
    (selected (τ^2*(initialAmplitude/4)/((bCount:ℝ)+2)) le_rfl).1
  refine ⟨η,hη,u,pl,?_⟩
  exact OriginalTightFeedbackHistoryWithObserver.spend_terminal
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
    (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius packetPositive
    radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
    hist fees held τ t A fee η u pl shapePositive enough hx hl hc hb
    (zero_lt_one.trans_le (oneMinimum.trans large)) hA.1 regular ranged outer layer
    hτ.2 tiny late reader threshold history ratioSmall shape columnFit rate
    (fun old bound=>(selected old bound).2)

theorem original_fixed_collar_observer_curvature_purchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (packetPositive:0<packetRadius) (radius:ℝ) (radiusPositive:0<radius)
    (shapeOrder J:ℕ) (shapePositive:1≤shapeOrder) (charge:ℝ) (chargeNonnegative:0≤charge)
    (regular:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) :
    ∃ minimum≥(1:ℝ),∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (G:ℕ) (observer:ℕ→ℕ),shapeOrder+1≤G → J+1≤G → ∀ held≥minimum,
      ∀ (L₀ α₀ axisPrice initialPrice upper lower stages column bill fund:ℝ),
      0≤axisPrice → 0≤initialPrice → 0<lower → 0≤stages → 0≤column → 0≤bill →
      ∀ (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps),
      (∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightFeedbackHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
          hist fees held τ t A fee η u pl) →
      ∃ H>0,
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          PricedQuarticTerminalHistoryWithObserverAndCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G observer charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early H := by
  obtain ⟨minimum,oneMinimum,payTerminal⟩:=original_fixed_collar_observer_terminal_purchase
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius packetPositive
    radius radiusPositive shapeOrder shapePositive charge chargeNonnegative regular ranged outer layer
  obtain ⟨early,earlyPos,payCurvature⟩:=original_observer_reference_curvature_history_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius J charge chargeNonnegative
  refine ⟨minimum,oneMinimum,early,earlyPos,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ G observer enough high held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hi hl hs hc hb hist fees chooseHistory
  have priced:=payTerminal blocks₁ analytic₁ hα₁ guard₁ hg₁ G observer enough held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hl hc hb hist fees chooseHistory
  obtain ⟨H,hH,rmax,hr,amax,ha,curve⟩:=
    payCurvature blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages hl hi hs hist
  refine ⟨H,hH,?_⟩
  intro ratioCap ratioPositive amplitudeCap amplitudePositive
  obtain ⟨τ,hτ,under,t,ht,maxA,maxAPos,ampUnder,fee,feePos,pickGraph⟩:=
    priced (min ratioCap rmax) (lt_min ratioPositive hr)
      (min amplitudeCap (min 1 amax)) (lt_min amplitudePositive (lt_min zero_lt_one ha))
  refine ⟨τ,hτ,under.trans (min_le_left _ _),t,ht,maxA,maxAPos,
    ampUnder.trans (min_le_left _ _),fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=pickGraph A hA
  have unitA:A≤1:=
    hA.2.le.trans (ampUnder.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ampA:A≤amax:=
    hA.2.le.trans (ampUnder.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have amp:A*termR τ t≤amax:=
    (mul_le_of_le_one_right hA.1.le ratioOne).trans ampA
  refine ⟨η,hη,u,pl,?_⟩
  exact curve τ t hτ (under.trans (min_le_right _ _)) ht A fee η ⟨hA.1,unitA⟩ amp u pl
    radius L₀ α₀ axisPrice shapeOrder G observer fund column bill fees high history

section FixedFlightReturnBudget

/-- Reserve the actual 514 reader derivatives while retaining a Taylor
order whose gain is strictly larger than the prescribed mean-error rate. -/
theorem fixed_flight_return_budget {e:ℝ} (positive:0<e) (small:e≤1/4) (L:ℕ)
    (returns:4<((L:ℝ)+1)*(32*e/10000)) :
    let p:=L-520
    520≤L ∧ p+517≤L ∧ (7/4:ℝ)<((p:ℝ)+1)*(e/640) ∧
      (9/8:ℝ)+1/64<((p:ℝ)+1)*(e/640) := by
  intro p
  have depth:520≤L:=by
    by_contra insufficient
    have limited:(L:ℝ)≤519:=by exact_mod_cast (show L≤519 by omega)
    have capped:=mul_le_mul_of_nonneg_left small
      (show 0≤(L:ℝ)+1 by positivity)
    nlinarith only [returns,limited,capped]
  have kept:p+520=L:=by dsimp only [p]; exact Nat.sub_add_cancel depth
  have castKept:(p:ℝ)+520=(L:ℝ):=by exact_mod_cast kept
  have total:(1250:ℝ)<((L:ℝ)+1)*e:=by nlinarith only [returns]
  have product:((p:ℝ)+1)*e=((L:ℝ)+1)*e-520*e:=by rw [←castKept]; ring
  have long:(1120:ℝ)<((p:ℝ)+1)*e:=by rw [product]; nlinarith only [total,small]
  have gain:(7/4:ℝ)<((p:ℝ)+1)*(e/640):=by nlinarith only [long]
  exact ⟨depth,by omega,gain,by linarith only [gain]⟩

/-- The quote is purchased three orders above the Taylor offset as well.
Its complete 514-derivative reader allowance is still part of the
original quartic source order. -/
theorem quarticFeedback_augmented_reader_order (m L p:ℕ) (paid:p+517≤L) :
    let J:=quarticFeedbackBase (m+p+3) L (0:Fin 2).castSucc+3
    J+514≤quarticFeedbackOrder m L := by
  intro J
  change m+p+3+2*(L+1)+3+514≤m+5+3*L
  omega

/-- The enlarged physical flight remains in the original interpolation
band. Its gain depends only on the block exponent. -/
theorem fixed_flight_exponent_band {e:ℝ} (positive:0<e) :
    let z:=e-2*(e/640)
    0<z ∧ e-e/256≤z ∧ z≤e := by
  intro z
  dsimp only [z]
  constructor
  · linarith only [positive]
  constructor <;> linarith only [positive]

theorem fixed_flight_scale_gaps {e x β:ℝ} (fine:e≤x) :
    let z:=e-2*(e/640)
    e/640≤x/2-z/2 ∧ e/640-β≤x/2-β-z/2 := by
  intro z
  dsimp only [z]
  constructor <;> linarith only [fine]

/-- The physical wavelength and the enlarged flight have a positive
power ratio; the second estimate keeps the separate cutoff loss β. -/
theorem fixed_flight_scale_ratios {e x β h:ℝ} (positive:0<h) (small:h≤1) (fine:e≤x) :
    let z:=e-2*(e/640)
    h^(x/2)/h^(z/2)≤h^(e/640) ∧
      h^(x/2-β)/h^(z/2)≤h^(e/640-β) := by
  intro z
  have gaps:=fixed_flight_scale_gaps (β:=β) fine
  constructor
  · rw [←Real.rpow_sub positive]
    exact Real.rpow_le_rpow_of_exponent_ge positive small gaps.1
  · rw [←Real.rpow_sub positive]
    exact Real.rpow_le_rpow_of_exponent_ge positive small gaps.2

/-- Buy a Taylor remainder ceiling before the first amplitude. The same
ceiling works for every smaller amplitude and every already bounded
ratio between wavelength and flight radius. -/
theorem exists_fixed_flight_taylor_entry {e:ℝ} (positive:0<e) (small:e≤1/4) (L:ℕ)
    (returns:4<((L:ℝ)+1)*(32*e/10000))
    (K c ε₀:ℝ) (cost:0≤K) (scale:0≤c) (tolerance:0<ε₀) :
    let p:=L-520
    ∃ entry>0,entry≤1 ∧ ∀ h:ℝ,0<h→h≤entry→
      ∀ t:ℝ,0≤t→t≤c*h^(e/640)→K*t^(p+1)≤ε₀*h^(9/8:ℝ) := by
  intro p
  have paidOrder:=fixed_flight_return_budget positive small L returns
  let power:=((p:ℝ)+1)*(e/640)
  let gap:=power-(9/8:ℝ)
  have gapPos:0<gap:=by
    have reserve:=paidOrder.2.2.2
    dsimp only [gap,power,p] at *
    linarith only [reserve]
  let budget:=K*c^(p+1)
  have budgetNN:0≤budget:=mul_nonneg cost (pow_nonneg scale _)
  have bought:=fixedSourceThreshold_spec budgetNN gapPos tolerance
  refine ⟨min 1 (fixedSourceThreshold budget gap ε₀),lt_min zero_lt_one bought.1,
    min_le_left _ _,?_⟩
  intro h hp used t ht bound
  have spent:=bought.2.2 h 1 hp (used.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    budget budgetNN le_rfl
  have absorbed:h^gap*budget≤ε₀:=by
    simpa only [one_mul,mul_one,pow_one] using spent
  have powers:(h^(e/640))^(p+1)=h^power:=by
    rw [←Real.rpow_mul_natCast hp.le]
    congr 1
    dsimp only [power]
    push_cast
    ring
  have split:h^power=h^gap*h^(9/8:ℝ):=by
    rw [←Real.rpow_add hp]
    congr 1
    dsimp only [gap]
    ring
  calc
    K*t^(p+1)≤K*(c*h^(e/640))^(p+1):=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht bound _) cost
    _=budget*h^power:=by rw [mul_pow,powers]; dsimp only [budget]; ring
    _=(h^gap*budget)*h^(9/8:ℝ):=by rw [split]; ring
    _≤ε₀*h^(9/8:ℝ):=
      mul_le_mul_of_nonneg_right absorbed (Real.rpow_nonneg hp.le _)

end FixedFlightReturnBudget

/-- In stage zero the high prefix grade used above already covers the
actual smoothing moments and their one-derivative shift. -/
theorem physical_first_curvature_grade {comparison velocity:ℕ→ℝ≥0}
    (prices:ObservedQuarticBlockPrices blocks comparison velocity) (shapeOrder:ℕ) :
    let m₁:=(blocks.block 1).grade
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
    let G:=max (fullOrder+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
    J+513+1≤G := by
  intro m₁ J fullOrder G
  have enough:J+514≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0):=by
    have paid:=(native_quartic_moment_orders n 0 m₁).2
    simpa only [J,m₁,(prices.prices 1).1,physicalQuarticFeedbackOrder] using paid
  have full:physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)≤fullOrder:=
    (Nat.le_succ _).trans (le_max_right _ _)
  exact (show J+513+1≤fullOrder+1 by omega).trans (le_max_left _ _)

end PurchasedTerminalWidths


/-- Apply the grouped election to the buffered material on the prescribed
smooth reference. Its seed, inventory, integer search region, old and bank
cutoff libraries and raw coefficient parameter survive the election. -/
theorem BufferedGaussianMaterialData.elect_grouped_measured_material_for {keepNormals : Bool}
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (source : BufferedGaussianMaterialData f imm g neighborhoods Nmin g₀ h₇ height s dist cb db lim) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          ∀ {dim : ℕ} (rowNames : Fin dim≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n))),
          FundedGroupedPencilFiberFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
            (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
            (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
            (names:=rowNames) (material:=material) imm r Nmin f₀ (fun _ => contMDiff_const) t old bank w region := by
  intro hd
  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,menu⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  intro region vol dim rowNames
  exact NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data_for (keepNormals:=keepNormals)
    (hh:=hh) (seed:=seed) (b:=_) («D»:=«D») (g:=g) (C:=C) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (weight:=weight)
    (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=rowNames) (material:=material)
    large unitCutoff href imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank library w region (menu region vol)

theorem BufferedGaussianMaterialData.elect_grouped_measured_material
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (source : BufferedGaussianMaterialData f imm g neighborhoods Nmin g₀ h₇ height s dist cb db lim) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          ∀ {dim : ℕ} (rowNames : Fin dim≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n))),
          FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
            (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
            (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
            (names:=rowNames) (material:=material) imm r Nmin f₀ (fun _ => contMDiff_const) t old bank w region := by
  exact BufferedGaussianMaterialData.elect_grouped_measured_material_for (keepNormals:=false) (hh:=hh) (atlas:=atlas) (material:=material)
    large unitCutoff href imm neighborhoods Nmin source


section CanonicalMeasuredMaterial

open Module GlobalEmbedding.Upgrade SignedPencils SignedPencils.P03 SignedPencils.P04

/-- The inventory accounts for the ordinary rows, the spare pulse row
and the remaining reference-normal rows in the critical target. -/
theorem inventory_measured_output_count («D» : NativeInventory IM M n pos) :
    criticalDim n-n=«D».beforePulse+(1+((2*n-1)-n)) := by
  have step (k : ℕ) : (k+1).choose 2=k.choose 2+k := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  have first := step (n-1)
  rw [Nat.sub_add_cancel (show 1≤n from pos)] at first
  have second := step n
  have sourceCount : criticalDim n=(n+1).choose 2 := by
    simp [criticalDim,Nat.choose_two_right,Nat.mul_comm]
  have recorded := «D».heldCount
  omega

/-- Consecutive row names first enumerate the ordinary register, then the
single pulse row, then the remaining reference-normal coordinates. -/
def inventoryMeasuredRowNames («D» : NativeInventory IM M n pos) :
    Fin (criticalDim n-n) ≃ Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)) :=
  let pulse : Fin 1 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  (finCongr (inventory_measured_output_count «D»)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin «D».beforePulse))
      (finSumFinEquiv.symm.trans (Equiv.sumCongr pulse (Equiv.refl (Fin ((2*n-1)-n)))))))

/-- Use the registered unordered stress entries in the model's standard
orthonormal basis. The preliminary dimension identification cancels in
the registered tensor evaluation. -/
def registeredMaterialTensor (n : ℕ) :
    StressCoordinateModel n≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n) :=
  let primal := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let j := (NativeStress.coordinateEquiv primal).symm.toLinearEquiv
  let entries := (EuclideanSpace.basisFun (Fin ((n+1).choose 2)) ℝ).toBasis.equivFun
  entries.trans ((registeredStressCoordinates primal j).symm.trans j)

theorem registeredMaterialTensor_mixed (n : ℕ) (v : StressCoordinateModel n)
    (ξ η : StrongDual ℝ (CriticalEmbedding.E n)) :
    ξ (contractionKernelCovectorEval (registeredMaterialTensor n v) η)=
      pencilStressReading (terminalCovectorBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
        ((EuclideanSpace.basisFun (Fin ((n+1).choose 2)) ℝ).toBasis.equivFun v) ξ η := by
  let primal := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let j := (NativeStress.coordinateEquiv primal).symm.toLinearEquiv
  exact registeredStressCoordinates_mixed primal j
    ((EuclideanSpace.basisFun (Fin ((n+1).choose 2)) ℝ).toBasis.equivFun v) ξ η

/-- All three dimension bounds precede the material manifold, its metric
and the chosen reference. -/
def originalMeasuredThreshold : ℕ :=
  max (max originalFourThreshold physicalSchurThreshold) exactNativeGroupThreshold

theorem originalMeasuredThreshold_spec (large : originalMeasuredThreshold≤n) :
    max originalFourThreshold physicalSchurThreshold≤n ∧
      max physicalSchurThreshold exactNativeGroupThreshold≤n := by
  have reference : max originalFourThreshold physicalSchurThreshold≤n :=
    (le_max_left (max originalFourThreshold physicalSchurThreshold) exactNativeGroupThreshold).trans large
  exact ⟨reference,max_le ((le_max_right _ _).trans reference)
    ((le_max_right (max originalFourThreshold physicalSchurThreshold) exactNativeGroupThreshold).trans large)⟩

/-- The complete measured material on the chosen atlas, with every output
label and every source tensor specified directly by the inventory. -/
def CanonicalGroupedMeasuredMaterial
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E Q)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
            (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
            (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
            (names:=inventoryMeasuredRowNames «D») (material:=registeredMaterialTensor n) imm r Nmin f₀ (fun _ => contMDiff_const) t old bank w region

theorem BufferedGaussianMaterialData.canonical_grouped_material
    (large : originalMeasuredThreshold≤n) (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (source : BufferedGaussianMaterialData f imm g neighborhoods Nmin g₀ h₇ height s dist cb db lim) :
    CanonicalGroupedMeasuredMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas := by

  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,menu⟩ :=
    BufferedGaussianMaterialData.elect_grouped_measured_material
      (hh:=hh) (atlas:=atlas) (material:=registeredMaterialTensor n)
      (originalMeasuredThreshold_spec large).2 unitCutoff href imm neighborhoods Nmin source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  exact fun region positive => menu region positive (inventoryMeasuredRowNames «D»)

/-- A horizontal start for the reserved metric supplies the reference used
in the complete measured material. The preferred atlas and the corrected
graph both retain the original height and its readout. -/
theorem original_metric_canonical_measured_starts
    (large : originalMeasuredThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec large).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              CanonicalGroupedMeasuredMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charted,responding,buffered⟩ :=
    original_metric_preferred_buffered_starts_of_horizontalStart
      (originalMeasuredThreshold_spec large).1 g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charted,responding,?_⟩
  exact BufferedGaussianMaterialData.canonical_grouped_material
    (hh:=hh) (atlas:=atlas) large unit smoothRef immRef U Nmin buffered

end CanonicalMeasuredMaterial


section PreferredMeasuredGaussian

open Module GlobalEmbedding.Upgrade SignedPencils SignedPencils.P03 SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- The finite signed Gaussian charts and the full terminal histories use
one fixed winning rotation. Their core sets are the actual cutoff bodies
in the preferred material atlas. -/
def PreferredMeasuredGaussianProgram
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∃ q∈Metric.ball (0:Parameter) 1,∃ p∈Metric.ball (0:Parameter) 1,OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            ∀ order : ℕ,∃ r κ cap total geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<total ∧ 0<geometry ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor chart
                  (originalCutoffBody atlas chart) inChart orderₚ radius₁ B' imm q p sign order
                  r κ cap total geometry) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=names)
                  (material:=tensor) tolerance shapeOrder

/-- Price the chart readers on both signs after choosing the winning
rotation only once. The price menu and the shape purchase are obtained
from the same order of the original program. -/
theorem BufferedMeasuredPencilProgram.preferred_gaussian_program
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (program : BufferedMeasuredPencilProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=names) (rawSmooth:=rawSmooth) (material:=tensor) imm) :
    PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=names) (rawSmooth:=rawSmooth) tensor chart charts imm := by
  let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,pick⟩ := program
  obtain ⟨q,hq,p,hp,_,regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ :=
    pick (fun _ => True) (Filter.Eventually.of_forall (fun _ => trivial))
      (Metric.ball 0 1) Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  refine ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rotation,
    unit,reads,pair,stable,signs,complex,?_⟩
  intro order
  obtain ⟨r,κ,cap,hr,hκ,hcap,rawRooms,history⟩ := menus order
  have onto (k : PaidMark n M lowerₚ upperₚ) :
      Surjective (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε k) :=
    ((geom.choose_spec.2.2.1 k).1).1.1
  have priced (sg : ℝ) (hs : sg=1 ∨ sg= -1) :=
    (rawRooms sg hs).with_original_reader_bound href (materialPulseInterval 4).2.1
      spray rawSmooth hsf hds hd solve.2.1 onto
  obtain ⟨plus,hplus,payPlus⟩ := priced 1 (Or.inl rfl)
  obtain ⟨minus,hminus,payMinus⟩ := priced (-1) (Or.inr rfl)
  let total := max plus minus
  have readers (sg : ℝ) (hs : sg=1 ∨ sg= -1) : FiniteGaussianReaderRooms b «D» raw z m
      ρ sf θ d ds ε δ C code g orderₚ radius₁ B imm q p sg order r κ cap total := by
    rcases hs with rfl | rfl
    · exact payPlus _ (le_max_left _ _)
    · exact payMinus _ (le_max_right _ _)
  have compact (i : «ι») := originalCutoffBody_compact atlas chart i (cut i)
  obtain ⟨geometry,positive,both⟩ :=
    finite_signed_chart_geometry tensor chart (originalCutoffBody atlas chart) inChart compact readers
  exact ⟨r,κ,cap,total,geometry,hr,hκ,hcap,hplus.trans_le (le_max_left _ _),positive,both,history⟩


/-- The named cutoffs, actual integer and grouped frames whose selected
Gaussian pulse buys both signed chart menus and every H7 tolerance. -/
def FundedPreferredGaussianFiber
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            PreferredMeasuredGaussianProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) tensor chart charts imm

/-- Keep the selected raw field and the integer table while passing the
same solved pulse, geometry, smooth flag switch and true scalar supports
to the preferred Gaussian program. -/
theorem FundedGroupedPencilFiber.preferred_gaussian_fiber
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (source : FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=tensor)
      imm r Nmin f₀ hf₀ t old bank w region) :
    FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names)
      tensor chart charts imm r Nmin f₀ hf₀ t old bank w region := by
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,pick⟩ := source
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,?_⟩
  intro δ δpos J opened baseIn
  obtain ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,next⟩ :=
    pick δ δpos J opened baseIn
  refine ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,?_⟩
  intro upper upperPos
  obtain ⟨ε,hε,groups,solve,geom,firsts,prices,program⟩ := next upper upperPos
  refine ⟨ε,hε,groups,solve,geom,firsts,prices,?_⟩
  exact BufferedMeasuredPencilProgram.preferred_gaussian_program
    (b:=b) («D»:=«D») (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies)
    (atlas:=atlas) (names:=names) tensor chart charts href imm sites.layout.donor_smooth
    prog.switch_smooth sites.layout.selector_smooth solve geom program

/-- The actual row inventory, registered material tensor and preferred charts
are fixed before asking for a terminal tolerance. -/
def OriginalPreferredGaussianMaterial
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E Q)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
          (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
          (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=inventoryMeasuredRowNames «D»)
          (registeredMaterialTensor n) chart charts imm r Nmin f₀ (fun _ => contMDiff_const)
          t old bank w (Metric.ball 0 1)

/-- Put the code in the open unit ball of its own register. For every
positive target error the original integer can still be elected in any
prescribed neighborhood of the original coordinates. -/
theorem CanonicalGroupedMeasuredMaterial.preferred_gaussian_histories
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (source : CanonicalGroupedMeasuredMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas) :
    OriginalPreferredGaussianMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim
      atlas chart charts := by

  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,pick⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  let region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ) := Metric.ball 0 1
  have positiveVolume : 0 < volume region :=
    measure_ball_pos volume (0 : Fin ((«D».beforePulse+1)*colors n) → ℝ) zero_lt_one
  exact FundedGroupedPencilFiber.preferred_gaussian_fiber (hh:=hh) (seed:=seed)
    (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n)
    chart charts href imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank w region (pick region positiveVolume)

/-- Apply the charted signed Gaussian menus and their terminal histories to
the original reserved metric on the preferred reference atlas. -/
theorem original_metric_preferred_gaussian_histories
    (large : originalMeasuredThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec large).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              ∃ charts : ∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M),
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              OriginalPreferredGaussianMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas
                (fun i : indices => (i:M)) charts := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,measured⟩ :=
    original_metric_canonical_measured_starts large g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,?_⟩
  exact CanonicalGroupedMeasuredMaterial.preferred_gaussian_histories (hh:=hh) (atlas:=atlas)
    smoothRef immRef U Nmin (fun i : indices => (i:M)) charts measured

end PreferredMeasuredGaussian

section CriticalReadingMatrices

open Module SignedPencils.P04

/-- One absolute threshold pays for the original four-frame and grouped
elections, the strictly subcritical complex radical fee, and the signed
Schur incidence inequalities. -/
def originalCriticalMeasurementThreshold : ℕ :=
  max originalMeasuredThreshold nativeComplexDirectionThreshold

theorem originalCriticalMeasurementThreshold_spec {n : ℕ}
    (large : originalCriticalMeasurementThreshold≤n) :
    originalMeasuredThreshold≤n ∧ nativeCoefficientThreshold 35≤n ∧
    FundedInertia.fundedInertiaThreshold 35≤n ∧ nativeBasicRankThreshold≤n ∧
    physicalSchurThreshold≤n ∧ exactNativeGroupThreshold≤n ∧ 17*96≤n ∧
    100*(13603*(Nat.sqrt n+1))<n := by
  have measured : originalMeasuredThreshold≤n := (le_max_left _ _).trans large
  have direction : nativeComplexDirectionThreshold≤n := (le_max_right _ _).trans large
  obtain ⟨first,second⟩ := originalMeasuredThreshold_spec measured
  have four : originalFourThreshold≤n := (le_max_left _ _).trans first
  have basic : nativeBasicRankThreshold≤n := (le_max_left _ _).trans four
  have hier : max (nativeCoefficientThreshold 35) (FundedInertia.fundedInertiaThreshold 35)≤n :=
    (le_max_right _ _).trans basic
  have schur : physicalSchurThreshold≤n := (le_max_left _ _).trans second
  have groupCount : 17*96≤n :=
    (show 17*96≤1000000000000 by decide).trans (physicalSchurThreshold_spec schur).1
  exact ⟨measured,(le_max_left _ _).trans hier,(le_max_right _ _).trans hier,basic,schur,
    (le_max_right _ _).trans second,groupCount,nativeComplexDirectionThreshold_fee direction⟩

/-- The registered real stress has the critical number of columns. The
paid register has the inventory's held cardinality, whereas the complete
register also includes all of the reference-normal components. -/
theorem inventory_registered_matrix_counts («D» : NativeInventory IM M n pos) :
    Fintype.card (Fin ((n+1).choose 2))=criticalDim n ∧
      Fintype.card (Fin («D».beforePulse+1))=(n-1).choose 2 ∧
      Fintype.card (Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))=criticalDim n-n ∧
      criticalDim n=n+(criticalDim n-n) := by
  have critical : criticalDim n=(n+1).choose 2 := by
    simp [criticalDim,Nat.choose_two_right,Nat.mul_comm]
  have step : (n+1).choose 2=n.choose 2+n := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  have lower : n≤criticalDim n := by omega
  refine ⟨(Fintype.card_fin _).trans critical.symm,(Fintype.card_fin _).trans «D».heldCount,?_,by omega⟩
  exact (Fintype.card_congr (inventoryMeasuredRowNames «D»).symm).trans (Fintype.card_fin _)

section MatrixCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {columns rows : ℕ}

/-- Column `k` is the original register on the stress corresponding to the
`k`-th coordinate vector. This uses the prescribed fiber coordinates at
the observation point. -/
def originalReadingMatrix (co : V ≃ₗ[ℝ] (Fin columns → ℝ)) (read : V →ₗ[ℝ] (Fin rows → ℝ)) :
    Matrix (Fin rows) (Fin columns) ℝ :=
  LinearMap.toMatrix' (read.comp co.symm.toLinearMap)

theorem originalReadingMatrix_entry (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) (i : Fin rows) (k : Fin columns) :
    originalReadingMatrix co read i k=read (co.symm (Pi.single k 1)) i :=
  LinearMap.toMatrix'_apply _ i k

theorem originalReadingMatrix_apply (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) (v : V) :
    (originalReadingMatrix co read).mulVec (co v)=read v :=
  (LinearMap.toMatrix'_mulVec (read.comp co.symm.toLinearMap) (co v)).trans
    (congrArg read (co.symm_apply_apply v))

private theorem originalReadingMatrix_linear (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) :
    (originalReadingMatrix co read).mulVecLin=read.comp co.symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  exact LinearMap.toMatrix'_mulVec _ v

/-- Transport elements of the actual null space through the same coordinate
map that evaluates all of its rows. -/
def originalReadingMatrix_kernelEquiv (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) :
    (originalReadingMatrix co read).mulVecLin.ker ≃ₗ[ℝ] read.ker := by
  rw [originalReadingMatrix_linear]
  exact NativeStress.kernelEquiv co.symm read

theorem originalReadingMatrix_rank (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) (onto : Surjective read) :
    (originalReadingMatrix co read).rank=rows := by
  have sur : Surjective (originalReadingMatrix co read).mulVecLin := by
    intro y
    obtain ⟨v,hv⟩ := onto y
    exact ⟨co v,(originalReadingMatrix_apply co read v).trans hv⟩
  rw [Matrix.rank,LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_fin_fun]

end MatrixCoordinates

/-- The held register on this material chart, before adding the remaining
reference-normal readings. -/
def OriginalRegisteredGammaAt
    (k : PaidMark n M lowerₚ upperₚ) {c : M} (chart : k.1∈(extChartAt IM c).source) : Prop :=
    let co := originalStressCoordinates b chart
    let read := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
    let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε k
    let H := originalReadingMatrix co read
    (∀ Q : Old k.1,H.mulVec (co Q)=read Q) ∧
      (∀ u v j,H.mulVec (co (stressProductProbe k.1 u v)) j=Γ j u v) ∧
      H.rank=(n-1).choose 2 ∧ finrank ℝ H.mulVecLin.ker=2*n-1 ∧
      ∃ lift : (Fin («D».beforePulse+1) → ℝ) →ₗ[ℝ] (Fin ((n+1).choose 2) → ℝ),
        H.mulVecLin.comp lift=LinearMap.id

include rawSmooth in
/-- Every ordinary and pulse row of the canonical matrix is the original
positive-coupling tensor evaluated on the same ordered pair of tangent
vectors. The kernel dimension counts only those held rows. -/
theorem ElectedPulseGeometry.registered_gamma_rows
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (k : PaidMark n M lowerₚ upperₚ) {c : M} (chart : k.1∈(extChartAt IM c).source) :
    OriginalRegisteredGammaAt (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
      (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) k chart := by
  let co := originalStressCoordinates b chart
  let read := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
  let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε k
  let H := originalReadingMatrix co read
  have held : ExactHeldMap n read := ((geom.choose_spec.2.2.1 k).1).1
  have values := native_original_products «D» raw rawSmooth z m ρ θ d ds δ C code ε k
  have onto : Surjective H.mulVecLin := by
    intro v
    obtain ⟨Q,eq⟩ := held.1 v
    exact ⟨co Q,(originalReadingMatrix_apply co read Q).trans eq⟩
  refine ⟨originalReadingMatrix_apply co read,?_,(originalReadingMatrix_rank co read held.1).trans «D».heldCount,
    (originalReadingMatrix_kernelEquiv co read).finrank_eq.trans held.2.1,
    H.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)⟩
  intro u v j
  exact (congrFun (originalReadingMatrix_apply co read (stressProductProbe k.1 u v)) j).trans
    (values u v j)


section FullMatrixRows

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {columns h m₀ r : ℕ}

/-- The three families of rows and the common null space of the two
operators from which they were formed. The last columns of the stress
coordinate system participate in the same matrix multiplication. -/
structure OriginalCompleteMatrixRows (co : V≃ₗ[ℝ](Fin columns→ℝ))
    (names : Fin h≃Fin m₀⊕(Unit⊕Fin r)) (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W)
    (G : V→ₗ[ℝ](Fin (m₀+1)→ℝ)) (R : V→ₗ[ℝ]W) : Prop where
  ordinary : ∀ i j, originalReadingMatrix co (completePacketOperator names frame G R)
    (names.symm (.inl i)) j=originalReadingMatrix co G i.castSucc j
  pulse : ∀ j, originalReadingMatrix co (completePacketOperator names frame G R)
    (names.symm (.inr (.inl ()))) j=originalReadingMatrix co G (Fin.last m₀) j
  referenceNormal : ∀ i j, originalReadingMatrix co (completePacketOperator names frame G R)
    (names.symm (.inr (.inr i))) j=
      inner ℝ (frame ((EuclideanSpace.basisFun (Fin r) ℝ) i)) (R (co.symm (Pi.single j 1)))
  nullSpace : ∀ v, v∈(originalReadingMatrix co (completePacketOperator names frame G R)).mulVecLin.ker ↔
    co.symm v∈G.ker ∧ co.symm v∈R.ker
  rowRank : (originalReadingMatrix co (completePacketOperator names frame G R)).rank=h
  complexRowRank : ((originalReadingMatrix co (completePacketOperator names frame G R)).map Complex.ofReal).rank=h
  nullity : finrank ℝ (originalReadingMatrix co (completePacketOperator names frame G R)).mulVecLin.ker+r=
    finrank ℝ G.ker

theorem originalCompleteMatrixRows (co : V≃ₗ[ℝ](Fin columns→ℝ)) (names : Fin h≃Fin m₀⊕(Unit⊕Fin r))
    (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W) (G : V→ₗ[ℝ](Fin (m₀+1)→ℝ)) (R : V→ₗ[ℝ]W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    OriginalCompleteMatrixRows co names frame G R := by
  let full := completePacketOperator names frame G R
  have rank := originalReadingMatrix_rank co full (completePacketOperator_onto names frame G R hG hR)
  refine ⟨?_,?_,?_,?_,rank,(real_matrix_complexification_rank _).trans rank,?_⟩
  · intro i j
    rw [originalReadingMatrix_entry,originalReadingMatrix_entry]
    simp [completePacketOperator]
  · intro j
    rw [originalReadingMatrix_entry,originalReadingMatrix_entry]
    simp [completePacketOperator]
  · intro i j
    rw [originalReadingMatrix_entry]
    simp [completePacketOperator]
  · intro v
    rw [originalReadingMatrix_linear]
    change co.symm v∈(completePacketOperator names frame G R).ker ↔ co.symm v∈G.ker⊓R.ker
    rw [completePacketOperator_ker]
  · rw [(originalReadingMatrix_kernelEquiv co full).finrank_eq]
    exact (completePacketOperator_rank names frame G R hG hR).2

/-- Changing the orthonormal output coordinates leaves the numerical
null space unchanged in the given material coordinates. -/
theorem originalCompleteMatrixRows_kernel_frame
    (co : V≃ₗ[ℝ](Fin columns→ℝ)) (names : Fin h≃Fin m₀⊕(Unit⊕Fin r))
    (first second : CriticalEmbedding.E r≃ₗᵢ[ℝ] W) (G : V→ₗ[ℝ](Fin (m₀+1)→ℝ)) (R : V→ₗ[ℝ]W) :
    (originalReadingMatrix co (completePacketOperator names first G R)).mulVecLin.ker =
    (originalReadingMatrix co (completePacketOperator names second G R)).mulVecLin.ker := by
  ext v
  simp only [originalReadingMatrix_linear,LinearMap.mem_ker,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change co.symm v∈(completePacketOperator names first G R).ker ↔
    co.symm v∈(completePacketOperator names second G R).ker
  rw [completePacketOperator_ker,completePacketOperator_ker]

end FullMatrixRows

local notation "matrixNames" => inventoryMeasuredRowNames «D»
local notation "criticalMark" x angle pulse => ((x,angle,pulse x) : PaidMark n M lowerₚ upperₚ)
local notation "criticalColumns" pulse:arg => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ
  radius₁ B spray (materialRawDecode q) (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))

/-- The explicit matrix of the full original held and Fourier packet in the
registered coordinates of this observation. -/
def OriginalCriticalPacketRows
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source) : Prop :=
    let mark := criticalMark x angle pulse
    let co := originalStressCoordinates b chart
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let R := originalFourierResidual «D» raw z sf ds x (fun i => (criticalColumns pulse i x).toLinearMap) angle
    let full := completePacketOperator matrixNames frame G R
    let F := originalReadingMatrix co full
    let physical := groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark matrixNames
      frame (registeredMaterialTensor n) chart
    OriginalCompleteMatrixRows co matrixNames frame G R ∧
    F.rank=criticalDim n-n ∧ finrank ℝ F.mulVecLin.ker=n ∧
      (∀ Q : Old x,∀ i,F.mulVec (co Q) i=
        physical (originalChartTensorEquiv (registeredMaterialTensor n) chart Q) i) ∧
      ∃ lift : (Fin (criticalDim n-n)→ℝ) →L[ℝ] Old x,∃ price>0,
        (∀ v,F.mulVec (co (lift v))=v) ∧ ∀ v,‖lift v‖≤price*‖v‖

/-- At any pulse field evaluate the chosen complete nominal row in the
registered coordinates of the original stress. Its matrix has the
critical codimension, an n-dimensional kernel, and the same action as
the purchased chart on every original stress. -/
theorem ElectedPulseGeometry.complete_registered_rows
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source) :
    OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle frame chart := by
  let mark := criticalMark x angle pulse
  let co := originalStressCoordinates b chart
  let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
  let R := originalFourierResidual «D» raw z sf ds x (fun i => (criticalColumns pulse i x).toLinearMap) angle
  let full := completePacketOperator matrixNames frame G R
  let F := originalReadingMatrix co full
  let physical := groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark matrixNames
    frame (registeredMaterialTensor n) chart

  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 mark).1).1
  have same : R.domRestrict G.ker=
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q) mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      radius₁ B spray (materialRawDecode q) pulse x angle
  have hR : Surjective (R.domRestrict G.ker) := by
    rw [same]
    exact (rot.2.1 mark).2
  have rows := originalCompleteMatrixRows co matrixNames frame G R held.1 hR
  have total := rows.nullity
  change finrank ℝ F.mulVecLin.ker+((2*n-1)-n)=finrank ℝ G.ker at total
  rw [held.2.1] at total
  have chartRead : physical=chartNamedShape (registeredMaterialTensor n) chart full :=
    groupedNominalRow_at_pulse («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle matrixNames frame (registeredMaterialTensor n) chart
  refine ⟨rows,rows.rowRank,by omega,?_,?_⟩
  · intro Q i
    rw [chartRead]
    exact (congrFun (originalReadingMatrix_apply co full Q) i).trans
      (chartNamedShape_apply (registeredMaterialTensor n) chart full Q i).symm
  · obtain ⟨lift,price,positive,sectionEq,bound⟩ :=
      completePacketOperator_rightInverse matrixNames frame G R held.1 hR
    exact ⟨lift,price,positive,fun v => (originalReadingMatrix_apply co full (lift v)).trans (sectionEq v),bound⟩


/-- The actual Gaussian selection and finite signed rooms on the fixed
critical register. Matrix statements and all tolerances are properties
of this single selected rotation and spray. -/
def RegisteredPreferredGaussianProgram
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∃ q∈Metric.ball (0:Parameter) 1,∃ p∈Metric.ball (0:Parameter) 1,OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
              (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) (c : M)
              (src : x∈(extChartAt IM c).source),
              OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
                (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B') (q:=p) (spray:=live)
                pulse x angle frame src) ∧
            ∀ order : ℕ,∃ r κ cap total geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<total ∧ 0<geometry ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g (registeredMaterialTensor n) chart
                  (originalCutoffBody atlas chart) inChart orderₚ radius₁ B' imm q p sign order
                  r κ cap total geometry) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=inventoryMeasuredRowNames «D»)
                  (material:=registeredMaterialTensor n) tolerance shapeOrder

theorem PreferredMeasuredGaussianProgram.registered_menus
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (source : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) chart charts imm) :
    RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      chart charts imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,menus⟩ := source
  refine ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,?_,menus⟩
  intro pulse x angle frame center hc
  exact ElectedPulseGeometry.complete_registered_rows (spray:=spray) imm rad geom rot
    pulse x angle frame hc



/-- The raw affine material, original integer and coupling carry both
registered matrices together with every price of their selected pulse. -/
def FundedRegisteredCriticalFiber
    (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            (∀ (mark : PaidMark n M lowerₚ upperₚ) (c : M) (src : mark.1∈(extChartAt IM c).source),
              OriginalRegisteredGammaAt (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
                (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) mark src) ∧
            RegisteredPreferredGaussianProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) chart charts imm

theorem FundedPreferredGaussianFiber.registered_candidate
    (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (source : FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=inventoryMeasuredRowNames «D»)
      (registeredMaterialTensor n) chart charts imm r Nmin f₀ hf₀ t old bank w region) :
    FundedRegisteredCriticalFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
      chart charts imm r Nmin f₀ hf₀ t old bank w region := by
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,pick⟩ := source
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,?_⟩
  intro δ δpos J opened baseIn
  obtain ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,next⟩ :=
    pick δ δpos J opened baseIn
  refine ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,?_⟩
  intro upper upperPos
  obtain ⟨ε,hε,groups,solve,geom,firsts,prices,program⟩ := next upper upperPos
  refine ⟨ε,hε,groups,solve,geom,firsts,prices,?_,?_⟩
  · intro mark c src
    exact ElectedPulseGeometry.registered_gamma_rows (rawSmooth:=smoothRaw) r geom mark src
  · exact PreferredMeasuredGaussianProgram.registered_menus
      (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (atlas:=atlas)
      chart charts imm r geom program

/-- The original preferred atlas with its canonical material coordinates,
held matrix and full critical matrix at the winning Gaussian rotation. -/
def OriginalRegisteredCriticalMaterial
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E Q)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        FundedRegisteredCriticalFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
          (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
          (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
          chart charts imm r Nmin f₀ (fun _ => contMDiff_const)
          t old bank w (Metric.ball 0 1)

theorem OriginalPreferredGaussianMaterial.registered_critical_material
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (source : OriginalPreferredGaussianMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas chart charts) :
    OriginalRegisteredCriticalMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim
      atlas chart charts := by
  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,chosen⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  exact FundedPreferredGaussianFiber.registered_candidate (hh:=hh) (seed:=seed)
    (atlas:=atlas) chart charts imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank w (Metric.ball 0 1) chosen

/-- Choose the absolute dimension first, the prescribed metric and original
horizontal start next, and the raw material, coupling and rotation once. -/
theorem original_metric_registered_critical_starts
    (large : originalCriticalMeasurementThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec (originalCriticalMeasurementThreshold_spec large).1).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              ∃ charts : ∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M),
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              OriginalRegisteredCriticalMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas
                (fun i : indices => (i:M)) charts := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,measured⟩ :=
    original_metric_preferred_gaussian_histories (originalCriticalMeasurementThreshold_spec large).1 g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,?_⟩
  exact OriginalPreferredGaussianMaterial.registered_critical_material (hh:=hh) (atlas:=atlas)
    immRef U Nmin (fun i : indices => (i:M)) charts measured

end CriticalReadingMatrices


section RegisteredMetricUnits

open Module SignedPencils.P04

section MetricCoordinates

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {N h : ℕ}

private theorem registered_stress_sum (co : U≃ₗ[ℝ](Fin N→ℝ)) (v : Fin N→ℝ) :
    ∑ j, v j • co.symm (Pi.single j 1)=co.symm v := by
  apply co.injective
  simp only [map_sum,map_smul,co.apply_symm_apply]
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]

/-- The Gram matrix is evaluated in the very same registered unit
columns that supply the rows of the contraction. -/
def registeredFormMatrix (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => F (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))

theorem registeredFormMatrix_pair (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ)
    (v w : Fin N→ℝ) :
    dotProduct v ((registeredFormMatrix co F).mulVec w)=F (co.symm v) (co.symm w) := by
  have row (i : Fin N) :
      (registeredFormMatrix co F).mulVec w i=F (co.symm (Pi.single i 1)) (co.symm w) := by
    have sum := congrArg (F (co.symm (Pi.single i 1))) (registered_stress_sum co w)
    simp only [map_sum,map_smul,smul_eq_mul] at sum
    change (∑ j,F (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))*w j)=_
    rw [←sum]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have sum := congrArg (fun u : U => F u (co.symm w)) (registered_stress_sum co v)
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at sum
  change (∑ i,v i*(registeredFormMatrix co F).mulVec w i)=_
  simpa only [row] using sum

theorem registeredFormMatrix_original (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) (u v : U) :
    dotProduct (co u) ((registeredFormMatrix co F).mulVec (co v))=F u v := by
  simpa only [co.symm_apply_apply] using registeredFormMatrix_pair co F (co u) (co v)

def registeredCoordinateChange (first second : U≃ₗ[ℝ](Fin N→ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toMatrix' (first.symm.trans second).toLinearMap

theorem registeredCoordinateChange_apply (first second : U≃ₗ[ℝ](Fin N→ℝ)) (v : Fin N→ℝ) :
    (registeredCoordinateChange first second).mulVec v=second (first.symm v) :=
  LinearMap.toMatrix'_mulVec _ v

/-- Row values commute with the material coordinate change, column by
column. No change of output labels is made. -/
theorem originalReadingMatrix_change (first second : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) :
    originalReadingMatrix second read*registeredCoordinateChange first second=originalReadingMatrix first read := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←Matrix.mulVec_mulVec,registeredCoordinateChange_apply,originalReadingMatrix_apply]
  exact (LinearMap.toMatrix'_mulVec (read.comp first.symm.toLinearMap) (Pi.single j 1)).symm

/-- The two matrix presentations of the metric are congruent, with
the same change matrix that preserves all contraction rows. -/
theorem registeredFormMatrix_change (first second : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) :
    let T := registeredCoordinateChange first second
    T.transpose*(registeredFormMatrix second F)*T=registeredFormMatrix first F := by
  intro T
  have pair (v w : Fin N→ℝ) :
      dotProduct v ((T.transpose*(registeredFormMatrix second F)*T).mulVec w)=
        dotProduct v ((registeredFormMatrix first F).mulVec w) := by
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    rw [registeredCoordinateChange_apply,registeredCoordinateChange_apply,registeredFormMatrix_original,
      registeredFormMatrix_pair]
  apply Matrix.ext
  intro i j
  simpa only [single_one_dotProduct,Matrix.mulVec_single_one,Matrix.col_apply] using
    pair (Pi.single i 1) (Pi.single j 1)

def registeredUnitKernel (A : Matrix (Fin h) (Fin N) ℝ) (Gram : Matrix (Fin N) (Fin N) ℝ) :
    Set (Fin N→ℝ) := {v | A.mulVec v=0 ∧ dotProduct v (Gram.mulVec v)=1}

theorem registeredUnitKernel_mem (co : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) (v : Fin N→ℝ) :
    v∈registeredUnitKernel (originalReadingMatrix co read) (registeredFormMatrix co F) ↔
      co.symm v∈read.ker ∧ F (co.symm v) (co.symm v)=1 := by
  change (originalReadingMatrix co read).mulVec v=0 ∧ dotProduct v ((registeredFormMatrix co F).mulVec v)=1 ↔
    read (co.symm v)=0 ∧ F (co.symm v) (co.symm v)=1
  rw [registeredFormMatrix_pair,show (originalReadingMatrix co read).mulVec v=read (co.symm v) from
    LinearMap.toMatrix'_mulVec (read.comp co.symm.toLinearMap) v]

/-- The numerical unit kernel has its actual subspace topology.
Both directions of the identification are the original linear chart maps. -/
def registeredUnitKernelHomeomorph (co : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) :
    {u : U // u∈read.ker ∧ F u u=1} ≃ₜ
      registeredUnitKernel (originalReadingMatrix co read) (registeredFormMatrix co F) where
  toFun u := ⟨co u.val,(registeredUnitKernel_mem co read F _).2 (by
    simpa only [co.symm_apply_apply] using u.property)⟩
  invFun v := ⟨co.symm v.val,(registeredUnitKernel_mem co read F _).1 v.property⟩
  left_inv u := Subtype.ext (co.symm_apply_apply u.val)
  right_inv v := Subtype.ext (co.apply_symm_apply v.val)
  continuous_toFun := (co.toContinuousLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (co.symm.toContinuousLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _

end MetricCoordinates

/-- The coefficient of the prescribed tensor metric on registered stress
units. It is defined at the observed material point, in its actual chart. -/
def originalRegisteredMetricGram (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) : Matrix (Fin ((n+1).choose 2)) (Fin ((n+1).choose 2)) ℝ :=
  registeredFormMatrix (originalStressCoordinates b₀ chart) (stressMetricCLM g x)

theorem originalRegisteredMetricGram_pair (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) (Q T : Old x) :
    let co := originalStressCoordinates b₀ chart
    dotProduct (co Q) ((originalRegisteredMetricGram (g:=g) b₀ x chart).mulVec (co T))=
      stressMetricForm g x Q T :=
  registeredFormMatrix_original (originalStressCoordinates b₀ chart) (stressMetricCLM g x) Q T

theorem originalRegisteredMetricGram_positive (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) :
    (originalRegisteredMetricGram (g:=g) b₀ x chart).PosDef := by
  let co := originalStressCoordinates b₀ chart
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.ext
    intro i j
    change star (stressMetricForm g x (co.symm (Pi.single j 1)) (co.symm (Pi.single i 1)))=
      stressMetricForm g x (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))
    simpa only [star_trivial] using stressMetricForm_symm g x (co.symm (Pi.single j 1)) (co.symm (Pi.single i 1))
  · intro v hv
    have starv : star v=v := by funext j; rfl
    rw [starv]
    change 0<dotProduct v ((registeredFormMatrix co (stressMetricCLM g x)).mulVec v)
    rw [registeredFormMatrix_pair]
    apply stressMetricForm_pos
    exact fun zero => hv (co.symm.injective (zero.trans co.symm.map_zero.symm))

theorem originalRegisteredMetricGram_chart_change
    (first second : Basis (Fin n) ℝ Model) (x : M) {c d₀ : M}
    (hc : x∈(extChartAt IM c).source) (hd : x∈(extChartAt IM d₀).source) :
    let T := registeredCoordinateChange (originalStressCoordinates first hc) (originalStressCoordinates second hd)
    T.transpose*(originalRegisteredMetricGram (g:=g) second x hd)*T=originalRegisteredMetricGram (g:=g) first x hc :=
  registeredFormMatrix_change _ _ (stressMetricCLM g x)

private theorem registeredUnitKernel_exists (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) {h : ℕ} (read : Old x→ₗ[ℝ](Fin h→ℝ))
    (positive : 0<finrank ℝ read.ker) :
    (registeredUnitKernel (originalReadingMatrix (originalStressCoordinates b₀ chart) read)
      (originalRegisteredMetricGram (g:=g) b₀ x chart)).Nonempty := by
  let co := originalStressCoordinates b₀ chart
  letI : Nontrivial read.ker := Module.nontrivial_of_finrank_pos positive
  obtain ⟨v,nz⟩ := exists_ne (0 : read.ker)
  have nzv : v.val≠0 := fun hv => nz (Subtype.ext hv)
  let energy := stressMetricForm g x v.val v.val
  have good : 0<energy := stressMetricForm_pos g x v.val nzv
  let a := (Real.sqrt energy)⁻¹
  have normEq : a*a*energy=1 := by
    have hs := Real.sq_sqrt good.le
    dsimp only [a]
    field_simp [ne_of_gt (Real.sqrt_pos.2 good)] <;> nlinarith [hs]
  let T := a • v.val
  have ker : T∈read.ker := read.ker.smul_mem a v.property
  have unit : stressMetricForm g x T T=1 := by
    change stressMetricCLM g x (a • v.val) (a • v.val)=1
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a*(a*energy)=1
    rwa [←mul_assoc]
  exact ⟨co T,(registeredUnitKernel_mem co read (stressMetricCLM g x) _).2 (by
    simpa only [co.symm_apply_apply] using And.intro ker unit)⟩

/-- The entire unit common kernel at the selected pulse is exactly the
Gram ellipsoid in the null space of its measured matrix. This also
produces a unit stress at each given material point. -/
theorem OriginalCriticalPacketRows.unit_kernel
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source)
    (rows : OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle frame chart) :
    let k : PaidMark n M lowerₚ upperₚ := (x,angle,pulse x)
    let co := originalStressCoordinates b chart
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
    let cols := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
      (materialRawDecode q) (fun y => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse y))
    let R := originalFourierResidual «D» raw z sf ds x (fun l => (cols l x).toLinearMap) angle
    let full := completePacketOperator (inventoryMeasuredRowNames «D») frame G R
    let A := originalReadingMatrix co full
    let gram := originalRegisteredMetricGram (g:=g) b x chart
    gram.PosDef ∧ (registeredUnitKernel A gram).Nonempty ∧
      (∀ v,v∈registeredUnitKernel A gram ↔
        (co.symm v∈G.ker ∧ co.symm v∈R.ker) ∧ stressMetricForm g x (co.symm v) (co.symm v)=1) ∧
      ∃ e : {Q : Old x // Q∈full.ker ∧ stressMetricForm g x Q Q=1} ≃ₜ registeredUnitKernel A gram,
        (∀ Q,(e Q).val=co Q.val) ∧ ∀ v,(e.symm v).val=co.symm v.val := by
  intro k co G cols R full A gram
  have dim : finrank ℝ A.mulVecLin.ker=n := rows.2.2.1
  have oldDim := (originalReadingMatrix_kernelEquiv co full).finrank_eq.symm.trans dim
  refine ⟨originalRegisteredMetricGram_positive (g:=g) b x chart,
    registeredUnitKernel_exists (g:=g) b x chart full (by rw [oldDim]; exact pos),?_,?_⟩
  · intro v
    have eq := registeredUnitKernel_mem co full (stressMetricCLM g x) v
    rw [show full.ker=G.ker⊓R.ker from completePacketOperator_ker _ _ _ _] at eq
    exact eq
  · exact ⟨registeredUnitKernelHomeomorph co full (stressMetricCLM g x),fun _ => rfl,fun _ => rfl⟩

/-- Riesz identification on the fixed Euclidean space of registered
stress coordinates used by the finite-dimensional spectral reader. -/
def registeredStressCoordinateMetric (n : ℕ) :
    StressCoordinateModel n≃L[ℝ]StrongDual ℝ (StressCoordinateModel n) :=
  (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv

theorem registeredStressCoordinateMetric_positive (n : ℕ) (v : StressCoordinateModel n) (nz : v≠0) :
    0<registeredStressCoordinateMetric n v v :=
  real_inner_self_pos.mpr nz

/-- Forget the displayed matrices while retaining the finite signed rooms
and the entire terminal purchase of this same rotation. -/
theorem RegisteredPreferredGaussianProgram.to_preferred
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (source : RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      chart charts imm) :
    PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) chart charts imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,_,menus⟩ := source
  exact ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,menus⟩


section ReachedUnitStress

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {h : ℕ}

/-- At the specified material point the measured surjection has kernel dimension
`n`. A vector of that very kernel is unit after transport back to the prescribed
stress metric, in the given chart of the measured operator. -/
theorem actual_full_row_unit_stress (b₀ : Basis (Fin n) ℝ Model) (data : NativeInventory IM M n pos)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x∈(extChartAt IM c).source)
    (labels : Fin h ≃ Fin data.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (rowOp : Fibre→L[ℝ] CriticalEmbedding.E h) (onto : Surjective rowOp) :
    finrank ℝ rowOp.ker=n ∧ ∃ v∈rowOp.ker,
      stressMetricForm g x ((originalChartTensorEquiv tensor hx).symm v)
        ((originalChartTensorEquiv tensor hx).symm v)=1 := by
  have dimension := nominalNativeOutputDimension b₀ data tensor x labels
  have tangent : finrank ℝ Model=n := by simpa using b₀.equivFun.finrank_eq
  rw [tangent] at dimension
  have total := rowOp.toLinearMap.finrank_range_add_finrank_ker
  have full : LinearMap.range rowOp.toLinearMap=⊤ := LinearMap.range_eq_top.mpr onto
  rw [full,finrank_top,dimension] at total
  have nullity : finrank ℝ rowOp.ker=n := Nat.add_left_cancel total
  refine ⟨nullity,?_⟩
  letI : Nontrivial rowOp.ker := Module.nontrivial_of_finrank_pos (by rw [nullity]; exact pos)
  obtain ⟨v,ne⟩ := exists_ne (0 : rowOp.ker)
  have nz : v.val≠0 := fun zero => ne (Subtype.ext zero)
  obtain ⟨_,null,_,unit⟩ := actual_row_normalize_stress tensor g x hx rowOp v.val v.property nz
  exact ⟨_,null,unit⟩

end ReachedUnitStress


section MaterialStressBounds

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

theorem chart_stress_bounds (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (c : M) (K : Set M) (compact : IsCompact K)
    (inside : K⊆(extChartAt IM c).source) :
    ∃ lo>0,∃ hi>0,∀ x,∀ hx : x∈K,∀ v : Fibre,
      let Q := (originalChartTensorEquiv tensor (inside hx)).symm v
      lo*‖v‖^2 ≤ stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q ≤ hi*‖v‖^2 := by
  let chart := extChartAt IM c
  let ball := Metric.sphere (0:Fibre) 1
  let U : Set (Model×Fibre) := (chart '' K) ×ˢ ball
  let energy := nominalChartEnergy b₀ c tensor g
  have compactU : IsCompact U :=
    (compact.image_of_continuousOn ((continuousOn_extChartAt (I:=IM) c).mono inside)).prod (isCompact_sphere _ _)
  have cont : ContinuousOn energy U :=
    (nominalChartEnergy_continuousOn b₀ c tensor g).mono (by
      rintro ⟨y,v⟩ ⟨⟨x,hx,rfl⟩,_⟩
      exact ⟨chart.map_source (inside hx),mem_univ _⟩)
  have positive (w : Model×Fibre) (hw : w∈U) : 0<energy w := by
    rcases w with ⟨y,v⟩
    rcases hw with ⟨⟨x,hx,rfl⟩,hv⟩
    have nv : v≠0 := by
      intro zero
      have one := mem_sphere_zero_iff_norm.mp hv
      exact zero_ne_one (by simpa only [zero,norm_zero] using one)
    rw [show energy (chart x,v)=_ from nominalChartEnergy_original b₀ c tensor g x (inside hx) v]
    apply stressMetricForm_pos
    exact fun h => nv ((originalChartTensorEquiv tensor (inside hx)).symm.injective
      (h.trans (map_zero _).symm))
  have extrema : ∃ lo>0,∃ hi>0,∀ w∈U,lo≤energy w ∧ energy w≤hi := by
    by_cases ne : U.Nonempty
    · obtain ⟨p,hp,low⟩ := compactU.exists_isMinOn ne cont
      obtain ⟨q,hq,high⟩ := compactU.exists_isMaxOn ne cont
      exact ⟨_,positive p hp,_,positive q hq,fun _ h => ⟨low h,high h⟩⟩
    · exact ⟨1,zero_lt_one,1,zero_lt_one,fun w hw => False.elim (ne ⟨w,hw⟩)⟩
  obtain ⟨lo,hlo,hi,hhi,extreme⟩ := extrema
  refine ⟨lo,hlo,hi,hhi,?_⟩
  intro x hx v Q
  let co := originalChartTensorEquiv tensor (inside hx)
  let F (v : Fibre) := stressMetricForm g x (co.symm v) (co.symm v)
  change lo*‖v‖^2≤F v ∧ F v≤hi*‖v‖^2
  by_cases zero : v=0
  · subst v
    have F0 : F 0=0 := by
      change stressMetricCLM g x (co.symm 0) (co.symm 0)=0
      simp
    simp [F0]
  let u : Fibre := ‖v‖⁻¹ • v
  have normu : ‖u‖=1 := norm_smul_inv_norm zero
  have inU : (chart x,u)∈U := ⟨⟨x,hx,rfl⟩,mem_sphere_zero_iff_norm.mpr normu⟩
  have bounds := extreme _ inU
  have atx : energy (chart x,u)=F u := nominalChartEnergy_original b₀ c tensor g x (inside hx) u
  rw [atx] at bounds
  have back : ‖v‖ • u=v := by simp [u,smul_smul,norm_ne_zero_iff.mpr zero]
  have hom (a : ℝ) : F (a • u)=a^2*F u := by
    change stressMetricCLM g x (co.symm (a • u)) (co.symm (a • u))=a^2*F u
    rw [co.symm.map_smul]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a*(a*F u)=a^2*F u
    ring
  have mult : F v=F u*‖v‖^2 := by
    calc
      F v=F (‖v‖ • u) := congrArg F back.symm
      _=‖v‖^2*F u := hom _
      _=F u*‖v‖^2 := mul_comm _ _
  rw [mult]
  exact ⟨mul_le_mul_of_nonneg_right bounds.1 (sq_nonneg _),mul_le_mul_of_nonneg_right bounds.2 (sq_nonneg _)⟩

/-- One pair of constants compares the prescribed material stress metric with the
fixed fibre norm on every purchased chart core. The constants are independent of
the terminal widths, the reached operator and the choice of vector. -/
theorem original_cutoff_stress_metric_bounds (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ lo>0,∃ hi>0,∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,∀ v : Fibre,
      let Q := (originalChartTensorEquiv tensor (inChart i hx)).symm v
      lo*‖v‖^2 ≤ stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q ≤ hi*‖v‖^2 := by
  intro cut inChart
  have each (i : «ι») := chart_stress_bounds (g:=g) b₀ tensor (chart i)
    (originalCutoffBody atlas chart i) (originalCutoffBody_compact atlas chart i (cut i)) (inChart i)
  choose lower lowerPos upper upperPos holds using each
  obtain ⟨lo,hlo,pays⟩ := positive_floor_on_finset lower lowerPos Finset.univ
  let hi := 1+∑ i,upper i
  have sumNN : 0≤∑ i,upper i := Finset.sum_nonneg (fun i _ => (upperPos i).le)
  have hhi : 0<hi := add_pos_of_pos_of_nonneg zero_lt_one sumNN
  refine ⟨lo,hlo,hi,hhi,?_⟩
  intro i x hx v Q
  have db := holds i x hx v
  have hiBound : upper i≤hi := by
    have term := Finset.single_le_sum (f:=upper) (fun j (_ : j∈(Finset.univ : Finset «ι»)) => (upperPos j).le)
      (Finset.mem_univ i)
    exact term.trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨(mul_le_mul_of_nonneg_right (pays i (Finset.mem_univ i)) (sq_nonneg _)).trans db.1,
    db.2.trans (mul_le_mul_of_nonneg_right hiBound (sq_nonneg _))⟩


/-- All actual prescribed-unit vectors above the finite chart cores lie in one
compact subset of the fixed fibre separated from zero. In particular no choice
of a later kernel or a null-vector selector enters this subset. -/
theorem original_cutoff_unit_stress_compact (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ K : Set Fibre,IsCompact K ∧ ∃ gap>0,(∀ v∈K,gap≤‖v‖) ∧
      ∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,∀ v : Fibre,
        let Q := (originalChartTensorEquiv tensor (inChart i hx)).symm v
        stressMetricForm g x Q Q=1 → v∈K := by
  intro cut inChart
  obtain ⟨lo,loPos,hi,hiPos,bounds⟩ := original_cutoff_stress_metric_bounds
    (atlas:=atlas) (g:=g) b₀ tensor chart charts
  let lower : ℝ := 1/max 1 hi
  let upper : ℝ := max 1 (1/lo)
  let K : Set Fibre := Metric.closedBall 0 upper ∩ {v | lower≤‖v‖}
  have capPos : (0:ℝ)<max 1 hi := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm),
    lower,div_pos zero_lt_one capPos,fun _ h => h.2,?_⟩
  intro i x hx v Q unit
  have db := bounds i x hx v
  change lo*‖v‖^2≤stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q≤hi*‖v‖^2 at db
  rw [unit] at db
  have vn := norm_nonneg v
  have up : ‖v‖≤upper := by
    by_cases h : ‖v‖≤1
    · exact h.trans (le_max_left _ _)
    · have square : ‖v‖≤‖v‖^2 := by
        rw [sq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge h) vn
      have scaled : ‖v‖*lo≤1 := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left square loPos.le).trans db.1
      exact ((le_div_iff₀ loPos).2 scaled).trans (le_max_right _ _)
  have down : lower≤‖v‖ := by
    apply (div_le_iff₀ capPos).2
    by_cases h : 1≤‖v‖
    · calc
        (1:ℝ)≤‖v‖*1 := by simpa only [mul_one] using h
        _≤‖v‖*max 1 hi := mul_le_mul_of_nonneg_left (le_max_left _ _) vn
    · have square : ‖v‖^2≤‖v‖ := by
        rw [sq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge h) vn
      calc
        (1:ℝ)≤hi*‖v‖^2 := db.2
        _≤hi*‖v‖ := mul_le_mul_of_nonneg_left square hiPos.le
        _=‖v‖*hi := mul_comm _ _
        _≤‖v‖*max 1 hi := mul_le_mul_of_nonneg_left (le_max_right _ _) vn
  exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using up,down⟩

end MaterialStressBounds


section LocalActualKernel

variable {Fibre W X : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "MaterialTotal" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)
local notation "MaterialTotalModel" => IM.prod 𝓘(ℝ,SymmetricSquare Model)

/-- The total-space lift of material chart coordinates, using the original
bundle trivialization and the chosen material tensor coordinates. -/
def localMaterialStress (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (p : Model×Fibre) : MaterialTotal :=
  (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).toOpenPartialHomeomorph.symm
    ((extChartAt IM c).symm p.1,
      (NativeStress.coordinateEquiv b₀).symm ((chartMaterialStressFrame tensor b₀ c).symm p.2))

theorem localMaterialStress_at (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (x : M) (hx : x∈(extChartAt IM c).source) (v : Fibre) :
    localMaterialStress b₀ c tensor (extChartAt IM c x,v)=
      TotalSpace.mk' (SymmetricSquare Model) x ((originalChartTensorEquiv tensor hx).symm v) := by
  let tr := trivializationAt (SymmetricSquare Model) (fun y : M => Old y) c
  let A := NativeStress.coordinateEquiv b₀
  let B₀ := chartMaterialStressFrame tensor b₀ c
  let Q := (originalChartTensorEquiv tensor hx).symm v
  let q₀ : MaterialTotal := TotalSpace.mk' (SymmetricSquare Model) x Q
  have source : q₀∈tr.source := tr.mem_source.mpr (by
    change x∈(chartAt Model c).source
    simpa only [extChartAt_source] using hx)
  have second : (tr q₀).2=A.symm (B₀.symm v) := by
    apply A.injective
    apply B₀.injective
    change nominalStressCoordinate b₀ c tensor q₀=B₀ (A (A.symm (B₀.symm v)))
    rw [A.apply_symm_apply,B₀.apply_symm_apply]
    exact (nominalStressCoordinate_at b₀ c tensor hx Q).trans ((originalChartTensorEquiv tensor hx).apply_symm_apply v)
  have inTr : (x,A.symm (B₀.symm v))=tr q₀ := Prod.ext (tr.coe_fst source).symm second.symm
  change tr.toOpenPartialHomeomorph.symm ((extChartAt IM c).symm ((extChartAt IM c) x),A.symm (B₀.symm v))=q₀
  rw [(extChartAt IM c).left_inv hx,inTr]
  exact tr.left_inv source

theorem localMaterialStress_smooth (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) :
    ContMDiffOn 𝓘(ℝ,Model×Fibre) MaterialTotalModel ∞ (localMaterialStress b₀ c tensor)
      ((extChartAt IM c).target ×ˢ (univ:Set Fibre)) := by
  let tr := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  let L := (NativeStress.coordinateEquiv b₀).symm.toContinuousLinearMap.comp
    (chartMaterialStressFrame tensor b₀ c).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Ω := (extChartAt IM c).target ×ˢ (univ:Set Fibre)
  have snd : ContDiff ℝ ∞ (fun p : Model×Fibre => L p.2) := L.contDiff.comp contDiff_snd
  have fst : ContMDiffOn 𝓘(ℝ,Model×Fibre) IM ∞ (fun p => (extChartAt IM c).symm p.1) Ω :=
    (contMDiffOn_extChartAt_symm c).comp contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1)
  have inTr (p : Model×Fibre) (hp : p∈Ω) : ((extChartAt IM c).symm p.1,L p.2)∈tr.target := by
    apply tr.mem_target.mpr
    change (extChartAt IM c).symm p.1∈(chartAt Model c).source
    simpa only [extChartAt_source] using (extChartAt IM c).map_target hp.1
  exact tr.contMDiffOn_symm.comp (fst.prodMk snd.contMDiff.contMDiffOn) inTr

private theorem localMaterialEnergy_smooth (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) :
    ContDiffOn ℝ ∞ (nominalChartEnergy b₀ c tensor g)
      ((extChartAt IM c).target ×ˢ (univ:Set Fibre)) := by
  let carrier := localMaterialStress b₀ c tensor
  let Ω := (extChartAt IM c).target ×ˢ (univ:Set Fibre)
  have lift := localMaterialStress_smooth b₀ c tensor
  have foot : ContMDiffOn 𝓘(ℝ,Model×Fibre) IM ∞ (fun p => (carrier p).proj) Ω :=
    fun p hp => (Bundle.contMDiffWithinAt_totalSpace.mp (lift p hp)).1
  have metric := (contMDiff_stressMetricCLM g).comp_contMDiffOn foot
  have value : ContMDiffOn 𝓘(ℝ,Model×Fibre) (IM.prod 𝓘(ℝ,ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ (E:=fun _ : M => ℝ) (carrier p).proj
        (stressMetricCLM g (carrier p).proj (carrier p).snd (carrier p).snd)) Ω :=
    metric.clm_bundle_apply₂ lift lift
  intro p hp
  exact ((Bundle.contMDiffWithinAt_totalSpace.mp (value p hp)).2).contDiffWithinAt

private theorem reached_onto_near (row : X→Fibre→L[ℝ]W) (U : Set X) (op : IsOpen U)
    (cont : ContinuousOn row U) (z₀ : X) (hz : z₀∈U) (onto : Surjective (row z₀)) :
    ∃ O : Set X,IsOpen O ∧ z₀∈O ∧ O⊆U ∧ ∀ z∈O,Surjective (row z) := by
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨j,right⟩ := (row z₀).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let T := j.toContinuousLinearMap
  let A (z : X) := (row z).comp T
  have cA : ContinuousOn A U := cont.clm_comp continuousOn_const
  have base : A z₀=1 := by
    ext y
    exact LinearMap.congr_fun right y
  let O := U ∩ A ⁻¹' {f : W→L[ℝ]W | IsUnit f}
  have opened : IsOpen O := cA.isOpen_inter_preimage op Units.isOpen
  refine ⟨O,opened,⟨hz,by change IsUnit (A z₀); rw [base]; exact isUnit_one⟩,fun _ h => h.1,?_⟩
  intro z h
  obtain ⟨u,hu⟩ := (show IsUnit (A z) from h.2)
  have inverse : (row z).comp (T.comp (Ring.inverse (A z)))=ContinuousLinearMap.id ℝ W := by
    change A z*Ring.inverse (A z)=1
    rw [←hu,Ring.inverse_unit,u.mul_inv]
  exact fun y => ⟨(T.comp (Ring.inverse (A z))) y,DFunLike.congr_fun inverse y⟩

/-- Through the prescribed unit vector of the actual row at the center, transport
a kernel stress of the same differentiability class as the row and the material
chart parameter. The last equality identifies the section in the original stress
bundle throughout the chosen neighborhood. -/
theorem actual_row_local_unit_section (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (k : ℕ∞ω) (order : k≤∞)
    (U : Set X) (op : IsOpen U) (point : X→Model) (hp : ContDiffOn ℝ k point U)
    (inside : MapsTo point U (extChartAt IM c).target) (row : X→Fibre→L[ℝ]W) (hr : ContDiffOn ℝ k row U)
    (z₀ : X) (hz : z₀∈U) (onto : Surjective (row z₀)) (v₀ : Fibre) (hk : v₀∈(row z₀).ker)
    (unit : let x := (extChartAt IM c).symm (point z₀)
      let Q := (originalChartTensorEquiv tensor ((extChartAt IM c).map_target (inside hz))).symm v₀
      stressMetricForm g x Q Q=1) :
    ∃ O : Set X,IsOpen O ∧ z₀∈O ∧ ∃ sub : O⊆U,∃ v : X→Fibre,v z₀=v₀ ∧ ContDiffOn ℝ k v O ∧
      ∃ S : X→MaterialTotal,ContMDiffOn 𝓘(ℝ,X) MaterialTotalModel k S O ∧
        ∀ z,∀ ha : z∈O,
          let x := (extChartAt IM c).symm (point z)
          let Q := (originalChartTensorEquiv tensor ((extChartAt IM c).map_target (inside (sub ha)))).symm (v z)
          v z∈(row z).ker ∧ stressMetricForm g x Q Q=1 ∧ S z=TotalSpace.mk' (SymmetricSquare Model) x Q := by
  let chart := extChartAt IM c
  obtain ⟨Ω,opened,inΩ,subset,ontoNear⟩ := reached_onto_near row U op hr.continuousOn z₀ hz onto
  let p (z : X) := (row z).ker.starProjection v₀
  have sp : ContDiffOn ℝ k p Ω := (contDiffOn_kernel_starProjection row (hr.mono subset) ontoNear).clm_apply contDiffOn_const
  have fixed : p z₀=v₀ := (row z₀).ker.starProjection_mem_subspace_eq_self ⟨v₀,hk⟩
  let energy (z : X) := nominalChartEnergy b₀ c tensor g (point z,p z)
  have value (z : X) (v : Fibre) (h : z∈U) :
      nominalChartEnergy b₀ c tensor g (point z,v)=
        stressMetricForm g (chart.symm (point z))
          ((originalChartTensorEquiv tensor (chart.map_target (inside h))).symm v)
          ((originalChartTensorEquiv tensor (chart.map_target (inside h))).symm v) := by
    simpa only [chart.right_inv (inside h)] using
      nominalChartEnergy_original b₀ c tensor g (chart.symm (point z)) (chart.map_target (inside h)) v
  have se : ContDiffOn ℝ k energy Ω :=
    ((localMaterialEnergy_smooth (g:=g) b₀ c tensor).of_le order).comp ((hp.mono subset).prodMk sp)
      (fun _ h => ⟨inside (subset h),mem_univ _⟩)
  have eone : energy z₀=1 := by
    change nominalChartEnergy b₀ c tensor g (point z₀,p z₀)=1
    rw [fixed,value z₀ v₀ hz]
    exact unit
  let O := Ω ∩ energy ⁻¹' Ioi (0:ℝ)
  have openO : IsOpen O := se.continuousOn.isOpen_inter_preimage opened isOpen_Ioi
  have Osub : O⊆Ω := fun _ h => h.1
  have sub := Osub.trans subset
  have Pos (z : X) (h : z∈O) : 0<energy z := h.2
  let a (z : X) := (Real.sqrt (energy z))⁻¹
  let v (z : X) := a z • p z
  have sv : ContDiffOn ℝ k v O :=
    (((se.mono Osub).sqrt (fun z h => (Pos z h).ne')).inv (fun z h => (Real.sqrt_pos.2 (Pos z h)).ne')).smul
      (sp.mono Osub)
  let S (z : X) := localMaterialStress b₀ c tensor (point z,v z)
  have pair := (hp.mono sub).prodMk sv
  have lift : ContMDiffOn 𝓘(ℝ,X) MaterialTotalModel k S O :=
    ((localMaterialStress_smooth b₀ c tensor).of_le order).comp pair.contMDiffOn
      (fun _ h => ⟨inside (sub h),mem_univ _⟩)
  refine ⟨O,openO,⟨inΩ,by change 0<energy z₀; rw [eone]; exact zero_lt_one⟩,sub,v,?_,sv,S,lift,?_⟩
  · simp [v,a,eone,fixed]
  intro z haz x Q
  let hx : x∈chart.source := chart.map_target (inside (sub haz))
  let co := originalChartTensorEquiv tensor hx
  have pker : p z∈(row z).ker := (row z).ker.starProjection_apply_mem _
  have eqEnergy : energy z=stressMetricForm g x (co.symm (p z)) (co.symm (p z)) := value z _ (sub haz)
  have normEq : a z*a z*energy z=1 := by
    have hs := Real.sq_sqrt (Pos z haz).le
    dsimp only [a]
    field_simp [(Real.sqrt_pos.2 (Pos z haz)).ne'] <;> nlinarith [hs]
  refine ⟨(row z).ker.smul_mem _ pker,?_,?_⟩
  · change stressMetricCLM g x (co.symm (a z • p z)) (co.symm (a z • p z))=1
    rw [co.symm.map_smul]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a z*(a z*stressMetricForm g x (co.symm (p z)) (co.symm (p z)))=1
    rwa [←eqEnergy,←mul_assoc]
  · simpa only [S,x,chart,(extChartAt IM c).right_inv (inside (sub haz))] using localMaterialStress_at b₀ c tensor x hx (v z)

end LocalActualKernel

section SignedPhysicalMeans

open MeasureTheory Metric NewBatch06 GlobalEmbedding.Upgrade Correction.Phase1 GaussianPrimary
open scoped MeasureTheory ComplexOrder MatrixOrder

variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {h : ℕ}
  {N : NormalMeanChart Fibre h F e σ} {y : Model} {hy : y ∈ N.domain}
  {Ω : Type*} [MeasurableSpace Ω]

-- Check the transferred operator, Gaussian, and Haar declarations at their public names.
#print axioms nativeMaterialRaw_weighted_jets
#print axioms nativeMaterialRaw_norm
#print axioms jointPhysicalGaussianRaw_at_chart
#print axioms jointPhysicalGaussianRaw_tube
#print axioms jointPhysicalGaussianRaw_from_spatial_jet
#print axioms weighted_jet_precompose_contraction
#print axioms frozen_mean_joint_host_weighted
#print axioms jointPhysicalGaussianRaw_from_joint_jet
#print axioms weighted_spatial_operator_comp_price
#print axioms jointPhysicalHaarColumn_weighted_spatial_price
#print axioms frozen_mean_host_weighted_jets
#print axioms frozen_mean_host_weighted_of_jet
#print axioms jointPhysicalHaarColumn_from_spatial_jet
#print axioms jointPhysicalHaarColumn_from_spatial_row_frame
#print axioms frozen_mean_host_sub_norm_le
#print axioms jointPhysicalHaarColumn_frozen_oscillation
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices
#print axioms ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.physical_column_eq
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor_before_strength
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_strength
#print axioms jointPhysicalHaarColumn_scale_smooth
#print axioms jointPhysicalHaarColumn_uniform_scale_tube
#print axioms ReferenceOutputRoom.SamplingTemplate.uniform_angular_haar_norms
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_scale
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices_before_scale
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_column_oscillation
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_gaussian_prices_before_scale
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_gaussian_prices_before_scale
#print axioms normalizedMeanReaderLift_norm
#print axioms normalizedMeanGraphRead_norm
#print axioms normalizedMeanGraphRead_weighted_jets
#print axioms normalizedMeanGraphColumn_weighted_jets
#print axioms normalizedMeanGraphRead_oscillation
#print axioms normalizedMeanGraphColumn_oscillation

/-- The unit stress comparison pays for a coordinate covector through
the right input of the actual chart metric. The same physical column
and the same prescribed-unit stress are used on both sides. -/
theorem physical_menu_coordinate_floor
    (P₀ : PhysicalMeanMenu N y hy Ω) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x∈(extChartAt IM c).source)
    (margin U₀ G₀ K₀ : ℝ) (hm : 0<margin) (hU : 0<U₀) (hG : 0<G₀) (hK : 0<K₀)
    (metricPrice : ‖(N.metric y).toContinuousLinearMap‖≤K₀)
    (liftPrice : ∀ u,‖P₀.coordinates.symm u‖≤G₀*‖u‖)
    (unitPrice : ∀ q:Fibre,let Q:=(originalChartTensorEquiv tensor hx).symm q
        stressMetricForm g₀ x Q Q=1 → ‖q‖≤U₀)
    (physical : ∀ q:Fibre,q∈(N.row y).ker →
      let Q:=(originalChartTensorEquiv tensor hx).symm q
      stressMetricForm g₀ x Q Q=1 → ∃ j,margin≤P₀.column j q) :
    ∀ u:CriticalEmbedding.E P₀.dim,‖u‖=1 →
      ∃ j,margin/(K₀*G₀*U₀)≤inner ℝ (P₀.vector j) u := by
  intro u unitU
  have nu : u≠0 := by intro zero; simp only [zero,norm_zero] at unitU; norm_num at unitU
  obtain ⟨v,nv,dual⟩ := physical_right_kernel_read (hy:=hy) P₀.coordinates u nu
  let co := originalChartTensorEquiv tensor hx
  let a := (Real.sqrt (stressMetricForm g₀ x (co.symm (v:Fibre)) (co.symm (v:Fibre))))⁻¹
  obtain ⟨ha,ker,_,energy⟩ := actual_row_normalize_stress tensor g₀ x hx (N.row y)
    (v:Fibre) v.property (fun zero => nv (Subtype.ext zero))
  let q : Fibre := a • (v:Fibre)
  have uq : ‖q‖≤U₀ := unitPrice q energy
  let w := P₀.coordinates.symm u
  have wu : ‖(w:Fibre)‖≤G₀ := by simpa only [w,unitU,mul_one] using liftPrice u
  have readOne : N.metric y (w:Fibre) (v:Fibre)=1 := by
    rw [dual,show P₀.coordinates w=u from P₀.coordinates.apply_symm_apply u,
      real_inner_self_eq_norm_sq,unitU,one_pow]
  have readScale : N.metric y (w:Fibre) q=a := by
    change N.metric y (w:Fibre) (a • (v:Fibre))=a
    rw [map_smul,smul_eq_mul,readOne,mul_one]
  have scaleBound : a≤K₀*G₀*U₀ := calc
    a = ‖N.metric y (w:Fibre) q‖ := by rw [readScale,Real.norm_eq_abs,abs_of_pos ha]
    _ ≤ ‖N.metric y (w:Fibre)‖*‖q‖ := (N.metric y (w:Fibre)).le_opNorm q
    _ ≤ (K₀*G₀)*U₀ := by
      apply mul_le_mul _ uq (norm_nonneg q) (mul_nonneg hK.le hG.le)
      exact ((N.metric y).toContinuousLinearMap.le_opNorm (w:Fibre)).trans
        (mul_le_mul metricPrice wu (norm_nonneg _) hK.le)
  obtain ⟨j,good⟩ := physical q ker energy
  change margin≤P₀.column j (a • (v:Fibre)) at good
  rw [map_smul,smul_eq_mul] at good
  have positive : 0<P₀.column j v :=
    pos_of_mul_pos_right (hm.trans_le good) ha.le
  have value : inner ℝ (P₀.vector j) u=P₀.column j v := by
    change inner ℝ (P₀.coordinates (N.projectMean y hy (P₀.column j))) u=_
    rw [←dual,projected_mean_kernel_read]
  refine ⟨j,?_⟩
  rw [value,div_le_iff₀ (mul_pos (mul_pos hK hG) hU),mul_comm]
  exact good.trans (mul_le_mul_of_nonneg_right scaleBound positive.le)

/-- One positive coordinate margin works on every original cutoff core.
The numerical margin is chosen before the chart point, the realized
row, the moving graph and its finite list of actual physical columns. -/
theorem original_cutoff_coordinate_margin_all
    (b₀ : Basis (Fin n) ℝ Model) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (physicalMargin : ℝ) (hp : 0<physicalMargin) :
    let cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inside (i:«ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ γ>0,∀ (Ω₁:Type*) [MeasurableSpace Ω₁],∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,
      ∀ {h₁:ℕ} {F₁:M→CriticalEmbedding.E (criticalDim n)} {e₁:OpenPartialHomeomorph M Model}
        {σ₁:ℝ} (N₁:NormalMeanChart Fibre h₁ F₁ e₁ σ₁) (z:Model) (hz:z∈N₁.domain)
        (P₁:PhysicalMeanMenu N₁ z hz Ω₁), N₁.metric z=metric →
        (∀ u,‖P₁.coordinates.symm u‖≤2*‖u‖) →
        (∀ q:Fibre,q∈(N₁.row z).ker →
          let Q:=(originalChartTensorEquiv tensor (inside i hx)).symm q
          stressMetricForm g₀ x Q Q=1 → ∃ j,physicalMargin≤P₁.column j q) →
          ∀ u:CriticalEmbedding.E P₁.dim,‖u‖=1→∃ j,γ≤inner ℝ (P₁.vector j) u := by
  intro cut inside
  obtain ⟨S,kS,_,_,_,unit⟩ := original_cutoff_unit_stress_compact (atlas:=atlas)
    (g:=g₀) b₀ tensor chart charts
  obtain ⟨U,up⟩ := kS.bddAbove_image continuous_norm.continuousOn
  let cap := max 1 U
  let cost := max 1 ‖metric.toContinuousLinearMap‖
  have hc : 0<cap := zero_lt_one.trans_le (le_max_left _ _)
  have hm : 0<cost := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨physicalMargin/(cost*2*cap),div_pos hp (mul_pos (mul_pos hm (by norm_num)) hc),?_⟩
  intro Ω₁ measurable i x hx h₁ F₁ e₁ σ₁ N₁ z hz P₁ same coords pay
  letI : MeasurableSpace Ω₁ := measurable
  refine physical_menu_coordinate_floor P₁ tensor g₀ x (inside i hx) physicalMargin
    cap 2 cost hp hc (by norm_num) hm ?_ coords ?_ pay
  · rw [same]
    exact le_max_right _ _
  · intro q Q hq
    exact (up ⟨q,unit i x hx q hq,rfl⟩).trans (le_max_right _ _)

theorem original_cutoff_coordinate_margin
    (b₀ : Basis (Fin n) ℝ Model) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (physicalMargin : ℝ) (hp : 0<physicalMargin) :
    let cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inside (i:«ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ γ>0,∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,
      ∀ {h₁:ℕ} {F₁:M→CriticalEmbedding.E (criticalDim n)} {e₁:OpenPartialHomeomorph M Model}
        {σ₁:ℝ} (N₁:NormalMeanChart Fibre h₁ F₁ e₁ σ₁) (z:Model) (hz:z∈N₁.domain)
        (P₁:PhysicalMeanMenu N₁ z hz Ω), N₁.metric z=metric →
        (∀ u,‖P₁.coordinates.symm u‖≤2*‖u‖) →
        (∀ q:Fibre,q∈(N₁.row z).ker →
          let Q:=(originalChartTensorEquiv tensor (inside i hx)).symm q
          stressMetricForm g₀ x Q Q=1 → ∃ j,physicalMargin≤P₁.column j q) →
          ∀ u:CriticalEmbedding.E P₁.dim,‖u‖=1→∃ j,γ≤inner ℝ (P₁.vector j) u := by
  intro cut inside
  obtain ⟨γ,hγ,works⟩ := original_cutoff_coordinate_margin_all (atlas:=atlas) b₀ tensor g₀
    chart charts metric physicalMargin hp
  exact ⟨γ,hγ,works Ω⟩

#print axioms exists_normalized_mean_kernel_graph
#print axioms original_cutoff_coordinate_margin



/-- The reached normal mean uses that same explicit graph, with the
fixed center orthogonal projection and inclusion norm at most two. -/
theorem exists_normalized_mean_kernel_graph_quantitative
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain) :
    ∃ graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀,
      graph.domain=N₀.domain∩{z | nativeKernelRowCost (N₀.row y₀) (N₀.onto y₀ atN) *
        ‖N₀.row z-N₀.row y₀‖<(1:ℝ)/4} ∧
      graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto ∧
      (∀ z∈graph.domain,‖graph.inclusion z‖≤2) ∧
      ∀ z,graph.inclusion z=supportedKernelParametrization
        (N₀.row y₀) (N₀.onto y₀ atN) (N₀.row z) :=
  exists_quantitative_normalized_kernel_graph N₀.row N₀.openDomain N₀.rowSmooth
    y₀ atN (N₀.onto y₀ atN)

#print axioms exists_normalized_mean_kernel_graph_quantitative


/-- The same full metric-row price already contains a genuine right
inverse and its value bound; no additional spectral premise is added. -/
theorem normalized_mean_kernel_cost_of_metric_price
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain)
    (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre) {J₀ : ℕ} {K₀ : ℝ}
    (paid : FullMetricRowJetPrice metric J₀ K₀ (N₀.row y₀)) :
    nativeKernelRowCost (N₀.row y₀) (N₀.onto y₀ atN)≤1+K₀ :=
  nativeKernelRowCost_le_of_rightInverse (N₀.row y₀) (N₀.onto y₀ atN)
    (metricRowRightInverse metric (N₀.row y₀)) paid.2.1 paid.2.2.1

/-- Construct the normalized graph on a prescribed spatial ball using
the original metric inverse fee and the actual first row derivative.
The ball is chosen before this construction and is the literal domain. -/
theorem exists_normalized_mean_kernel_graph_on_ball
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain)
    (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre) {J₀ : ℕ} {K₀ s₀ w₀ R₀ : ℝ}
    (paid : FullMetricRowJetPrice metric J₀ K₀ (N₀.row y₀))
    (hs : 0<s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆N₀.domain)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ N₀.row z‖≤R₀)
    (small : (1+K₀)*R₀*s₀<w₀/4) :
    ∃ graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀,
      graph.domain=Metric.ball y₀ s₀ ∧ graph.domain⊆N₀.domain ∧
      graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto ∧
      (∀ z∈graph.domain,‖graph.inclusion z‖≤2) ∧
      ∀ z,graph.inclusion z=supportedKernelParametrization
        (N₀.row y₀) (N₀.onto y₀ atN) (N₀.row z) := by
  obtain ⟨old,domain,projected,bound,formula⟩ :=
    exists_normalized_mean_kernel_graph_quantitative N₀ y₀ atN
  have closedIncluded := quantitative_kernel_graph_closedBall_of_rightInverse
    N₀.row N₀.openDomain N₀.rowSmooth y₀ (N₀.onto y₀ atN) old domain
    (metricRowRightInverse metric (N₀.row y₀)) paid.2.1 paid.2.2.1
    hs.le hw hR inside first small
  have included : Metric.ball y₀ s₀⊆old.domain :=
    fun _ hz => closedIncluded (Metric.ball_subset_closedBall hz)
  let graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀ :=
    {domain:=Metric.ball y₀ s₀,isOpen_domain:=Metric.isOpen_ball,
      center_mem:=Metric.mem_ball_self hs,inclusion:=old.inclusion,
      smooth_inclusion:=old.smooth_inclusion.mono included,coordinates:=old.coordinates,
      fiberEquiv:=fun z hz => old.fiberEquiv z (included hz),
      inclusion_eq:=fun z hz u => old.inclusion_eq z (included hz) u,
      coordinates_eq:=fun z hz u => old.coordinates_eq z (included hz) u}
  exact ⟨graph,rfl,fun _ hz => inside (Metric.ball_subset_closedBall hz),
    projected,fun z hz => bound z (included hz),formula⟩

#print axioms normalized_mean_kernel_cost_of_metric_price
#print axioms exists_normalized_mean_kernel_graph_on_ball


section OriginalFrameOscillation

open CriticalEmbedding.Convergence.Smoothing

/-- A genuine unweighted first spatial price pays the variation of the
same full frame on a prescribed ball. The fee is not divided by its
radius, and can be bought before the physical observation width. -/
theorem normal_mean_frame_oscillation
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model) {s₀ R₀:ℝ} (hs:0≤s₀)
    (inside:Metric.closedBall y₀ s₀⊆N₀.domain)
    (paid:WeightedJetBound 1 ⟨1,by norm_num⟩
      (Metric.closedBall y₀ s₀) N₀.frame R₀) :
    ∀ z∈Metric.closedBall y₀ s₀,
      ‖N₀.frame z-N₀.frame y₀‖≤R₀*s₀ ∧
      ‖N₀.frame z‖≤‖N₀.frame y₀‖+R₀*s₀ := by
  have first (z:Model) (hz:z∈Metric.closedBall y₀ s₀) : ‖fderiv ℝ N₀.frame z‖≤R₀ := by
    simpa only [pow_one,one_mul,norm_iteratedFDeriv_one] using paid.2 1 le_rfl z hz
  intro z hz
  have raw:‖N₀.frame z-N₀.frame y₀‖≤R₀*‖z-y₀‖ :=
    (convex_closedBall y₀ s₀).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu=>(N₀.frameSmooth.contDiffAt (N₀.openDomain.mem_nhds (inside hu))).differentiableAt (by simp)) first (Metric.mem_closedBall_self hs) hz
  have distance:‖z-y₀‖≤s₀ := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have changePrice:=raw.trans (mul_le_mul_of_nonneg_left distance paid.1)
  refine ⟨changePrice,?_⟩
  calc
    ‖N₀.frame z‖=‖(N₀.frame z-N₀.frame y₀)+N₀.frame y₀‖:=by rw [sub_add_cancel]
    _≤‖N₀.frame z-N₀.frame y₀‖+‖N₀.frame y₀‖:=norm_add_le _ _
    _≤R₀*s₀+‖N₀.frame y₀‖:=add_le_add_right changePrice _
    _=‖N₀.frame y₀‖+R₀*s₀:=add_comm _ _

theorem normal_mean_frame_small_on_ball
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model) {s₀ R₀ η:ℝ} (hs:0≤s₀)
    (inside:Metric.closedBall y₀ s₀⊆N₀.domain)
    (paid:WeightedJetBound 1 ⟨1,by norm_num⟩
      (Metric.closedBall y₀ s₀) N₀.frame R₀)
    (atCenter:‖N₀.frame y₀‖≤1) (small:R₀*s₀≤η) :
    ∀ z∈Metric.closedBall y₀ s₀,‖N₀.frame z-N₀.frame y₀‖≤η ∧ ‖N₀.frame z‖≤1+η := by
  intro z hz
  obtain ⟨variation,value⟩:=normal_mean_frame_oscillation N₀ y₀ hs inside paid z hz
  exact ⟨variation.trans small,value.trans (add_le_add atCenter small)⟩

#print axioms normal_mean_frame_oscillation
#print axioms normal_mean_frame_small_on_ball

end OriginalFrameOscillation

end SignedPhysicalMeans

end RegisteredMetricUnits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths