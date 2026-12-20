import CriticalEmbedding.Installation.TerminalActiveSignedWindows
import CriticalEmbedding.Coefficients.NativeElectedCorrectionEntry
import CriticalEmbedding.Installation.TerminalSignedTemplates
import CriticalEmbedding.Installation.TerminalPhysicalOwnerWindows
import CriticalEmbedding.Installation.TerminalPairedParameters
import CriticalEmbedding.Installation.TerminalFrameTransport
import CriticalEmbedding.Installation.TerminalPerturbedShell
import CriticalEmbedding.Installation.TerminalParameterMasks
import CriticalEmbedding.Installation.TerminalSignedCells
import CriticalEmbedding.Installation.TerminalChartExtensions
import CriticalEmbedding.Installation.TerminalStressMetric
import CriticalEmbedding.Installation.TerminalFundedDomains
import CriticalEmbedding.Installation.TerminalPlacedStrain
import CriticalEmbedding.Installation.TerminalNormalRoomJets
import CriticalEmbedding.Installation.TerminalNominalMeanCharts
import CriticalEmbedding.Installation.TerminalSynthesisJetBudget
import CriticalEmbedding.Installation.TerminalNominalTensorFloor
import CriticalEmbedding.Installation.TerminalNormalShapeRecovery
import CriticalEmbedding.Installation.TerminalAppliedMeanChart
import CriticalEmbedding.Installation.TerminalPerformedReference
import CriticalEmbedding.Installation.TerminalPhysicalSampling
import CriticalEmbedding.Installation.TerminalShapeSamplingEstimates
import CriticalEmbedding.Installation.TerminalSampleGauge
import CriticalEmbedding.Coefficients.NativeBufferedGaussianData
import CriticalEmbedding.Coefficients.NativeEmbeddedInitialMetric
import CriticalEmbedding.Coefficients.NativeInstalledEndpointData
import CriticalEmbedding.Coefficients.NativeGaussianFullShapeGroup
import CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalInstalledJetBalance
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.Data.Set.Sigma
import Upgrade.RankQSchurRank

/-!
# Terminal sampled shape

The funded history on a compact manifold supplies a common family of
physical mean rooms and paid normal jets at the original terminal scale.
The active template cover, the prepaid stress-kernel margin, and the
physical sampling windows are now proved in `TerminalSignedTemplates`
and `TerminalActiveSignedWindows`; abstract angular-energy and spatial
quadrature lemmas live in `TerminalAngularEnergy`.
-/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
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
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)
private local instance oldNorm (x : M) : NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) : NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc (materialPulseLower 4) (materialPulseUpper 4))
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i

open SliceCoordinates (electedSliceColumn electedFourierTable)
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B spray (materialRawDecode q) pulse

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physicalGraph" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialRef" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "validCols" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1

local notation "alphaRatios" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "realSt" => realize (n := n) innerData columns initialRef width alphaRatios pulseWidth αp
variable (doors : ∀ j ≤ «D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
  let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s place.immersive place.door weak
    (fun i x _ => fields.2.2.2.1 i x)
  let st₀ := realize (n := n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (st₀ j).F (st₀ (j+1)).F)
local notation "slope" => historySlope alphaRatios αp
local notation "carry" => realize_carries innerData columns initialRef width alphaRatios pulseWidth αp validCols doors bCount
local notation "prior" => realSt bCount
local notation "speed" => incomingPulseMark innerData columns initialRef prior validCols carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "table" => Th time
local notation "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((table).residualGram H₁ A x v w) +
  ∑ i∈(H₁).axes,formalTrigMean ((table).masterGram H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (realSt j).F)

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width alphaRatios pulseWidth αp doors x))
variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paidCols" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paidCols physicalGraph width alphaRatios pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => _root_.CriticalEmbedding.Endpoint.physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "pull" i:arg => ((atlas.chart i).symm : CriticalEmbedding.E n → M)
local notation "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))
local notation "Pheight" => criticalHeightReadout n h₇
local notation "path" => nativeInstalledHistory innerData paidCols physicalGraph width alphaRatios pulseWidth αp Fout

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "Receipt" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := materialRawDecode q)
    (atlas := atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

open SignedPencils.P04 Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation "roomAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "coreAt" a:arg => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width alphaRatios pulseWidth αp doors a (pull i) (w).point

theorem funded_room_old_frame_strength_smooth
    (a : M) (center : Model) (start : Local) (j : ℕ) (cost : ShapePrices)
    (regular : ∀ s, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ s)) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := (innerData).inChart e
    let cb := (paidCols).inChart e
    let Ω := roomAt a
    let K := coreAt a
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let fr := actualFrame a i w
    let axis := fun (r : Fin qFrame) x =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) r)).val
    let past := ordinaryPrefix (n:=n) cd cb (physicalGraph ∘ (e.symm : Model→M)) width alphaRatios bCount
    let post := pulseStep (n:=n) cd cb past pulseWidth αp
    let traj := realize (n:=n) innerData paidCols physicalGraph width alphaRatios pulseWidth αp
    ShapeInputs j K Ω (fun _=>charge) cost w fr →
    (traj (bCount+1)).InChart post e Ω →
    (∀ r, ContDiffOn ℝ ∞ (post.read (axis r)) Ω) →
    ContDiffOn ℝ ∞ (fun y => (fr.frame y).toContinuousLinearMap) w.domain ∧
    ContDiffOn ℝ ∞ (terminalHeldStrength fr w.C) w.domain := by
  intro i e cd cb Ω K w₀ V w fr axis past post traj H chart smoothAxes
  have sub : Ω ⊆ U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4 ≤ rooms.radius a by
        linarith [rooms.positive a]) hx))).1
  have inChart := (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i)).mono
    (sub.trans (U.patch_target i))
  have aff : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul (w.scale:ℝ))
  have carriedValid := (critical_history_valid «D» h₇ innerData columns u height s).mpr validCols
  have carriedDoors := (critical_history_doors «D» h₇ innerData columns u height s
    width alphaRatios pulseWidth αp).mpr doors
  have frameId := realizedRecipeFrame_withColumns names
    (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    fraction strength physicalGraph (seeds.critical a) (paidCols).weak paidCols (seeds.critical_columns a)
    width alphaRatios pulseWidth αp (pull i) w.point carriedValid carriedDoors
  change fr = _ at frameId
  have axisEq (r : Fin qFrame) : EqOn
      (fun y => fr.frame y (EuclideanSpace.single r (1:ℝ)))
      ((post.read (axis r)) ∘ w.point) w.domain := by
    intro y hy
    rw [frameId]
    have op := congrArg (fun T : Target →L[ℝ] Target => T (axis r (w.point y)))
      (chart.operator_eq (H.valid.material hy))
    change (traj (bCount + 1)).G (e.symm (w.point y))
        (seeds.critical a (e.symm (w.point y)) (EuclideanSpace.single r (1 : ℝ))).val =
      post.G (w.point y) (axis r (w.point y))
    rw [← EuclideanSpace.basisFun_apply (Fin qFrame) ℝ r]
    exact op
  have cutEq (r : Fin qFrame) (ordinary : fr.kind r = .ordinary) :
      ∃ k : Fin bCount, fr.cutoff r = (fraction k ∘ (pull i)) ∘ w.point := by
    rw [frameId] at ordinary ⊢
    rcases tag : names r with k | u
    · exact ⟨k,by funext y; simp [recipeTerminalFrame,tag]⟩
    · rcases u with spare | extra <;> simp [recipeTerminalFrame,recipeKind,tag] at ordinary
  apply old_frame_strength_smooth_of_columns fr H.valid.openDomain H.valid.C_ge
  · intro r
    exact ((smoothAxes r).comp aff.contDiffOn H.valid.material).congr (axisEq r)
  · intro r ordinary
    obtain ⟨k,hk⟩ := cutEq r ordinary
    rw [hk]
    have sm : ContDiffOn ℝ ∞ (fraction k ∘ (pull i)) Ω :=
      ((donorFraction_smooth χ regular upperSiteLabel k.castSucc).comp_contMDiffOn inChart).contDiffOn
    exact sm.comp aff.contDiffOn H.valid.material
  · exact H.cutoff_range

#print axioms funded_room_old_frame_strength_smooth

include rawSmooth in
theorem funded_original_room_material (a : M) (hn : 100 ≤ n)
    (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (posCharge : 0 < charge) :
    let i := rooms.chart a
    let Ω := roomAt a
    let K := coreAt a
    let zeroTime := fun _ : M => (⟨0, by simp⟩ : Time)
    let T0 := terminalFourierChartData (Th zeroTime) (pull i)
    let base := terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) (pull i)
    ∃ S0 : FourPartEntryMaterial T0 base,
      S0.compact = K ∧ S0.openSet = Ω ∧ S0.initial = (fun _ => charge) := by
  classical
  intro i Ω K zeroTime T0 base
  have target : Ω ⊆ (atlas.chart i).target := by
    intro x hx
    have hr := rooms.positive a
    have hx' := rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a / 4 ≤ rooms.radius a by linarith) hx))
    exact U.patch_target i hx'.1
  have sep := (electedInnerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code
    seed χ weight weak fields (fun _ _ => 1) (fun _ => 1) 1 1 1
    orderₚ B spray (materialRawDecode q) zeroTime hn hz).1
  have row (k : Register n → ℤ) :
      ContDiffOn ℝ ∞ (fun y => T0.physicalReading 1 y k) Ω :=
    chart_reading_smooth («D» := «D») (seed := seed) (spray := spray)
      (q := materialRawDecode q) (atlas := atlas) rawSmooth i k Ω target
  let S0 : FourPartEntryMaterial T0 base := {
    compact := K
    openSet := Ω
    initial := fun _ => charge
    separated := ⟨sep.master, sep.masterOpp, sep.residual, sep.residualOpp⟩
    isCompact := isCompact_closedBall _ _
    isOpen := Metric.isOpen_ball
    included := Metric.closedBall_subset_ball (by
      change rooms.radius a / 8 < rooms.radius a / 4
      linarith [rooms.positive a])
    phases := fun j => row (baseRow T0 base j)
    eventPhases := by
      intro o
      unfold materialEventPhase
      exact row _
    ceiling := fun _ => posCharge.le }
  exact ⟨S0, rfl, rfl, rfl⟩

#print axioms funded_original_room_material

include hh rawSmooth in
private theorem funded_applied_last_waveform_stage_reading (a : M) (center : Model) (start : Local) (j : ℕ)
    (L B₀ low : ℝ) (hlow : 0<low)
    (column divided axes : ℝ≥0) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (smoothPre : ContMDiff IM 𝓘(ℝ,Target) ∞ pre)
    (smoothEnd : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) :
    let i := rooms.chart a
    let e := atlas.chart i
    let Ω := roomAt a
    let K := coreAt a
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
    let T0 := terminalFourierChartData (Th zeroTime) (pull i)
    let base := terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) (pull i)
    let Hc := terminalDebitChartData H₁ (pull i)
    let bg : Endpoint.TerminalBackground (Fin bCount) Model :=
      ⟨Hc.ordinaryWeight,Hc.pulseAmplitude,Hc.pulseEnergy,ratios,rp⟩
    let pref := historyDebit (n:=n) innerData paidCols physicalGraph width alphaRatios pulseWidth αp
    let lastD : Phase1.CovariantTwoTensorField n M := fun x =>
      ((table).install H₁).family A x - ∑ l ∈ Finset.range (bCount+1), pref l x
    let fullD := fun l : ℕ => if l=bCount+1 then lastD else pref l
    let fullSl := fun l : ℕ => if l=bCount+1 then αt else historySlope alphaRatios αp l
    let cost := fundedShapePrices fees hist j bCount qFrame B₀ low hlow column divided axes 2
    FundedReferenceWindowAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
      (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) i center start j hist fees divided →
    ShapeInputs j K Ω (fun _=>charge) cost w (actualFrame a i w) →
    TerminalStageReading w (terminalDebit T0 (bg.install base rt) A) path fullD fullSl (bCount+1) e := by
  classical
  intro i e Ω K w₀ V w zeroTime T0 base Hc bg pref lastD fullD fullSl cost rec H
  have sub : Ω ⊆ U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4 ≤ rooms.radius a by
        linarith [rooms.positive a]) hx))).1
  have domain : V ⊆ w₀.domain := fun _ hy => sub (H.valid.material hy)
  have toTarget : MapsTo w.point w.domain e.target :=
    fun y hy => U.patch_target i (sub (H.valid.material hy))
  have before : path (bCount+1)=pre := if_pos le_rfl
  have after : path (bCount+1+1)=Fout := if_neg (Nat.not_succ_le_self _)
  have slopeAt : fullSl (bCount+1)=w.μ := if_pos rfl
  have lastAt (x : M) (v v' : TangentSpace IM x) :
      lastD x v v' = ((table).install H₁).family A x v v' -
        ∑ k ∈ Finset.range (bCount+1), pref k x v v' := by
    simp only [lastD,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply]
  have hprice := electedInnerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code
    seed χ weight weak fields (fun _ _ => 1) ratios rp rt strength
    orderₚ B spray (materialRawDecode q) time hn hz
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow :=
    masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  exact {
    strength := slopeAt
    smoothOld := by rw [before]; exact smoothPre
    smoothNew := by rw [after]; exact smoothEnd
    maximal := atlas.smoothChart i
    inside := toTarget
    old := by
      intro y hy
      rw [before]
      exact (congrFun rec.2.2.2.2.1 y).symm
    newPosition := by
      refine ⟨(terminalWidth:ℝ)⁻¹ • (Fout-pre) ((pull i) center),?_⟩
      rw [after]
      exact rec.2.2.2.2.2.2.1.mono domain
    purchased := by
      intro y hy v v'
      let z₁ := w.point y
      let E₁ := inverseChartTangent e z₁
      have hb := original_critical_prefix_book (hh:=hh) (seed:=seed) (spray:=spray)
        (q:=q) (place:=place) width pulseWidth doors hn hz ((pull i) z₁) (E₁ v) (E₁ v')
      have ht := native_terminal_debit_pullback (table) H₁ hprice.1 slow e
        (atlas.smoothChart i) A z₁ (toTarget hy) v v'
      change fullD (bCount+1) ((pull i) z₁) (E₁ v) (E₁ v') = terminalDebit T0 Hc A z₁ v v'
      rw [show fullD (bCount+1)=lastD from if_pos rfl,lastAt]
      exact (hb.trans ht.symm).trans
        (elected_chart_terminal_debit («D»:=«D») (seed:=seed) (spray:=spray)
          (q:=materialRawDecode q) (σ:=χ) (fields:=fields) (atlas:=atlas)
          i zeroTime time ratios rp rt strength hn hz A z₁ v v') }

include hh in
private theorem funded_applied_last_waveform_old_columns (a : M) (center : Model) (start : Local) (j : ℕ)
    (order : j+1≤J) (L B₀ low : ℝ) (hlow : 0<low)
    (column divided axes : ℝ≥0) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ)) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := (innerData).inChart e
    let cb := (paidCols).inChart e
    let Ω := roomAt a
    let K := coreAt a
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let axis := fun (r : Fin qFrame) x =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) r)).val
    let past := ordinaryPrefix (n:=n) cd cb (physicalGraph ∘ (e.symm : Model→M)) width alphaRatios bCount
    let post := pulseStep (n:=n) cd cb past pulseWidth αp
    let cost := fundedShapePrices fees hist j bCount qFrame B₀ low hlow column divided axes 2
    ShapeInputs j K Ω (fun _=>charge) cost w (actualFrame a i w) →
    PrefixChartReadings innerData paidCols physicalGraph e (U.patch i) J width pulseWidth alphaRatios αp L B₀ low column cap →
    (∀ r,ContDiffOn ℝ ∞ (post.read (axis r)) Ω ∧ WeightedJetBound J pulseWidth Ω (post.read (axis r)) axes) →
    (∀ r (S : Set Model),S⊆Ω → JetBudget J pulseWidth Ω S (fraction r ∘ (e.symm : Model→M)) 2) →
    τ*(2*(1+(2:ℝ))*(axes:ℝ))≤1 →
    ∀ k z, z∈w.observations →
      DifferentiableAt ℝ (gainedOldColumn (actualFrame a i w) w.C k) z ∧
      ‖fderiv ℝ (gainedOldColumn (actualFrame a i w) w.C k) z‖≤1 := by
  classical
  intro i e cd cb Ω K w₀ V w axis past post cost H reads axisPrice cutPrice limit
  have sub : Ω ⊆ U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4 ≤ rooms.radius a by
        linarith [rooms.positive a]) hx))).1
  have observed : w.point '' w.observations⊆Ω := by
    rintro _ ⟨t,ht,rfl⟩
    exact H.valid.material (H.valid.observed ht)
  have ax₁ (k : Fin qFrame) :
      JetBudget 1 pulseWidth Ω (w.point '' w.observations) (post.read (axis k)) axes := by
    have row := axisPrice k
    refine ⟨row.1.of_le (by simp),axes.property,?_⟩
    intro d' hd' x hx
    exact row.2.2 d' (by omega) x (observed hx)
  have cut₁ (k : Fin bCount) :
      JetBudget 1 pulseWidth Ω (w.point '' w.observations) (fraction k ∘ (e.symm : Model→M)) 2 := by
    have cut := cutPrice k _ observed
    refine ⟨cut.1.of_le (by exact_mod_cast (show 1≤J by omega)),cut.2.1,?_⟩
    exact fun d' hd' x hx => cut.2.2 d' (by omega) x hx
  let traj := realize (n:=n) innerData paidCols physicalGraph width alphaRatios pulseWidth αp
  have cv := (critical_history_valid «D» h₇ innerData columns u height s).mpr validCols
  have cdor := (critical_history_doors «D» h₇ innerData columns u height s width alphaRatios pulseWidth αp).mpr doors
  let carried := realize_carries innerData paidCols physicalGraph width alphaRatios pulseWidth αp cv cdor (bCount+1)
  let wave := fun x => pulseK innerData paidCols (traj bCount) (x,(pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x)
  have oldCols := funded_recipe_old_columns w names innerData fraction wave physicalGraph (seeds.critical a)
    (traj (bCount+1)) carried post e Ω (cut_prefix_chart reads.after sub) pulseWidth ratio
    H.valid.C_ge Metric.isOpen_ball H.valid.material H.valid.openDomain H.valid.observed axes 2 (by norm_num)
    ax₁ cut₁ limit
  have frameId := realizedRecipeFrame_withColumns names
    (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) fraction strength physicalGraph
    (seeds.critical a) (paidCols).weak paidCols (seeds.critical_columns a) width alphaRatios pulseWidth αp (pull i) w.point cv cdor
  change actualFrame a i w=_ at frameId
  rw [frameId]
  exact oldCols

include hh in
/-- The actual funded terminal waveform on one room, with one shape witness and one
original material chosen before every observation point. The material fields are
transported along their equalities, and the history keeps its actual final debit. -/
theorem funded_applied_last_waveform_at_room (a : M) (center : Model) (start : Local) (j : ℕ)
    (order : j+1≤J) (L B₀ low : ℝ) (hL : 0<L) (hlow : 0<low)
    (column divided axes : ℝ≥0) (hist : HistoryPrices) (fees : FundedShapeCaps)
    (regular : ∀ s,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ s)) (ranged : ∀ s,range (χ s)⊆Icc 0 1)
    (outer : ∀ s,tsupport (d s)⊆interior {x | ds s x=1})
    (layer : ∀ s,tsupport (d s)⊆interior {x | χ s x=1} ∧ tsupport (χ s)⊆interior {x | ds s x=1})
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (smoothPre : ContMDiff IM 𝓘(ℝ,Target) ∞ pre)
    (smoothEnd : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (rateO : alphaRatios=(fun j => L*(width j:ℝ))) (rateP : αp=L*(pulseWidth:ℝ))
    (rateT : αt=L*(terminalWidth:ℝ)) (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ))
    (oneP : (pulseWidth:ℝ)≤1) (posCharge : 0 < charge) :
    let i := rooms.chart a
    let e := atlas.chart i
    let cd := (innerData).inChart e
    let cb := (paidCols).inChart e
    let Ω := roomAt a
    let K := coreAt a
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let axis := fun (r : Fin qFrame) x =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) r)).val
    let past := ordinaryPrefix (n:=n) cd cb (physicalGraph ∘ (e.symm : Model→M)) width alphaRatios bCount
    let post := pulseStep (n:=n) cd cb past pulseWidth αp
    FundedReferenceWindowAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
      (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) i center start j hist fees divided →
    PrefixChartReadings innerData paidCols physicalGraph e (U.patch i) J width pulseWidth alphaRatios αp L B₀ low column cap →
    (∀ r,ContDiffOn ℝ ∞ (post.read (axis r)) Ω ∧ WeightedJetBound J pulseWidth Ω (post.read (axis r)) axes) →
    (∀ r (S : Set Model),S⊆Ω → JetBudget J pulseWidth Ω S (fraction r ∘ (e.symm : Model→M)) 2) →
    let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
    let T0 := terminalFourierChartData (Th zeroTime) (pull i)
    let base := terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) (pull i)
    let Hc := terminalDebitChartData H₁ (pull i)
    let bg : Endpoint.TerminalBackground (Fin bCount) Model :=
      ⟨Hc.ordinaryWeight,Hc.pulseAmplitude,Hc.pulseEnergy,ratios,rp⟩
    let pref := historyDebit (n:=n) innerData paidCols physicalGraph width alphaRatios pulseWidth αp
    let lastD : Phase1.CovariantTwoTensorField n M := fun x =>
      ((table).install H₁).family A x - ∑ l ∈ Finset.range (bCount+1), pref l x
    let fullD := fun l : ℕ => if l=bCount+1 then lastD else pref l
    let fullSl := fun l : ℕ => if l=bCount+1 then αt else historySlope alphaRatios αp l
    let cost := fundedShapePrices fees hist j bCount qFrame B₀ low hlow column divided axes 2
    αt*(cost.firsts:ℝ) ≤ cost.elliptic/6 →
    ∃ H : ShapeInputs j K Ω (fun _=>charge) cost w (actualFrame a i w),
      ∃ S0 : FourPartEntryMaterial T0 base,
        S0.compact=K ∧ S0.openSet=Ω ∧ S0.initial=(fun _=>charge) ∧
        let S := Endpoint.terminalMaterialWithBackground S0 bg rt
        ∀ y ∈ V, ∃ app : Endpoint.AppliedLastWaveform (Donor:=Fin bCount) (Copy:=Fin 2)
          T0 (bg.install base rt) S hist cost j qFrame (bCount+1) strength A 0 cap (pulseWidth:ℝ)
          path fullD fullSl e center y terminalWidth,
          app.window=w ∧ app.frame=actualFrame a i w ∧ HEq app.shape H ∧
          ContDiffOn ℝ ∞ (terminalCarrierFrame app.window app.frame) app.window.domain ∧
          ContDiffOn ℝ ∞ (terminalHeldStrength app.frame app.window.C) app.window.domain ∧
          let buyCols := exists_funded_low_shape_columns (n:=n) (d:=criticalDim n) (p:=criticalDim n)
            (q:=qFrame) (Reg:=Register n)
            (Lab:=_root_.CriticalEmbedding.Endpoint.physicalTerminalLabels (Hdebit ε (fun _=>1) 1 1 1)) (Donor:=Fin bCount) (Copy:=Fin 2) cost
          ∀ (_one : 1≤j),τ*(2*(1+(2:ℝ))*(axes:ℝ))≤1 →
            αt≤buyCols.choose → αt*buyCols.choose_spec.2.choose≤1 →
            ∀ k : Fin qFrame,∀ z∈app.window.observations,
              ‖terminalCarrierColumn app.window app.frame k z‖≤2 ∧
              ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) z‖≤2 := by
  classical
  intro i e cd cb Ω K w₀ V w axis past post rec reads axisPrice cutPrice
  intro zeroTime T0 base Hc bg pref lastD fullD fullSl cost polar
  obtain ⟨H⟩ := funded_measured_shape_in_room
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
    (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
    a center start j order L B₀ low hL hlow column divided axes hist fees
    regular ranged outer layer solve smoothEnd rateO rateP rateT ratio oneP rec reads axisPrice cutPrice
  have sub : Ω ⊆ U.patch i := by
    intro x hx
    exact (rooms.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a/4 ≤ rooms.radius a by
        linarith [rooms.positive a]) hx))).1
  obtain ⟨oldReg,heldReg⟩ := funded_room_old_frame_strength_smooth
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (core:=core) (copies:=copies) (U:=U) (charge:=charge)
    (fund:=fund) (cap:=cap) (τ:=τ)
    a center start j cost regular H (cut_prefix_chart reads.after sub) (fun k => (axisPrice k).1)
  have carrierReg := CriticalEmbedding.Installation.TerminalSampledShape.native_terminal_carrier_frame_smooth
    H oldReg polar
  obtain ⟨S0,hK,hO,hI⟩ := funded_original_room_material
    (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (B:=B) (spray:=spray) (q:=q) (atlas:=atlas)
    (rawSmooth:=rawSmooth) (U:=U) (rooms:=rooms) (charge:=charge)
    a hn hz posCharge
  refine ⟨H,S0,hK,hO,hI,?_⟩
  intro S
  have align {K' Ω' : Set Model} {init' : Ev → ℝ}
      (hk : K'=K) (ho : Ω'=Ω) (hc : init'=(fun _=>charge)) :
      ∃ h : ShapeInputs j K' Ω' init' cost w (actualFrame a i w), HEq h H := by
    subst K'
    subst Ω'
    subst init'
    exact ⟨H,HEq.rfl⟩
  obtain ⟨HS,hSame⟩ := align (K':=S.compact) (Ω':=S.openSet) (init':=S.initial) hK hO hI
  have domain : V ⊆ w₀.domain := fun _ hy => sub (H.valid.material hy)
  have before : path (bCount+1)=pre := if_pos le_rfl
  have after : path (bCount+1+1)=Fout := if_neg (Nat.not_succ_le_self _)
  have slopeAt : fullSl (bCount+1)=w.μ := if_pos rfl
  have previous : (HS.previousWidth:ℝ)=(pulseWidth:ℝ) := by
    have sameRatio : (terminalWidth:ℝ)/(HS.previousWidth:ℝ) =
        (terminalWidth:ℝ)/(pulseWidth:ℝ) := HS.ratio.symm.trans ratio
    exact (mul_left_cancel₀ terminalWidth.property.ne'
      ((div_eq_div_iff HS.previousWidth.property.ne' pulseWidth.property.ne').mp sameRatio)).symm
  let TT := terminalFourierChartData (table) (pull i)
  let Qread := fun x : Model => terminalWeakReader (lastLift ((pull i) x))
  let axesRead := fun (r : Fin (bCount+1)) (x : Model) =>
    terminalNamedAxis (lastLift ((pull i) x)) r
  have geo : FourPartEntryWindow S j strength hist w A := {
    cosine := TT.cosAccel
    sine := TT.sinAccel
    frame := Qread
    axis := axesRead
    size := fun r => paidStrength r ∘ (pull i)
    receivingPhase := fun r => paidPhase r ∘ (pull i)
    energy := elected_chart_preserves_energy («D»:=«D») (seed:=seed) (spray:=spray)
      (q:=materialRawDecode q) (atlas:=atlas) i zeroTime time
    actual := rfl
    receivingSize := rfl
    receivingFirsts := rfl
    strength := rfl
    amplitude := rfl
    orthonormal := fun x _ => terminalNamedAxes_orthonormal (lastLift ((pull i) x))
      (fun r : ↥Hc.axes => r.val) Subtype.val_injective
    perpendicular := fun x _ r v => terminalWeak_named (lastLift ((pull i) x)) v r.val
    valid := original_window_lower_order HS.valid (Nat.le_succ j)
    covered := rec.2.1 }
  have posInputs : TerminalPositionInputs w j S.compact S.openSet S.initial :=
    TerminalPositionInputs.of_valid geo.valid
  have stageRead := funded_applied_last_waveform_stage_reading
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J)
    (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
    a center start j L B₀ low hlow column divided axes hist fees hn hz smoothPre smoothEnd rec H
  intro y hy
  have sample : terminalObservation w.center w.scale center terminalWidth y ∈ w.observations := by
    change terminalObservation center terminalWidth center terminalWidth y ∈ V
    simpa only [terminalObservation,sub_self,smul_zero,div_self terminalWidth.property.ne',
      one_smul,zero_add] using hy
  have anchored : Endpoint.TerminalWaveformAnchor w path fullSl (bCount+1) e 0 := by
    apply Endpoint.terminalWaveformAnchor_of_applied_position slopeAt y hy
    rw [before,after]
    have moved := rec.2.2.2.2.2.1 y (domain hy)
    rw [Pi.sub_apply] at moved
    exact eq_add_of_sub_eq' moved
  let app : Endpoint.AppliedLastWaveform (Donor:=Fin bCount) (Copy:=Fin 2)
      T0 (bg.install base rt) S hist cost j qFrame (bCount+1) strength A 0 cap (pulseWidth:ℝ)
      path fullD fullSl e center y terminalWidth := {
    window := w
    frame := actualFrame a i w
    geometry := geo
    position := posInputs
    shape := HS
    previousError := le_rfl
    previousWidth := previous
    finalWidth := rfl
    applied := stageRead
    sample := sample
    anchor := anchored }
  refine ⟨app,rfl,rfl,hSame,carrierReg,heldReg,?_⟩
  intro buyCols one limit amp readerPaid
  have old := funded_applied_last_waveform_old_columns
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (core:=core) (copies:=copies) (U:=U) (J:=J)
    (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
    a center start j order L B₀ low hlow column divided axes hist fees ratio H reads axisPrice cutPrice limit
  let FF := nativePosition (Fout ∘ (pull i)) center terminalWidth
  let off := (w₀.scale:ℝ)⁻¹ • (Fout-pre) ((pull i) center)
  have eqFF : EqOn FF (fun z => (w.old+w.Z) z-off) w.domain :=
    rec.2.2.2.2.2.2.1.mono domain
  have full := buyCols.choose_spec.2.choose_spec.2 one app.shape amp readerPaid old FF off eqFF
  exact fun k z hz => (full k z hz).2.2

#print axioms funded_applied_last_waveform_at_room

section ActualFullPolarModel

open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame

local notation "originalCarry" => realize_carries innerData columns initialRef width alphaRatios pulseWidth αp validCols doors (bCount+1)
local notation "originalSplit" => realizedTerminalSplit innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width alphaRatios pulseWidth αp doors
local notation "originalPulse" => fun x : M =>
  pulseK innerData columns prior (x,(pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x)

/-- The original-coordinate full model uses the same seed, installed
ordinary stages, incoming pulse, Fourier table and material parameter. -/
def nativeRoomOriginalModel (i : «ι») (a : M) (center : Model) : Model→Shape :=
  let inv := pull i
  let point := fun y : Model => center+(terminalWidth:ℝ) • y
  let frame := recipeTerminalFrame names innerData fraction inv point
    (fun y => recipeCarriedAxes initialRef (seeds.original a) (realSt (bCount+1)) originalCarry (inv (point y)))
    originalPulse
  let packet := fundedCarriedMainPacket (terminalFourierChartData table inv)
    (terminalDebitChartData H₁ inv) (fun v => originalSplit (inv v)) id
  fun y => terminalTensorStressRead material
    (frame.model strength point y+readTensor (frame.reader strength y)
      (packetAcceleration packet center terminalWidth y))

local notation "originalModel" i:arg a:arg center:arg =>
  nativeRoomOriginalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=terminalWidth) material i a center

include hh in
/-- The paid critical-coordinate model is exactly the original full model.
No restriction to the kernel, individual rows or a single base point is used. -/
theorem native_room_full_model (i : «ι») (a : M) (center : Model) (start : Local)
    (V K : Set Model) :
    let w := workingShapeWindow (funded i center start) V K
    terminalModelShape material w (actualFrame a i w)=originalModel i a center := by
  intro w
  have cost_eq : w.C=strength := rfl
  have center_eq : w.center=center := rfl
  have scale_eq : w.scale=terminalWidth := rfl
  have point_eq : w.point=(fun y : Model => center+(terminalWidth:ℝ) • y) := rfl
  have main_eq : w.main=fundedCarriedMainPacket (terminalFourierChartData table (pull i))
      (terminalDebitChartData H₁ (pull i))
      (fun v => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp (originalSplit ((pull i) v))) id := rfl
  have frame_eq := measured_polar_frame_eq «D» raw z m ρ θ ds χ ε strength weight weak fields
    u height s h₇ place.smooth hh place.immersive place.door rooms names seeds
    width alphaRatios pulseWidth αp doors a (pull i) w.point
  change (fun y => terminalTensorStressRead material
    ((actualFrame a i w).model w.C w.point y+
      readTensor ((actualFrame a i w).reader w.C y)
        (packetAcceleration w.main w.center w.scale y)))=originalModel i a center
  rw [frame_eq]
  simp only [cost_eq,center_eq,scale_eq,point_eq,main_eq]
  have exact_tensor := native_room_recipe_index (inventory_target_size «D»)
    names innerData fraction (pull i) (fun y : Model => center+(terminalWidth:ℝ) • y)
    (fun y => recipeCarriedAxes initialRef (seeds.original a) (realSt (bCount+1)) originalCarry
      ((pull i) (center+(terminalWidth:ℝ) • y)))
    originalPulse (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun v => originalSplit ((pull i) v)) strength center terminalWidth
  have exact_read := congrArg
    (fun F : Model→HeldShapeTensor n qFrame => fun y => terminalTensorStressRead material (F y)) exact_tensor
  simpa only [nativeRoomOriginalModel,inventoryGraphCoordinates_index «D» h₇,innerPulseRecipe] using exact_read

section GroupedRawMarkTest

local notation "GroupedRawChart" =>
  (Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ)

open CriticalEmbedding.SignedPencils.P03 in
theorem native_grouped_raw_mark_test :
    ∃ e : Parameter ≃L[ℝ] GroupedRawChart,
      (∀ (p : Parameter) (l : OldLine n),
        originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((sprayLabel n).symm l)) ∧
      (∀ (Good : GroupedRawChart → Prop) (r : ℝ),
        (∀ᵐ x : GroupedRawChart, x ∈ Metric.closedBall (0 : GroupedRawChart) r → Good x) →
        ∀ᵐ p : Parameter, e p ∈ Metric.closedBall (0 : GroupedRawChart) r → Good (e p)) ∧
      ∀ (r : ℝ), 0 < r → ∀ U : Set Parameter, IsOpen U → (0 : Parameter) ∈ U →
        ∃ W : Set Parameter, IsOpen W ∧ (0 : Parameter) ∈ W ∧
          ∀ p ∈ W, p ∈ U ∧ e p ∈ Metric.ball (0 : GroupedRawChart) r := by
  classical
  let re := (LinearEquiv.piCongrLeft' ℝ
    (fun _ : Fin (4*n) => FourEnergy →L[ℝ] Amb) (sprayLabel n)).toContinuousLinearEquiv
  let d := materialRawDecode (n:=n)
  let g := originalSprayRawDecode (OldLine n) (2*n-1)
  let e : Parameter ≃L[ℝ] GroupedRawChart := (d.trans re).trans g.symm
  refine ⟨e, ?_, ?_, ?_⟩
  · intro p l
    calc
      g (e p) l = (re (d p)) l := congrFun (g.apply_symm_apply (re (d p))) l
      _ = d p ((sprayLabel n).symm l) := rfl
  · intro Good r hGood
    letI : Measure.IsAddHaarMeasure ((volume : Measure Parameter).map e) :=
      e.isAddHaarMeasure_map _
    have nonsing : QuasiMeasurePreserving e
        (volume : Measure Parameter) (volume : Measure GroupedRawChart) :=
      ⟨e.continuous.measurable, Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
    exact nonsing.ae hGood
  · intro r hr U hU h0
    refine ⟨U ∩ e ⁻¹' Metric.ball (0 : GroupedRawChart) r, hU.inter (Metric.isOpen_ball.preimage e.continuous),
      ⟨h0, ?_⟩, fun _ hp => hp⟩
    change e (0 : Parameter) ∈ Metric.ball (0 : GroupedRawChart) r
    rw [map_zero]
    exact Metric.mem_ball_self hr

#print axioms native_grouped_raw_mark_test

end GroupedRawMarkTest

/-- A smooth pulse map fixes a neighborhood of the closed physical interval. -/
theorem grouped_smooth_pulse_clock {lo hi : ℝ} (hband : lo ≤ hi)
    (J : Set ℝ) (openJ : IsOpen J) (band : Set.Icc lo hi ⊆ J) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ J) ∧
      ∃ I : Set ℝ, IsOpen I ∧ Set.Icc lo hi ⊆ I ∧ Set.EqOn θ id I := by
  obtain ⟨d, hd, inside⟩ :=
    (show IsCompact (Set.Icc lo hi) from isCompact_Icc).exists_cthickening_subset_open openJ band
  let c : ℝ := (lo+hi)/2
  let w : ℝ := (hi-lo)/2
  have hw : 0 ≤ w := by change 0 ≤ (hi-lo)/2; linarith only [hband]
  let b : ContDiffBump c :=
    ⟨w+d/3, w+2*d/3, by linarith only [hw,hd], by linarith only [hd]⟩
  let θ : ℝ → ℝ := fun t => c+b t*(t-c)
  have smooth : ContDiff ℝ ∞ θ :=
    contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have bound (t : ℝ) : |θ t-c| ≤ w+2*d/3 := by
    by_cases h : dist t c < b.rOut
    · have h' : |t-c| ≤ w+2*d/3 := by
        change |t-c| ≤ b.rOut
        simpa only [Real.dist_eq] using h.le
      have eq : θ t-c = b t*(t-c) := by change c+b t*(t-c)-c = _; ring
      rw [eq, abs_mul, abs_of_nonneg (b.nonneg' t)]
      calc
        b t * |t-c| ≤ 1 * |t-c| := mul_le_mul_of_nonneg_right b.le_one (abs_nonneg _)
        _ ≤ w+2*d/3 := by simpa only [one_mul] using h'
    · have z := b.zero_of_le_dist (le_of_not_gt h)
      change |c+b t*(t-c)-c| ≤ w+2*d/3
      simp only [z,zero_mul,add_zero,sub_self,abs_zero]
      linarith only [hw,hd]
  have into (t : ℝ) : θ t ∈ J := by
    apply inside
    obtain ⟨low,high⟩ := abs_le.mp (bound t)
    change -((hi-lo)/2+2*d/3) ≤ θ t-(lo+hi)/2 at low
    change θ t-(lo+hi)/2 ≤ (hi-lo)/2+2*d/3 at high
    by_cases left : θ t < lo
    · apply Metric.mem_cthickening_of_dist_le (θ t) lo d (Set.Icc lo hi) ⟨le_rfl,hband⟩
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr left.le)]
      linarith only [low,hd]
    by_cases right : hi < θ t
    · apply Metric.mem_cthickening_of_dist_le (θ t) hi d (Set.Icc lo hi) ⟨hband,le_rfl⟩
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr right.le)]
      linarith only [high,hd]
    · exact Metric.mem_cthickening_of_dist_le (θ t) (θ t) d (Set.Icc lo hi)
        ⟨le_of_not_gt left,le_of_not_gt right⟩ (by simpa only [dist_self] using hd.le)
  refine ⟨θ,smooth,into,Metric.ball c b.rIn,Metric.isOpen_ball,?_,?_⟩
  · intro t ht
    change dist t c < w+d/3
    rw [Real.dist_eq,abs_lt]
    change -((hi-lo)/2+d/3) < t-(lo+hi)/2 ∧ t-(lo+hi)/2 < (hi-lo)/2+d/3
    constructor <;> linarith only [ht.1,ht.2,hd]
  · intro t ht
    have one : b t = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
    change c+b t*(t-c) = t
    rw [one,one_mul]
    abel

#print axioms grouped_smooth_pulse_clock

/-- Extend the selected field while preserving a neighborhood of its physical pulses. -/
theorem funded_global_pulse_material (B₀ : M × ℝ → Arr) {V : Set (M × ℝ)}
    (opened : IsOpen V) (slab : (Set.univ : Set M) ×ˢ Set.Icc lowerₚ upperₚ ⊆ V)
    (smoothB : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₀ V)
    (normal : ∀ y∈V, ∀ l, (∀ v,energyColumnOperator (B₀ y l) v ∈ Nrm y.1) ∧ ‖B₀ y l‖=1) :
    ∃ (Bg : M × ℝ → Arr) (J : Set ℝ), IsOpen J ∧ Set.Icc lowerₚ upperₚ ⊆ J ∧
      Set.EqOn Bg B₀ ((Set.univ : Set M) ×ˢ J) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
      let A := fun (l : OldLine n) (y : M × ℝ) => energyColumnOperator (Bg y l)
      (∀ l,ContMDiff IS 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A l)) ∧
      (∀ y l v,A l y v ∈ Nrm y.1) ∧
      (∀ y l,seedColumnEnergy (A l y)=(1:ℝ)^2) ∧
      (∀ q y l v,referenceNormalSprayGlobalFamily (I:=IM) f (Prod.fst : M × ℝ → M)
        radius₁ radius₁ A q y l v ∈ Nrm y.1) := by
  obtain ⟨U,J,_,openJ,allU,band,tube⟩ :=
    generalized_tube_lemma (show IsCompact (Set.univ : Set M) from isCompact_univ)
      (show IsCompact (Set.Icc lowerₚ upperₚ) from isCompact_Icc) opened slab
  obtain ⟨clock,clockReg,into,O,openO,bandO,idO⟩ :=
    grouped_smooth_pulse_clock orderₚ J openJ band
  let φ : M × ℝ → M × ℝ := fun y => (y.1,clock y.2)
  have hφ : ContMDiff IS IS ∞ φ :=
    contMDiff_fst.prodMk (clockReg.contMDiff.comp contMDiff_snd)
  have inV (y : M × ℝ) : φ y ∈ V := tube ⟨allU (Set.mem_univ y.1),into y.2⟩
  let Bg : M × ℝ → Arr := B₀ ∘ φ
  have regB : ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg := smoothB.comp_contMDiff hφ inV
  have sameB : Set.EqOn Bg B₀ ((Set.univ : Set M) ×ˢ O) := by
    rintro ⟨x,t⟩ ht
    change B₀ (x,clock t) = B₀ (x,t)
    rw [show clock t = t from idO ht.2]
  let A := fun (l : OldLine n) (y : M × ℝ) => energyColumnOperator (Bg y l)
  have hA (l : OldLine n) : ContMDiff IS 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A l) :=
    energyColumnOperator.contDiff.contMDiff.comp ((contMDiff_pi_module_iff.mp regB) l)
  have hn (y : M × ℝ) (l : OldLine n) (v : FourEnergy) : A l y v ∈ Nrm y.1 :=
    (normal (φ y) (inV y) l).1 v
  have he (y : M × ℝ) (l : OldLine n) : seedColumnEnergy (A l y)=(1:ℝ)^2 := by
    have eq := energyColumn_norm_sq ((A l y).toLinearMap)
    change ‖columnCoordinates (A l y)‖^2=seedColumnEnergy (A l y) at eq
    rw [show columnCoordinates (A l y)=B₀ (φ y) l from coordinates_operator _,
      (normal (φ y) (inV y) l).2] at eq
    exact eq.symm
  refine ⟨Bg,O,openO,bandO,sameB,regB,hA,hn,he,?_⟩
  intro q y l v
  have value : referenceNormalSprayGlobalFamily (I:=IM) f (Prod.fst : M × ℝ → M)
      radius₁ radius₁ A q y l v =
      referenceNormalSphereSpray (I:=IM) f (Prod.fst : M × ℝ → M)
        (radius₁ l) (radius₁ l) (A l) (q l) 1 y v := by
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) v
  rw [value]
  exact referenceNormalSphereSpray_normal (I:=IM) f (Prod.fst : M × ℝ → M)
    (radius₁ l) (radius₁ l) (A l) (q l) 1 y (hn y l) v

#print axioms funded_global_pulse_material

/-- Read the same complete material column after reindexing its raw parameters. -/
theorem native_room_reindexed_spray_column
    (Bg : M × ℝ → Arr)
    (sameB : Set.EqOn Bg B ((Set.univ : Set M) ×ˢ Set.Icc lowerₚ upperₚ))
    (p : PaidMark n M lowerₚ upperₚ) (l : OldLine n) :
    let rd := materialRawDecode (n:=n) q
    let pt : M × ℝ := (p.1,(p.2.2:ℝ))
    let tm := fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 p.2.2
    let col := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray rd tm l p.1
    (Nrm p.1).subtypeL.comp col = referenceNormalSprayGlobalFamily (I:=IM) f
      (Prod.fst : M × ℝ → M) radius₁ (fun _ _ => (1:ℝ))
      (fun j s => energyColumnOperator (Bg s j)) (fun j => rd ((sprayLabel n).symm j)) pt l := by
  intro rd pt tm col
  have baseAt : Bg (p.1,(p.2.2:ℝ))=B (p.1,(p.2.2:ℝ)) := sameB ⟨Set.mem_univ _,p.2.2.property⟩
  have slowAt : spraySlow orderₚ (p.1,tm p.1)=(p.1,p.2.2) :=
    Prod.ext rfl (sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 p.2.2)
  have back := materialSpray_pullback (f:=f) orderₚ radius₁ B rd (p.1,tm p.1) ((sprayLabel n).symm l)
  rw [slowAt] at back
  have read : materialSpray (f:=f) radius₁ B rd (p.1,p.2.2) ((sprayLabel n).symm l) =
      referenceNormalSprayGlobalFamily (I:=IM) f (Prod.fst : M × ℝ → M) radius₁
        (fun _ _ => (1:ℝ)) (fun j s => energyColumnOperator (Bg s j))
        (fun j => rd ((sprayLabel n).symm j)) pt l := by
    simp only [pt,materialSpray,referenceNormalSprayGlobalFamily,referenceNormalSphereSpray,
      referenceNormalSphereTangent,supportedCoefficientTangent,(sprayLabel n).apply_symm_apply,baseAt]
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun K : FourEnergy →L[ℝ] Amb => K v) (back.symm.trans read)

#print axioms native_room_reindexed_spray_column

include spray in
/-- The original sphere field itself supplies the zero-parameter election seed. -/
theorem native_zero_slice_supplies_grouped_seed
    (p : PaidMark n M lowerₚ upperₚ) :
    let A := fun l : OldLine n => energyColumnOperator (B (p.1,(p.2.2:ℝ)) l)
    ∃ hB : ∀ l v, A l v ∈ Nrm p.1,
      (∀ l, 3 ≤ Module.finrank ℝ (((A l).codRestrict _ (hB l)).toLinearMap.range)) ∧
      Function.Surjective ((originalFourierResidual «D» raw z sf ds p.1
        (fun l => ((A l).codRestrict _ (hB l)).toLinearMap) p.2.1).domRestrict
          (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p).ker) := by
  rcases p with ⟨x,angles,pul⟩
  intro A
  let tm := fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 pul
  let ys : M × Time := (x,tm x)
  let v : (M × Time) × Torus (n/20) := (ys,angles)
  let Ek := fun l : OldLine n => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
    orderₚ radius₁ B spray (0:Raw) tm l x
  obtain ⟨_,zeroAt,_,rad,hRad,good⟩ := spray.choose_spec
  have at0 := good (0:Raw) (by simpa only [Metric.mem_ball,dist_self] using hRad) v
  have rawRead (l : OldLine n) : (Nrm x).subtypeL.comp (Ek l) = A l := by
    apply ContinuousLinearMap.ext
    intro u
    have z0 := congrArg (fun K : FourEnergy →L[ℝ] Amb => K u) (zeroAt ys ((sprayLabel n).symm l))
    have lhsEq : ((Nrm x).subtypeL.comp (Ek l)) u =
        referenceNormalSprayGlobalFamily f Prod.fst (fun _ _ => 1) (fun _ _ => 1)
          (fun i y => energyColumnOperator (B (y.1, (sprayPulse lowerₚ upperₚ orderₚ y.2 : ℝ)) ((sprayLabel n) i))) 0
          ys ((sprayLabel n).symm l) u := rfl
    have h1 : energyColumnOperator (B (x, (sprayPulse lowerₚ upperₚ orderₚ (tm x) : ℝ)) ((sprayLabel n) ((sprayLabel n).symm l))) u =
        energyColumnOperator (B (x, (sprayPulse lowerₚ upperₚ orderₚ (tm x) : ℝ)) l) u :=
      congrArg (fun l' : OldLine n => energyColumnOperator (B (x, (sprayPulse lowerₚ upperₚ orderₚ (tm x) : ℝ)) l') u)
        ((sprayLabel n).apply_symm_apply l)
    have h2 : energyColumnOperator (B (x, (sprayPulse lowerₚ upperₚ orderₚ (tm x) : ℝ)) l) u = A l u :=
      congrArg (fun p : Icc lowerₚ upperₚ => energyColumnOperator (B (x, (p : ℝ)) l) u)
        (sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 pul)
    exact lhsEq.trans (z0.trans (h1.trans h2))
  have hn (l : OldLine n) (u : FourEnergy) : A l u ∈ Nrm x := by
    rw [←rawRead l]
    exact (Ek l u).property
  have colEq (l : OldLine n) : (A l).codRestrict (Nrm x) (hn l) = Ek l := by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    exact (congrArg (fun K : FourEnergy→L[ℝ]Amb => K u) (rawRead l)).symm
  refine ⟨hn,?_,?_⟩
  · intro l
    rw [colEq l]
    exact at0.1 ((sprayLabel n).symm l)
  · have pm : sprayMark orderₚ v = ((x,angles,pul) : PaidMark n M lowerₚ upperₚ) :=
      Prod.ext rfl (Prod.ext rfl (sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 pul))
    have cm : Function.Surjective (materialCompression «D» raw z m ρ sf θ d ds ε δ C code
        (f:=f) radius₁ B (0:Raw) (x,angles,pul)) := by
      rw [←pm]
      change Function.Surjective (SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f
        (fun l => columnCoordinates (materialSpray (f:=f) radius₁ B (0:Raw)
          (spraySlow orderₚ v.1) ((sprayLabel n).symm l))) (sprayMark orderₚ v))
      simpa only [materialSpray_pullback] using at0.2.1
    simp only [colEq]
    have ident := electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 radius₁ B spray (0:Raw) (fun _ : M => pul) x angles
    change Function.Surjective ((originalFourierResidual «D» raw z sf ds x
      (fun l => (Ek l).toLinearMap) angles).domRestrict
        (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (x,angles,pul)).ker)
    rw [ident]
    exact cm

#print axioms native_zero_slice_supplies_grouped_seed

include spray in
/-- Extend the selected physical field while retaining its rank and original held kernel. -/
theorem exists_global_physical_pulse_model {V : Set (M × ℝ)}
    (opened : IsOpen V) (slab : (Set.univ : Set M) ×ˢ Set.Icc lowerₚ upperₚ ⊆ V)
    (smoothB : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V)
    (normal : ∀ y∈V, ∀ l, (∀ v,energyColumnOperator (B y l) v ∈ Nrm y.1) ∧ ‖B y l‖=1) :
    ∃ (Bg : M × ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Set.Icc lowerₚ upperₚ ⊆ O ∧
      Set.EqOn Bg B ((Set.univ : Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
      (∀ y l,‖Bg y l‖=1) ∧
      let A := fun (l : OldLine n) (y : M × ℝ) => energyColumnOperator (Bg y l)
      ∃ hnA : ∀ y l v,A l y v ∈ Nrm y.1,
        (∀ l,ContMDiff IS 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A l)) ∧
        (∀ y l,(∑ k : Fin 4, ‖A l y (EuclideanSpace.single k 1)‖^2)=(1:ℝ)^2) ∧
        (∀ q y l v,referenceNormalSprayGlobalFamily (I:=IM) f (Prod.fst : M × ℝ → M)
          radius₁ radius₁ A q y l v ∈ Nrm y.1) ∧
        (∀ y : M × ℝ,y.2∈Set.Icc lowerₚ upperₚ → ∀ l,
          3≤Module.finrank ℝ (((A l y).codRestrict (Nrm y.1) (hnA y l)).toLinearMap.range)) ∧
        ∀ p : PaidMark n M lowerₚ upperₚ,
          let y : M × ℝ := (p.1,(p.2.2:ℝ))
          Function.Surjective ((originalFourierResidual «D» raw z sf ds p.1
            (fun l => ((A l y).codRestrict (Nrm p.1) (hnA y l)).toLinearMap) p.2.1).domRestrict
              (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p).ker) := by
  obtain ⟨Bg,O,hO,bandO,agree,regB,hA,hnA,he,hΩ⟩ :=
    funded_global_pulse_material (f:=f) B opened slab smoothB normal
  let A := fun (l : OldLine n) (y : M × ℝ) => energyColumnOperator (Bg y l)
  have unitRaw (y : M × ℝ) (l : OldLine n) : ‖Bg y l‖=1 := by
    have eq := energyColumn_norm_sq ((A l y).toLinearMap)
    change ‖columnCoordinates (A l y)‖^2=seedColumnEnergy (A l y) at eq
    rw [show columnCoordinates (A l y)=Bg y l from coordinates_operator _,he y l] at eq
    exact (Real.sqrt_sq (norm_nonneg (Bg y l))).symm.trans
      ((congrArg Real.sqrt eq).trans (Real.sqrt_sq (by norm_num : (0:ℝ)≤1)))
  have atMark (p : PaidMark n M lowerₚ upperₚ) :
      let Z := fun l : OldLine n => energyColumnOperator (Bg (p.1,(p.2.2:ℝ)) l)
      ∃ hZ : ∀ l v,Z l v ∈ Nrm p.1,
        (∀ l,3≤Module.finrank ℝ (((Z l).codRestrict _ (hZ l)).toLinearMap.range)) ∧
        Function.Surjective ((originalFourierResidual «D» raw z sf ds p.1
          (fun l => ((Z l).codRestrict _ (hZ l)).toLinearMap) p.2.1).domRestrict
            (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p).ker) := by
    have hpoint : Bg (p.1,(p.2.2:ℝ))=B (p.1,(p.2.2:ℝ)) :=
      agree ⟨Set.mem_univ p.1,bandO p.2.2.property⟩
    rw [hpoint]
    exact native_zero_slice_supplies_grouped_seed (spray:=spray) p
  refine ⟨Bg,O,hO,bandO,agree,regB,unitRaw,hnA,hA,he,hΩ,?_,?_⟩
  · intro y hy l
    let p : PaidMark n M lowerₚ upperₚ := (y.1,(0:Torus (n/20)),⟨y.2,hy⟩)
    obtain ⟨_,rank,_⟩ := atMark p
    exact rank l
  · intro p
    obtain ⟨_,_,onto⟩ := atMark p
    exact onto

#print axioms exists_global_physical_pulse_model

def native_room_marked_operator
    (mk : PaidMark n M lowerₚ upperₚ)
    (ord : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (bas : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm mk.1)
    {c : M} (hx : mk.1 ∈ (extChartAt IM c).source) : Shape :=
  let heldRows := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mk
  let col := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
    (materialRawDecode q) (fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 mk.2.2)
  let weakRows := originalFourierResidual «D» raw z sf ds mk.1
    (fun l => (col l mk.1).toLinearMap) mk.2.1
  (EuclideanSpace.equiv (Fin qFrame) ℝ).symm.toContinuousLinearMap.comp
    (((completePacketOperator ord bas heldRows weakRows).comp
      (originalChartTensorEquiv material hx).symm.toLinearMap).toContinuousLinearMap)

local notation "fullMarkRead" mk:arg ord:arg bas:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B) (spray:=spray) (q:=q) material mk ord bas hx

include hh b rawSmooth in
/-- The full model is read at its actual physical mark. An output isometry
changes only its complete order and normal basis, for every stress input. -/
theorem native_funded_model_on_material_mark
    (a c : M) (center : Model) (start : Local)
    (invEq : (pull (rooms.chart a)) = ((extChartAt IM c).symm : Model→M))
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (hs : 1 ≤ strength)
    (ranged : ∀ h,Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h,tsupport (d h) ⊆ interior {x | χ h x=1}) :
    let i := rooms.chart a
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    ∀ y (hy : w.point y ∈ (extChartAt IM c).target),
      let x := (extChartAt IM c).symm (w.point y)
      let hx := (extChartAt IM c).map_target hy
      let mk : PaidMark n M lowerₚ upperₚ := (x,
        physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) terminalWidth x,speed x)
      let actual := terminalModelShape material w (actualFrame a i w) y
      actual = fullMarkRead mk names (seeds.basis a x) hx ∧
      ∀ (ord : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
        (bas : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
        ∃ Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
          Uout.toContinuousLinearEquiv.toContinuousLinearMap.comp actual = fullMarkRead mk ord bas hx ∧
          Uout=CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
            names ord (Nrm x) (seeds.basis a x) bas := by
  intro i w₀ V w y hy x hx mk actual
  have exactModel := native_room_full_model (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place)
    (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) material i a center start V V
  have packetStressValues := elected_packet_tensor_original
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth)
    (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door)
    (weak:=weak) (fields:=fields) (radii:=width) (slopes:=alphaRatios) (rp:=pulseWidth) (up:=αp)
    (gap:=doors) (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
    (same:=seeds.original_columns a) (horizontal:=seeds.horizontal_read a)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (rotation:=materialRawDecode q)
    (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    material rawSmooth solved.2.1 hs ranged marked b c center terminalWidth y hy
  have firstRead : actual = fullMarkRead mk names (seeds.basis a x) hx := by
    dsimp only [actual]
    rw [exactModel]
    have hInv : (originalModel i a center) y =
        (let inv := ((extChartAt IM c).symm : Model → M)
         let point := fun y : Model => center+(terminalWidth:ℝ) • y
         let frame := recipeTerminalFrame names innerData fraction inv point
           (fun y => recipeCarriedAxes initialRef (seeds.original a) (realSt (bCount+1)) originalCarry (inv (point y)))
           originalPulse
         let packet := fundedCarriedMainPacket (terminalFourierChartData table inv)
           (terminalDebitChartData H₁ inv) (fun v => originalSplit (inv v)) id
         terminalTensorStressRead material
           (frame.model strength point y+readTensor (frame.reader strength y)
             (packetAcceleration packet center terminalWidth y))) :=
      congrArg (fun (inv : Model → M) =>
        let point := fun y : Model => center+(terminalWidth:ℝ) • y
        let frame := recipeTerminalFrame names innerData fraction inv point
          (fun y => recipeCarriedAxes initialRef (seeds.original a) (realSt (bCount+1)) originalCarry (inv (point y)))
          originalPulse
        let packet := fundedCarriedMainPacket (terminalFourierChartData table inv)
          (terminalDebitChartData H₁ inv) (fun v => originalSplit (inv v)) id
        terminalTensorStressRead material
          (frame.model strength point y+readTensor (frame.reader strength y)
            (packetAcceleration packet center terminalWidth y))) invEq
    rw [hInv]
    apply ContinuousLinearMap.ext
    intro σ₀
    apply (EuclideanSpace.equiv (Fin qFrame) ℝ).injective
    funext k
    exact packetStressValues σ₀ k
  refine ⟨firstRead,?_⟩
  intro ord bas
  obtain ⟨Uout,hU,hName⟩ := CriticalEmbedding.Installation.TerminalSampledShape.native_complete_packet_output_isometry
    (V:=Old x) names ord (Nrm x) (seeds.basis a x) bas
  refine ⟨Uout,?_,hName⟩
  rw [firstRead]
  apply ContinuousLinearMap.ext
  intro σ₀
  dsimp only [native_room_marked_operator,ContinuousLinearMap.comp_apply]
  exact hU _ _ ((originalChartTensorEquiv material hx).symm σ₀)

#print axioms native_room_recipe_index
#print axioms native_room_full_model
#print axioms native_funded_model_on_material_mark


end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
