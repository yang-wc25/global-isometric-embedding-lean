import CriticalEmbedding.Coefficients.Shape.InitialRooms
import CriticalEmbedding.Coefficients.Shape.CutoffStress

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances
open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] shapeMeasuredRelClosed
attribute [local instance] shapeMeasuredSqNorm
attribute [local instance] shapeMeasuredCompactAngle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
attribute [local instance] shapeMeasuredOldNorm
attribute [local instance] shapeMeasuredOldSpace
attribute [local instance] shapeMeasuredOldFinite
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
local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (smoothedRawDecode (n := n) q) pulse
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)
local notation "innerDebitₚ" => Hdebit ε ratios rp rt strength
local notation "referenceGraphMapₚ" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)
local notation "innerData" => smoothedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialGraphₚ" => referenceGraph u physicalHeight s
local notation "historyColumnsₚ" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "historyValidₚ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
local notation "historyRatesₚ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "historyStageₚ" => realize (n := n) innerData historyColumnsₚ initialGraphₚ width historyRatesₚ pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "historyCarryₚ" => realize_carries innerData historyColumnsₚ initialGraphₚ width historyRatesₚ pulseWidth αp historyValidₚ doors bCount
local notation "historyPriorₚ" => historyStageₚ bCount
local notation "pulseSpeedₚ" => incomingPulseMark innerData historyColumnsₚ initialGraphₚ historyPriorₚ historyValidₚ historyCarryₚ pulseWidth
local notation "pulseTimeₚ" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (pulseSpeedₚ x))
local notation "pulseTableₚ" => Th pulseTimeₚ
local notation "paidColumnsₚ" => criticalHistoryColumns «D» h₇ historyColumnsₚ
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width historyRatesₚ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)
local notation "copyWeightsₚ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (pulseSpeedₚ x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» innerDebitₚ z m raw rawSmooth ε copyWeightsₚ
  pulseTableₚ lastLift paidPhase paidStrength
open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "preterminalMapₚ" => historyMap (n := n) innerData paidColumnsₚ referenceGraphMapₚ width historyRatesₚ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap pulseTableₚ innerDebitₚ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice preterminalMapₚ terminalWidth αt strength
attribute [local instance] shapeMeasuredNormalComplete
variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels innerDebitₚ
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation:max "pull" i:arg => smoothedChartPull atlas i
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» innerDebitₚ z m raw ε copyWeightsₚ
  (pull i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData pulseTableₚ (pull i)) (terminalDebitChartData innerDebitₚ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (preterminalMapₚ ∘ (pull i)) (startAt i win fund rad))
open Installation.PolarGap Installation.FiniteStageMetricBudget Installation.PulseStageMetricBudget
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable (J : ℕ) (charge fund cap τ : ℝ)
local notation:max "prepared" i:arg y:arg start:arg => smoothedAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation:max "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)
open SignedPencils.P04 Installation.TerminalShapeBudget GlobalEmbedding.NormalPolar
local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation:max "roomAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation:max "coreAt" a:arg => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation:max "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "donorFractionₚ" => (fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation:max "actualFrame" a:arg i:arg pointFn:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width historyRatesₚ pulseWidth αp doors a (pull i) pointFn
local notation "critValid" => Iff.mpr (critical_history_valid «D» h₇ innerData historyColumnsₚ u height s) historyValidₚ
local notation "critDoors" => Iff.mpr (critical_history_doors «D» h₇ innerData historyColumnsₚ u height s width historyRatesₚ pulseWidth αp) doors
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open CategoryTheory MeasureTheory Correction.Phase1 GlobalEmbedding.Offline
open scoped MeasureTheory
attribute [local instance] NewBatch05.realAngleChartedSpace
attribute [local instance] shapeMeasuredSprayTorusChart
local notation "Label" => Fin (4*n)
local notation "IS" => (IM).prod 𝓘(ℝ,ℝ)
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (smoothedRawDecode (n := n) q) y i
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame
variable (blocks : PhysicalTransferBlocks atlas)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
section OriginalFrozenTarget
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  (tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation:max "originalModel₀" e:arg i:arg a:arg center:arg =>
  originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=e) tensor i a center
local notation:max "originalFast₀" e:arg basis₀:arg c:arg a:arg center:arg y:arg =>
  originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=e) tensor basis₀ c a center y
local notation:max "smoothed₀" e:arg a:arg centers:arg start:arg small:arg stage:arg state:arg =>
  originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor blocks a centers start small stage state
local notation:max "shapeAt₀" e:arg a:arg centers:arg start:arg small:arg stage:arg state:arg radius:arg =>
  OriginalSmoothedShapeAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor blocks a centers start small stage state radius
section OriginalReferenceSampling
open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise
local notation "ObsHost" => HeldChartMark Model (n/20) × Fibre
local notation "ObsRaw" => (CriticalEmbedding.E («D».beforePulse+1) × Amb)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation:max "unitShell" b₀:arg c:arg k:arg =>
  nominalUnitChartCore (f := f) b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) c tensor g k
local notation:max "nominalShape" b₀:arg c:arg =>
  nominalPacketShape b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor
local notation:max "nominalJet" b₀:arg c:arg =>
  nominalPacketDerivative b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor
local notation:max "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation:max "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x
local notation:max "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation:max "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (smoothedRawDecode (n:=n) q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,pulseSpeedₚ x)
local notation:max "materialBody" chart:arg i:arg => originalCutoffBody atlas chart i
local notation:max "roomShell" basis₀:arg chart:arg i:arg => unitShell basis₀ (chart i) (materialBody chart i)
local notation:max "outputRoom" basis₀:arg chart:arg i:arg =>
  ReferenceOutputRoom f (roomShell basis₀ chart i) (fun w : ObsHost => (extChartAt IM (chart i)).symm w.1.1) names
local notation:max "trueNodes" b₀:arg metric₀:arg coordinates:arg chart₀:arg sourceLaw:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg row₀:arg jet₀:arg =>
  OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coordinates chart₀
    sourceLaw supp₀ r₀ i₀ x₀ hx₀ row₀ jet₀
section MeasuredNormalMean
open CriticalEmbedding.Endpoint
local notation:max "meanRooms" b₀:arg metric₀:arg coords₀:arg chart₀:arg law₀:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg chartN:arg y₀:arg =>
  OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coords₀ chart₀
    law₀ supp₀ r₀ i₀ x₀ hx₀ chartN y₀
section FundedMeanColumns
open Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
local notation:max "pencilShellAt" idx:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "pencilShell" => pencilShellAt i
variable (law : (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))
  {Fₙ : M → (CriticalEmbedding.E (criticalDim n))} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))
section FirstAnchoredMenu
variable {names U j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  {y:(CriticalEmbedding.E n)} {x:M} (hx:x∈(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)).source)
  (stamp:HeldChartMark (CriticalEmbedding.E n) (n/20)) (kernel:Set ((VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)) x))
  (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ](normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f) u)
local notation:max "anchorFam" l₁:arg => anchors.family _ _ (Sigma.fst l₁)
local notation:max "anchorHost" l₁:arg => (l₁.1.val.core ×ˢ orthogonalOutputActions ObsOut)
local notation:max "unitOn" v₁:arg => stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v₁)
  ((originalChartTensorEquiv j₀ hx).symm v₁)=1
local notation:max "validLabel" l₁:arg v₁:arg => anchors.Hit l₁ N y x hx stamp kernel frames v₁
local notation "earlyLabel" => anchors.Label i true
local notation:max "fixedMark" l₁:arg => (anchors.frozen l₁).haarMark (registry:=book) (N:=N)
local notation:max "fixedSheet" l₁:arg => (anchors.frozen l₁).haarSheet (registry:=book)
local notation:max "fixedArity" l₁:arg => (anchors.frozen l₁).haarArity (registry:=book)

include hh rawSmooth in
/-- Every angular sample of an active fixed cell retains positive energy in the
original two physical vectors. The weak covector is tested at the registered
live action, while the section point and its right vectors stay at the fixed
anchor. Both angular displacements and coefficients belong to that cell. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_pair_at_scales
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    {issuedScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P issuedScale)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    {n₁ p₁:ℕ} (F₀:OldFrame n₁ p₁ qFrame)
    (spare:∀ k:Rnormal,F₀.kind (names.symm (.inr (.inr k)))≠.ordinary)
    (phys:∀ v:ObsOut,‖terminalNonordinaryProjection F₀ v‖≤‖N.frame y v‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    ∀ amp∈Icc 0 r,∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAtScale book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) amp (r^2) := by
  intro amp ampRange j
  obtain ⟨v,_,_,live₀,member₀,physical₀,_⟩:=
    (menu.selected (menu.index j).val).mp (menu.index j).property
  let z₀:=live₀
  have member:=member₀
  have physical:=physical₀
  let l := (menu.index j).val
  let A := anchors.family i true l.1
  let live := anchors.matched l z₀ member
  let fixed := anchors.frozen l
  let stem := (fixed.mark,fixed.action)
  have move : _root_.Dist.dist stem (live.mark,live.action)≤δ₁ :=
    (A.stem_near l.2 z₀ member).le.trans (by linarith only [δpos])
  have real := OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth live v physical
  have «near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)≤δ₁ := by
    rw [real]
    exact close
  let T:=book.template i true l.1
  let sample:=(stem,(N.row y,fderiv ℝ N.row y))
  let cell:=T.cell (A.index l.2)
  let src:=T.source (A.index l.2).val
  have both := (measuredPairDistance (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)).mp «near»
  have hc:‖N.row y-(live.nominalJetPair book).1‖≤r := both.1.trans δsmall
  have hd':‖fderiv ℝ N.row y-(live.nominalJetPair book).2‖≤r := both.2.trans δsmall
  have rp:0<r:=T.positive
  intro t ht
  let pt:=(sample,cell.sectionPoint sample+amp • t)
  let cov:=metricRowCoefficient met (N.row y)
    (mixedStressCovector j₀ (src.chart (1,cell.angle pt)) (cell.right pt 0))
  have weak:=strong i true l.1 (A.index l.2) z₀ (A.inside l.2 member) stem
    (move.trans δsmall) (N.row y) hc (fderiv ℝ N.row y) hd' amp ampRange.1 ampRange.2 t ht
    z₀.val (by simpa only [dist_self] using rp.le)
  change r<‖nativeWeakOutputRead names (cov.comp live.action)‖ at weak
  have visible:=live.weak_read_at_registered book (seeds.basis a) physical.1 F₀ spare
    (N.frame y) phys cov
  let raw₀:=fixed.gaussianRaw book (amp • t,(sample,N.frame y))
  have first:r≤‖raw₀.2.2.2.1‖:=weak.le.trans visible
  change r^2≤‖raw₀.2.2.2.1‖^2+‖raw₀.2.2.2.2‖^2
  exact (pow_le_pow_left₀ rp.le first 2).trans (le_add_of_nonneg_right (sq_nonneg _))


include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_pair
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    {n₁ p₁:ℕ} (F₀:OldFrame n₁ p₁ qFrame)
    (spare:∀ k:Rnormal,F₀.kind (names.symm (.inr (.inr k)))≠.ordinary)
    (phys:∀ v:ObsOut,‖terminalNonordinaryProjection F₀ v‖≤‖N.frame y v‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    ∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAt book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) (r^2) := by
  let all:=menu.reached_ground_pair_at_scales (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    strong F₀ spare phys close
  exact all r ⟨(δpos.trans_le δsmall).le,le_rfl⟩

include hh rawSmooth in
/-- Use the actual measured ordered frame and its funded center norm identity. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_physical_ground_pair_at_scales
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    {issuedScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P issuedScale)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (start:Local)
    (gain:let w₀:=funded i center start
          let V:=w₀.point ⁻¹' roomBase a
          let w:=workingShapeWindow w₀ V V
          let F₀:=actualFrame a i (w.point)
          ∀ v:ObsOut,‖N.frame y v‖=‖terminalHeldStrength F₀ w.C y v‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    ∀ amp∈Icc 0 r,∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAtScale book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) amp (r^2) := by
  let w₀:=funded i center start
  let V:=w₀.point ⁻¹' roomBase a
  let w:=workingShapeWindow w₀ V V
  let F₀:=actualFrame a i (w.point)
  have spare (k:Rnormal):F₀.kind (names.symm (.inr (.inr k)))≠.ordinary:=by
    have tag:=measured_polar_weak_kind «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      place.smooth hh place.immersive place.door rooms names seeds width historyRatesₚ pulseWidth αp doors
      a (pull i) w.point k
    change F₀.kind (names.symm (.inr (.inr k)))=.spare at tag
    rw [tag]
    decide
  have domination (v:ObsOut):‖terminalNonordinaryProjection F₀ v‖≤‖N.frame y v‖:=by
    rw [gain v]
    exact terminalNonordinaryProjection_held_norm F₀ w.C y v
  exact menu.reached_ground_pair_at_scales (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) anchors hx a charts center hy actual
    solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth strong F₀ spare domination close

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_physical_ground_pair
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (start:Local)
    (gain:let w₀:=funded i center start
          let V:=w₀.point ⁻¹' roomBase a
          let w:=workingShapeWindow w₀ V V
          let F₀:=actualFrame a i (w.point)
          ∀ v:ObsOut,‖N.frame y v‖=‖terminalHeldStrength F₀ w.C y v‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    ∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAt book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) (r^2) := by
  let all:=menu.reached_physical_ground_pair_at_scales (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    strong start gain close
  exact all r ⟨(δpos.trans_le δsmall).le,le_rfl⟩

include hh rawSmooth in
/-- Only the two physical right-hand vectors on the current center sheet
are tested by the first purchase. The Haar law and the frozen material
anchor are those of the current menu. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_prices
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P angularScale)
    (gain upper γ M₀:ℝ) (J:ℕ)
    (first:book.TestedHaarFloor δ₁ upper gain γ angularScale) (all:book.WholeHaarPrice δ₁ upper J M₀ angularScale)
    (stress:N.stress=j₀) (metric:N.metric y=met) (upperBound:‖N.frame y‖≤upper)
    (lowerBound:∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAtScale book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) angularScale gain)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    (∀ v∈(N.row y).ker,unitOn v → ∃ j,γ≤(P.menu y P.atCenter).column j v) ∧
    ∀ j:Fin P.count,‖(P.menu y P.atCenter).column j‖≤M₀ ∧
      ∀ k≤J,let fz:=anchors.frozen (menu.index j).val
        ‖iteratedFDeriv ℝ k (fz.jointColumnAtScale (registry:=book) angularScale)
          (((fz.mark,fz.action),(N.row y,fderiv ℝ N.row y)),N.frame y)‖≤M₀ := by
  let actualStamp := terminalMark (chart i) terminalWidth x
  let actualKernel : Set (Old x) := actualAngularKernel terminalWidth x
  have test (j:Fin P.count) (v:Vg)
      (hit:anchors.Hit (menu.index j).val N y x hx actualStamp actualKernel (seeds.basis a) v) :
      γ≤(P.menu y P.atCenter).column j v ∧ ‖(P.menu y P.atCenter).column j‖≤M₀ ∧
        ∀ k≤J,let fz:=anchors.frozen (menu.index j).val
          ‖iteratedFDeriv ℝ k (fz.jointColumnAtScale (registry:=book) angularScale)
            (((fz.mark,fz.action),(N.row y,fderiv ℝ N.row y)),N.frame y)‖≤M₀ := by
    obtain ⟨z₀,member,physical,_⟩ := hit
    let l := (menu.index j).val
    let A := anchors.family i true l.1
    let live := anchors.matched l z₀ member
    let fixed := anchors.frozen l
    let stem := (fixed.mark,fixed.action)
    have move : _root_.Dist.dist stem (live.mark,live.action)≤δ₁ :=
      (A.stem_near l.2 z₀ member).le.trans (by linarith only [δpos])
    have real := OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth live v physical
    have «near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)≤δ₁ := by
      rw [real]
      exact close
    have fits : ‖v-live.mark.2‖≤r := by
      obtain ⟨_,old,_,_,stampEq,price⟩ := physical
      simpa only [live,stampEq] using price.le
    have lower := first i true live stem move (N.row y) (fderiv ℝ N.row y) «near»
      (N.onto y (P.inDomain P.atCenter)) (N.frame y) upperBound (lowerBound j) v fits
    have upperJet := all i true live stem move (N.row y) (fderiv ℝ N.row y) «near»
      (N.frame y) upperBound
    have column := menu.joint_column_at_scale anchors hx actualStamp actualKernel (seeds.basis a)
      j y P.atCenter stress metric
    rw [column]
    exact ⟨by simpa using lower,upperJet.1,upperJet.2⟩
  constructor
  · intro v null unit
    obtain ⟨j,hit⟩ := menu.hits v null unit
    exact ⟨j,(test j v hit).1⟩
  · intro j
    obtain ⟨v,_,_,hit⟩ := (menu.selected (menu.index j).val).mp (menu.index j).property
    exact (test j v hit).2

/-- These constants are fixed using only the original finite material
rooms and the preferred cutoff charts. The row projection price and the
number of available layouts are independent of the reached state. -/
theorem OriginalTerminalTemplates.original_anchored_gaussian_prices_uniform_scales (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
      ∃ M₀>0,(∀ strength₁:ℝ,0<strength₁ → ∃ physical>0,∃ γ>0,
        A.CoordinateMargin physical γ ∧ book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical) ∧
        (∀ J:ℕ,∃ M₁>0,∀ scale∈Icc 0 r,book.AngularHaarJets δ₁ framePrice scale J M₁) ∧
        ∃ «λ»>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice «λ» gaussianValue ∧
          ∀ J,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  classical
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  have data (i:«ι») := FiniteGaussianChartRooms.nominal_unit_sampling_fields
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=j₀) g imm old regular order rawRadius κ jets total geometry
    rawPos hk chart (originalCutoffBody atlas chart)
    (fun l=>originalCutoffBody_compact atlas chart l (cut l))
    (fun l=>originalCutoffBody_source atlas chart l (cut l)) menus i geom smooth hf hd hsf hds solved
    names met positive eb
  obtain ⟨δ₀,hδ₀,small,M₀,hM₀,floorAt,jetsPaid⟩ :=
    book.whole_haar_bounds_before_strength hr positive (fun i=>(data i).2.2.1)
      (fun i=>(data i).2.2.2.1) haar compact mass framePrice
  obtain ⟨δG,hG,_,«λ»,«hλ»,gaussianValue,hValue,gaussianBounds,gaussianJets⟩:=
    book.whole_gaussian_prices_before_scale hr positive (fun i=>(data i).2.2.1)
      (fun i=>(data i).2.2.2.1) compact framePrice
  obtain ⟨δu,hu,_,uniform⟩:=book.whole_uniform_angular_haar_jets hr positive (fun i=>(data i).2.2.1)
    (fun i=>(data i).2.2.2.1) haar compact framePrice
  let target:=min δ₀ (min δu δG)
  obtain ⟨d₁,hd₁,«near»,reader⟩ := FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=j₀) g imm old href regular order rawRadius κ jets total geometry
    rawPos hk chart (originalCutoffBody atlas chart) (fun i=>originalCutoffBody_compact atlas chart i (cut i))
    (fun i=>originalCutoffBody_source atlas chart i (cut i)) menus geom smooth hf hd hsf hds solved
    names met positive eb target (lt_min hδ₀ (lt_min hu hG))
  have haarNear:d₁≤δ₀:=«near».trans (min_le_left _ _)
  have spaceNear:d₁≤δu:=«near».trans ((min_le_right _ _).trans (min_le_left _ _))
  have gaussianNear:d₁≤δG:=«near».trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A⟩ := book.has_anchors d₁ hd₁ (haarNear.trans small)
  refine ⟨d₁,hd₁,haarNear.trans small,A,?_,M₀,hM₀,?_,?_,«λ»,«hλ»,gaussianValue,hValue,
    book.whole_column_restrict gaussianNear gaussianBounds,?_⟩
  · intro order₁
    obtain ⟨K,hK,paidReader⟩ := reader order₁
    refine ⟨K,hK,?_⟩
    intro δread limit i w hw x labels frame nominal F close
    exact paidReader i w hw labels frame F (close.trans limit)
  · intro strength₁ hs
    obtain ⟨physical,hphysical,paid⟩:=floorAt strength₁ hs
    obtain ⟨γ,hγ,coordinate⟩:=A.coordinate_margin charts physical hphysical
    exact ⟨physical,hphysical,γ,hγ,coordinate,book.whole_column_restrict haarNear paid⟩
  · intro J
    obtain ⟨price,hp,atJ⟩:=uniform J
    exact ⟨price,hp,fun a ha=>book.whole_column_restrict spaceNear (atJ a ha)⟩
  · intro J
    obtain ⟨cost,hc,atJ⟩:=gaussianJets J
    exact ⟨cost,hc,book.whole_column_restrict gaussianNear atJ⟩

theorem OriginalTerminalTemplates.original_anchored_gaussian_prices_before_strength (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
      ∃ M₀>0,(∀ strength₁:ℝ,0<strength₁ → ∃ physical>0,∃ γ>0,
        A.CoordinateMargin physical γ ∧ book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical) ∧
        (∀ scale∈Ioc 0 r,∀ J:ℕ,∃ M₁>0,book.AngularHaarJets δ₁ framePrice scale J M₁) ∧
        ∃ «λ»>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice «λ» gaussianValue ∧
          ∀ J,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  obtain ⟨d₁,hd,small,A,readers,M₀,hM,floors,uniform,gaussian⟩:=
    book.original_anchored_gaussian_prices_uniform_scales hr charts href imm old regular order rawRadius κ jets total geometry
      rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass framePrice
  refine ⟨d₁,hd,small,A,readers,M₀,hM,floors,?_,gaussian⟩
  intro a ha J
  obtain ⟨p,hp,test⟩:=uniform J
  exact ⟨p,hp,test a ⟨ha.1.le,ha.2⟩⟩

theorem OriginalTerminalTemplates.original_anchored_gaussian_prices_all (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (strength₁ framePrice:ℝ) (hs:0<strength₁) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      ∃ physical>0,∃ γ>0,A.CoordinateMargin physical γ ∧
      (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
      ∃ M₀>0,book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical ∧
        (∀ scale∈Ioc 0 r,∀ J:ℕ,∃ M₁>0,book.AngularHaarJets δ₁ framePrice scale J M₁) ∧
        ∃ «λ»>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice «λ» gaussianValue ∧
          ∀ J,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  obtain ⟨δ₁,hδ,small,A,readers,M₀,hM,floorAt,jets,gauss⟩:=
    book.original_anchored_gaussian_prices_before_strength hr charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive
      haar compact mass framePrice
  obtain ⟨physical,hp,γ,hγ,coord,paid⟩:=floorAt strength₁ hs
  exact ⟨δ₁,hδ,small,A,physical,hp,γ,hγ,coord,readers,M₀,hM,paid,jets,gauss⟩

theorem OriginalTerminalTemplates.original_anchored_gaussian_prices (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (strength₁ framePrice:ℝ) (hs:0<strength₁) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      ∃ physical>0,∃ γ>0,A.CoordinateMargin physical γ ∧
      ∃ K>0,(∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K) ∧
      ∃ M₀>0,book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical ∧
        (∀ scale∈Ioc 0 r,∀ J:ℕ,∃ M₁>0,book.AngularHaarJets δ₁ framePrice scale J M₁) ∧
        ∃ «λ»>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice «λ» gaussianValue ∧
          ∀ J,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  obtain ⟨d,hd,small,A,physical,hphys,γ,hγ,coordinate,readers,M₀,hM,paid,jets,gauss⟩:=
    book.original_anchored_gaussian_prices_all hr charts href imm old regular order rawRadius κ jets total geometry
      rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass strength₁ framePrice hs
  obtain ⟨K,hK,reader⟩:=readers 0
  exact ⟨d,hd,small,A,physical,hphys,γ,hγ,coordinate,K,hK,reader d le_rfl,M₀,hM,paid,jets,gauss⟩

theorem OriginalTerminalTemplates.original_anchored_prices_before_scale (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (strength₁ framePrice:ℝ) (hs:0<strength₁) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      ∃ physical>0,∃ γ>0,A.CoordinateMargin physical γ ∧
      ∃ K>0,(∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K) ∧
      ∃ M₀>0,book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical ∧
        ∀ scale∈Ioc 0 r,∀ J:ℕ,∃ M₁>0,book.AngularHaarJets δ₁ framePrice scale J M₁ := by
  obtain ⟨δ₁,hδ,hr₁,A,physical,hp,γ,hγ,margin,K,hK,reader,M₀,hM,bounds,jets,_⟩:=
    book.original_anchored_gaussian_prices hr charts href imm old regular order rawRadius κ jets total geometry
      rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass strength₁ framePrice hs
  exact ⟨δ₁,hδ,hr₁,A,physical,hp,γ,hγ,margin,K,hK,reader,M₀,hM,bounds,jets⟩

/- Fix one family of anchors, one radius, and the complete row and Gaussian
bounds before the reached state. Every later finite derivative order is
priced on that same closed neighborhood, including each smaller tolerance. -/
/-- Full reader and Gaussian bounds on one early tube. The two signed lower
bounds can use the eventual held strength without changing that tube. -/
def OriginalTerminalTemplates.Anchors.PrepaidGaussianBounds (framePrice:ℝ) : Prop :=
  (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
  ∃ M₀>0,book.WholeHaarPrice δ₁ framePrice 0 M₀ ∧
    (∀ held:ℝ,0<held → ∃ physical>0,book.WholeHaarFloor δ₁ held framePrice physical ∧
      ∃ γ>0,anchors.CoordinateMargin physical γ) ∧
    (∀ J:ℕ,∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁) ∧
    ∃ «λ»>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice «λ» gaussianValue ∧
      ∀ J:ℕ,∃ cost>0,book.GaussianJets δ₁ framePrice J cost

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- The grade-zero forcing estimate for the selected scalar and one slow price. -/
def OriginalTerminalTemplates.Anchors.LayoutMaterialStageLaw
    (level J:ℕ) (scalar:ℝ) (slow:anchors.Layout→ℝ) (unit:ℝ≥0) (Mraw margin:ℝ) : Prop :=
  let kernelGrade:=Checks.outputGrade (blockExponent level)
  ∀ (win:MixedPriceGeometry atlas) (centers:«ι»→Model) (s:{t:ℝ // 0<t})
        (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock),
        (blocks level).grade=kernelGrade → (blocks level).ε=blockExponent level/2048 →
      ∀ (metric₀:Reference.Draft.Metric n M) (initial:M→CriticalEmbedding.E (criticalDim n))
        (smoothInitial:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ initial)
        (μ₀:ℝ) (hμ:0<μ₀) (μone:μ₀≤1) (fine:ℝ) (hfine:0≤fine)
        (smallFine:2*fine≤blockExponent level/4096) (state:PhysicalIterationState (n:=n) (M:=M))
        (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
        PhysicalIterationStandard atlas centers s small blocks metric₀ initial ((s:ℝ)*μ₀) level state →
        2*(state.width*state.amplitude^(blocks level).ε)≤atlas.radius →
        let site:=physicalMixedSite atlas win centers s small (blocks level) metric₀ initial smoothInitial
          μ₀ hμ μone level fine hfine smallFine state phase wave
        let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude ^ blockExponent level),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
        ∀ (i:«ι») (k:ℕ) (original:NormalMeanChart Vg k site.G (site.chart i) site.slope),
          original.stress=j₀ →
        ∀ (F₀:M→Target) (e₀:OpenPartialHomeomorph M Model) (σ₀:ℝ)
          (N₀:NormalMeanChart Vg qFrame F₀ e₀ σ₀) (y:Model)
          (P:MaterialHaarRoom (laws i) (bodies i) N₀ y)
          (x:M) (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
          (kernel:Set (Old x)) (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
          {angularScale:ℝ} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
          (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper:ℝ)
          (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper Mraw margin),
          original.domain⊆W.domain → ∀ (bslow:{t:ℝ // 0<t}), (v:ℝ)≤bslow →
          WeightedJetBound J bslow original.domain (P.templateRaw (menu.slots anchors hx stamp kernel frames))
            (slow ⟨i,menu.active⟩) →
        ∀ (angle:Type) [NormedAddCommGroup angle] [NormedSpace ℝ angle] [FiniteDimensional ℝ angle]
          [MeasurableSpace angle] [BorelSpace angle] (angularBody:Set angle)
          (A:(z:original.domain)→PhysicalMeanCover original z.val z.property angularBody)
          (family:SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count))
          (pol:∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j)),
          P.FamilyReadings (menu.slots anchors hx stamp kernel frames) family →
          ForcingJet J v original.domain (original.domain ∩ site.obs i)
            (original.materialMeanDifference A (family.table pol) site.demand scalar 0) (unit:ℝ) ∧
          (∀ z:original.domain,z.val∈site.obs i→∀ j:Fin P.count,
            (A z).guard (family.labels z j).1=1 →
            let coefficient:=(A z).selected 0 scalar (original.readGlobalMeanTensor site.demand z.val)
              (family.labels z j).1 (family.labels z j).2
            1≤coefficient) ∧
          (unit:ℝ)≤(unit:ℝ)*site.δ^(-1:ℝ)

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.MaterialStageLaw
    (level J:ℕ) (scalar slow:ℝ) (unit:ℝ≥0) (Mraw margin:ℝ) : Prop :=
  anchors.LayoutMaterialStageLaw level J scalar (fun _=>slow) unit Mraw margin

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.AllStageMaterialLaw (Mraw margin scalar:ℝ) : Prop :=
  ∀ (level m₁:ℕ) (slow:anchors.Layout→ℝ), (∀ l,1≤slow l) →
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n level) (0:Fin 2).castSucc+3
    ∃ unit:ℝ≥0,anchors.LayoutMaterialStageLaw level J scalar slow unit Mraw margin

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- The scalar, the sheet margin, and the joint prices in this quote all precede
the choice of held strength and the first correction state. -/
structure OriginalTerminalTemplates.Anchors.WeakMaterialQuote
    (tol physical γ scalar:ℝ) (m₁:ℕ) where
  M₀ : ℝ
  K₀ : ℝ
  K₁ : ℝ
  price : ℝ
  K : ℝ
  Kfast : ℝ
  η : ℝ
  pJ : ℝ
  «λ» : ℝ
  gaussianValue : ℝ
  jointFee : ℝ
  angularCap : ℝ
  unit : ℝ≥0
  numbers : 0<M₀ ∧ 0<K₀ ∧ 0<K₁ ∧ 0<price ∧ 0<K ∧ 0<Kfast ∧ 0<η ∧
    0<pJ ∧ 0<«λ» ∧ 0<gaussianValue ∧ 0<jointFee ∧ 0<angularCap
  margin_pos : 0<γ
  weak_source : ∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)
  floor : book.TestedHaarFloor δ₁ 3 (r^2) physical
  coordinate : anchors.CoordinateMargin physical γ
  value : book.WholeHaarPrice δ₁ 3 0 M₀
  one : book.WholeHaarPrice δ₁ 3 1 price
  value_reader : ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀
  first_reader : ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 δ₁ K₁
  jets_reader : let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met (J+513) (δ₁/2) K
  fast : ∀ (trm:Installation.FiniteInstallationFamily.Scale) (i:«ι») (x:M),x∈originalCutoffBody atlas chart i →
        ∀ (t:ℝ) (frame:CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
          let w:=((extChartAt IM (chart i)) x,angleMark trm x,t)
          let T:=completeObservationMap names (Nrm x) frame
          let op:=nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          let first:=nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          ‖T.comp (op w)‖≤Kfast ∧ ‖((ContinuousLinearMap.compL ℝ Vg _ ObsOut) T).comp (first w)‖≤Kfast
  tolerance : η+tol≤δ₁/2
  movement : (‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2
  jets : let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    book.WholeHaarPrice δ₁ 3 J pJ
  gaussian : book.GaussianBounds δ₁ 3 «λ» gaussianValue
  joint : let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    book.GaussianJets δ₁ 3 J jointFee
  angular : ∀ i,∀ l:anchors.Label i true,
    let a:=anchors.frozen l
    ∀ t∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖t‖≤angularCap
  material : let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let R:=max 1 (tol+Kfast+η)
    let host:=max (max anchors.stemBudget (max R R)) 2
    let slow:=max ((J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J)
      (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)) 1)
    anchors.MaterialStageLaw 0 J scalar slow unit (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2)


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- Every layout and stage uses this scalar and the same bound on the
unperturbed tuple. The grade-specific quote records its exact Gaussian plans. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuoteFamily (tol physical γ scalar:ℝ) : Prop :=
  ∃ Mraw>0,anchors.AllStageMaterialLaw Mraw (γ/2) scalar ∧
    ∀ m₁:ℕ,∃ quote:anchors.WeakMaterialQuote tol physical γ scalar m₁,
      max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1=Mraw

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include rawSmooth in
/-- Purchase one scalar for all initial grades from the early template and its
physical weak-sheet floor. No installed map or held strength is an input. -/
theorem OriginalTerminalTemplates.Anchors.initial_weak_material_quotes_all_stages
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (weak:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (physical γ tol:ℝ) (hγ:0<γ) (ht:0<tol) (fit:tol≤δ₁/8)
    (floor:book.TestedHaarFloor δ₁ 3 (r^2) physical) (coord:anchors.CoordinateMargin physical γ) :
    ∃ scalar>0,anchors.WeakMaterialQuoteFamily tol physical γ scalar := by
  classical
  obtain ⟨readers,M₀,hM,value,_,orders,«λ»,«hλ»,amp,hamp,gaussian,gaussianOrders⟩:=cash
  obtain ⟨K₀,hK₀,zero⟩:=readers 0
  obtain ⟨K₁,hK₁,one⟩:=readers 1
  obtain ⟨price,hp,jet₁⟩:=orders 1
  obtain ⟨angularCap,hcap,angles⟩:=anchors.angle_budget compact
  let change:=(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)
  have hchange:0≤change:=mul_nonneg (mul_nonneg (norm_nonneg _) hK₁.le) (add_nonneg hp.le hM.le)
  have denom:0<1+change:=add_pos_of_pos_of_nonneg zero_lt_one hchange
  let η:=min tol ((γ/4)/(1+change))
  have hη:0<η:=lt_min ht (div_pos (by linarith only [hγ]) denom)
  have etaSmall:η≤tol:=min_le_left _ _
  have enough:η+tol≤δ₁/2:=by linarith only [etaSmall,fit,ht]
  have margin:change*η<γ/2:=by
    calc change*η≤(1+change)*η:=mul_le_mul_of_nonneg_right (by linarith) hη.le
         _=η*(1+change):=mul_comm _ _
         _≤γ/4:=(le_div_iff₀ denom).mp (min_le_right _ _)
         _<γ/2:=by linarith only [hγ]
  let Mraw:=max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1
  have hraw:0≤Mraw:=add_nonneg (hM.le.trans (le_max_left _ _)) zero_le_one
  obtain ⟨scalar,scalarPos,pay⟩:=anchors.exists_physical_template_prices Mraw (γ/2) hraw (half_pos hγ) true
  have cut (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨Kfast,hfast,fast⟩:=nominalPacket_complete_first_price basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) j₀ chart (originalCutoffBody atlas chart)
    (fun i=>originalCutoffBody_compact atlas chart i (cut i))
    (fun i=>originalCutoffBody_source atlas chart i (cut i)) smooth rawSmooth hd hflag hsite solved
  have rawPos:0<Mraw:=add_pos_of_nonneg_of_pos (hM.le.trans (le_max_left _ _)) zero_lt_one
  refine ⟨scalar,scalarPos,Mraw,rawPos,?_,?_⟩
  · intro level m₂ slow enough J
    obtain ⟨unit,applyMaterial⟩:=pay level m₂ slow enough
    exact ⟨unit,applyMaterial⟩
  intro m₁
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  obtain ⟨K,hK,reader⟩:=readers (J+513)
  obtain ⟨pJ,hjet,jets⟩:=orders J
  obtain ⟨jointFee,hjoint,joint⟩:=gaussianOrders J
  let R:=max 1 (tol+Kfast+η)
  let host:=max (max anchors.stemBudget (max R R)) 2
  let slow:=max ((J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)) 1)
  have enoughSlow:1≤slow:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨unit,law⟩:=pay 0 m₁ (fun _=>slow) (fun _=>enoughSlow)
  refine ⟨⟨M₀,K₀,K₁,price,K,Kfast,η,pJ,«λ»,amp,jointFee,angularCap,unit,
    ⟨hM,hK₀,hK₁,hp,hK,hfast,hη,hjet,«hλ»,hamp,hjoint,hcap⟩,hγ,weak,floor,coord,value,jet₁,
    zero δ₁ le_rfl,one δ₁ le_rfl,reader (δ₁/2) (half_le_self δpos.le),?_,enough,margin,
    jets,gaussian,joint,angles,law⟩,rfl⟩
  exact fun trm i x hx t frame=>fast trm i x hx t names frame

variable {anchors} in
open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- These bounds use the prices recorded by the same physical quote for
every amplitude in the initial interval, including the zero-amplitude jet. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.uniformAngles
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁) : Prop :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  book.TestedAngularHaarFloor δ₁ 3 (r^2) physical ∧
    ∀ a∈Icc 0 r,book.AngularHaarJets δ₁ 3 a 0 quote.M₀ ∧
      book.AngularHaarJets δ₁ 3 a 1 quote.price ∧ book.AngularHaarJets δ₁ 3 a J quote.pJ


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.AngularStageLaw
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (sampleAll:Bool) : Prop :=
  let law:=anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar
  match sampleAll with
  | false => law
  | true => law ∧ quote.uniformAngles ∧
      ∀ J:ℕ,∃ cost>0,∀ a∈Icc 0 r,book.AngularHaarJets δ₁ 3 a J cost

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.AngularStageLaw.prices
    {tol physical γ scalar:ℝ} {m₁:ℕ} {quote:anchors.WeakMaterialQuote tol physical γ scalar m₁}
    {sampleAll:Bool} (paid:quote.AngularStageLaw (anchors:=anchors) sampleAll)
    (cash:anchors.PrepaidGaussianBounds 3) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      MaterialAngularScales sampleAll r (fun a=>book.TestedHaarFloor δ₁ 3 (r^2) physical a) ∧
      MaterialAngularScales sampleAll r (fun a=>book.WholeHaarPrice δ₁ 3 0 quote.M₀ a) ∧
      MaterialAngularScales sampleAll r (fun a=>book.WholeHaarPrice δ₁ 3 1 quote.price a) ∧
      MaterialAngularScales sampleAll r (fun a=>book.WholeHaarPrice δ₁ 3 J quote.pJ a) ∧
      ∀ k:ℕ,∃ cost>0,MaterialAngularScales sampleAll r (fun a=>book.WholeHaarPrice δ₁ 3 k cost a) := by
  intro J
  obtain ⟨_,_,_,_,_,orders,_,_,_,_,_,_⟩:=cash
  cases sampleAll with
  | false => exact ⟨paid,quote.floor,quote.value,quote.one,quote.jets,orders⟩
  | true =>
    obtain ⟨law,atGrade,all⟩:=paid
    refine ⟨law,fun _ ha=>book.tested_floor_at_scale ha atGrade.1,
      fun a ha=>book.whole_price_at_scale (atGrade.2 a ⟨ha.1.le,ha.2⟩).1,
      fun a ha=>book.whole_price_at_scale (atGrade.2 a ⟨ha.1.le,ha.2⟩).2.1,
      fun a ha=>book.whole_price_at_scale (atGrade.2 a ⟨ha.1.le,ha.2⟩).2.2,?_⟩
    intro k
    obtain ⟨cost,hcost,fee⟩:=all k
    exact ⟨cost,hcost,fun a ha=>book.whole_price_at_scale (fee a ⟨ha.1.le,ha.2⟩)⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.FixedMomentQuoteFamily (tol physical γ scalar:ℝ) : Prop :=
  ∃ Mraw>0,anchors.AllStageMaterialLaw Mraw (γ/2) scalar ∧
    ∀ m₁:ℕ,∃ quote:anchors.WeakMaterialQuote tol physical γ scalar m₁,
      max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1=Mraw ∧ quote.uniformAngles

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include rawSmooth in
/-- Purchase one scalar for all initial grades from the early template and its
physical weak-sheet floor. No installed map or held strength is an input. -/
theorem OriginalTerminalTemplates.Anchors.initial_fixed_moment_quotes
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (compact:∀ i l k,IsCompact (bodies i l k))
    (hr:0<r) (cash:anchors.PrepaidGaussianBounds 3)
    (uniform:∀ J:ℕ,∃ p>0,∀ a∈Icc 0 r,book.AngularHaarJets δ₁ 3 a J p)
    (weak:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (physical γ tol:ℝ) (hγ:0<γ) (ht:0<tol) (fit:tol≤δ₁/8)
    (floor:book.TestedAngularHaarFloor δ₁ 3 (r^2) physical) (coord:anchors.CoordinateMargin physical γ) :
    ∃ scalar>0,anchors.FixedMomentQuoteFamily tol physical γ scalar := by
  classical
  obtain ⟨readers,_,_,_,_,_,«λ»,«hλ»,amp,hamp,gaussian,gaussianOrders⟩:=cash
  obtain ⟨M₀,hM,zeroAll⟩:=uniform 0
  have value:=book.whole_price_at_original_radius (zeroAll r ⟨hr.le,le_rfl⟩)
  have first:=book.tested_floor_at_original_radius hr floor
  obtain ⟨K₀,hK₀,zero⟩:=readers 0
  obtain ⟨K₁,hK₁,one⟩:=readers 1
  obtain ⟨price,hp,oneAll⟩:=uniform 1
  have jet₁:=book.whole_price_at_original_radius (oneAll r ⟨hr.le,le_rfl⟩)
  obtain ⟨angularCap,hcap,angles⟩:=anchors.angle_budget compact
  let change:=(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)
  have hchange:0≤change:=mul_nonneg (mul_nonneg (norm_nonneg _) hK₁.le) (add_nonneg hp.le hM.le)
  have denom:0<1+change:=add_pos_of_pos_of_nonneg zero_lt_one hchange
  let η:=min tol ((γ/4)/(1+change))
  have hη:0<η:=lt_min ht (div_pos (by linarith only [hγ]) denom)
  have etaSmall:η≤tol:=min_le_left _ _
  have enough:η+tol≤δ₁/2:=by linarith only [etaSmall,fit,ht]
  have margin:change*η<γ/2:=by
    calc change*η≤(1+change)*η:=mul_le_mul_of_nonneg_right (by linarith) hη.le
         _=η*(1+change):=mul_comm _ _
         _≤γ/4:=(le_div_iff₀ denom).mp (min_le_right _ _)
         _<γ/2:=by linarith only [hγ]
  let Mraw:=max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1
  have hraw:0≤Mraw:=add_nonneg (hM.le.trans (le_max_left _ _)) zero_le_one
  obtain ⟨scalar,scalarPos,pay⟩:=anchors.exists_physical_template_prices Mraw (γ/2) hraw (half_pos hγ) true
  have cut (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨Kfast,hfast,fast⟩:=nominalPacket_complete_first_price basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) j₀ chart (originalCutoffBody atlas chart)
    (fun i=>originalCutoffBody_compact atlas chart i (cut i))
    (fun i=>originalCutoffBody_source atlas chart i (cut i)) smooth rawSmooth hd hflag hsite solved
  have rawPos:0<Mraw:=add_pos_of_nonneg_of_pos (hM.le.trans (le_max_left _ _)) zero_lt_one
  refine ⟨scalar,scalarPos,Mraw,rawPos,?_,?_⟩
  · intro level m₂ slow enough J
    obtain ⟨unit,applyMaterial⟩:=pay level m₂ slow enough
    exact ⟨unit,applyMaterial⟩
  intro m₁
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  obtain ⟨K,hK,reader⟩:=readers (J+513)
  obtain ⟨pJ,hjet,highAll⟩:=uniform J
  have jets:=book.whole_price_at_original_radius (highAll r ⟨hr.le,le_rfl⟩)
  obtain ⟨jointFee,hjoint,joint⟩:=gaussianOrders J
  let R:=max 1 (tol+Kfast+η)
  let host:=max (max anchors.stemBudget (max R R)) 2
  let slow:=max ((J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)) 1)
  have enoughSlow:1≤slow:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨unit,law⟩:=pay 0 m₁ (fun _=>slow) (fun _=>enoughSlow)
  refine ⟨⟨M₀,K₀,K₁,price,K,Kfast,η,pJ,«λ»,amp,jointFee,angularCap,unit,
    ⟨hM,hK₀,hK₁,hp,hK,hfast,hη,hjet,«hλ»,hamp,hjoint,hcap⟩,hγ,weak,first,coord,value,jet₁,
    zero δ₁ le_rfl,one δ₁ le_rfl,reader (δ₁/2) (half_le_self δpos.le),?_,enough,margin,
    jets,gaussian,joint,angles,law⟩,rfl,floor,fun a ha=>⟨zeroAll a ha,oneAll a ha,highAll a ha⟩⟩
  exact fun trm i x hx t frame=>fast trm i x hx t names frame

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include rawSmooth in
theorem OriginalTerminalTemplates.Anchors.initial_weak_material_quotes
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (weak:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (physical γ tol:ℝ) (hγ:0<γ) (ht:0<tol) (fit:tol≤δ₁/8)
    (floor:book.TestedHaarFloor δ₁ 3 (r^2) physical) (coord:anchors.CoordinateMargin physical γ) :
    ∃ scalar>0,∀ m₁:ℕ,Nonempty (anchors.WeakMaterialQuote tol physical γ scalar m₁) := by
  obtain ⟨scalar,hs,Mraw,_,_,grades⟩:=anchors.initial_weak_material_quotes_all_stages
    (rawSmooth:=rawSmooth) charts smooth hd hflag hsite solved compact cash weak physical γ tol
    hγ ht fit floor coord
  refine ⟨scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,_⟩:=grades m₁
  exact ⟨quote⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Fix the initial flight entry once on the purchased polar collar. A later
held height changes only the permitted amplitude of the terminal installation. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initial_entries
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (m₀:ℕ) (L₀ a₀ bill low b:ℝ) (hα:0<a₀) (hbill:0≤bill) (hlow:0≤low)
    (ht:0<tol) (hb:0<b) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    ∃ Λ≥0,∃ entry>0,entry≤1 ∧
      (∀ h w:ℝ,0<h → h≤entry → 0<w → w≤1 →
        2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
      ∀ H:ℝ,0≤H → ∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
        m₀ J L₀ a₀ bill low 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
        r quote.η (1+b) Λ entry H maxμ := by
  intro J
  obtain ⟨_,_,_,_,hK,hfast,hη,_⟩:=quote.numbers
  have value:0≤tol+quote.Kfast:=add_nonneg ht.le hfast.le
  have rad:0<r:=δpos.trans_le δsmall
  obtain ⟨r₁,r₁p,r₂,r₂p,f₁,f₁p,f₂,f₂p,Λ,hΛ,entry,ep,e1,_,flight,pay⟩:=
    rooms.initial_affine_flight_purchase (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L₀ a₀ bill low 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+b)
      hα hbill hlow zero_le_one value value hK.le rad hη (by linarith only [hb])
  obtain ⟨cap,cp,co,capAt⟩:=atlasTaylorWidth_threshold atlas.radius_pos
    (div_pos (blockExponent_pos 0) (by norm_num : 0<(2048:ℝ)))
  refine ⟨Λ,hΛ,min entry cap,lt_min ep cp,(min_le_left _ _).trans e1,
    fun h w hp used wp wo=>(capAt h w hp (used.trans (min_le_right _ _)) wp wo).2.2,?_⟩
  have narrowed:rooms.InitialFlightAt (g:=g) J r₁ r₂ f₁ f₂ quote.K r quote.η (1+b) (min entry cap):=by
    intro κ fee motion blocks centers width small F μ state standard exponent used
    exact flight blocks centers width small F μ state standard exponent (used.trans (min_le_left _ _))
  exact InitialAffineFlightPrices.on_first_band (rooms:=rooms) m₀ J (by dsimp only [J]; omega) L₀ a₀ bill low 1
    (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+b) r₁ r₂ f₁ f₂ Λ (min entry cap) pay
    narrowed rad hη

theorem OriginalTerminalTemplates.original_prepaid_gaussian_bounds_uniform (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      A.PrepaidGaussianBounds framePrice ∧
        ∀ J:ℕ,∃ cost>0,∀ scale∈Icc 0 r,book.AngularHaarJets δ₁ framePrice scale J cost := by
  obtain ⟨δ₁,hδ,small,A,readers,M₀,hM,floorAt,jets,gauss⟩:=
    book.original_anchored_gaussian_prices_uniform_scales hr charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive
      haar compact mass framePrice
  obtain ⟨_,_,_,_,_,upper⟩:=floorAt 1 zero_lt_one
  refine ⟨δ₁,hδ,small,A,⟨readers,M₀,hM,?_,?_,?_,gauss⟩,jets⟩
  · intro i side a stem move row jet «near» frame fit
    have bound:=(upper i side a stem move row jet «near» frame fit).1 r ⟨hr.le,le_rfl⟩
    refine ⟨bound,?_⟩
    intro k hk
    have zero:k=0:=Nat.eq_zero_of_le_zero hk
    simpa only [zero,norm_iteratedFDeriv_zero] using bound
  · intro held hheld
    obtain ⟨physical,hphysical,γ,hγ,margin,paid⟩:=floorAt held hheld
    refine ⟨physical,hphysical,?_,γ,hγ,margin⟩
    intro i side a stem move row jet «near» frame fit gain v tested
    exact (paid i side a stem move row jet «near» frame fit).2 gain r ⟨hr,le_rfl⟩ v tested
  · intro J
    obtain ⟨p,hp,all⟩:=jets J
    have bought:=all r ⟨hr.le,le_rfl⟩
    refine ⟨p,hp,?_⟩
    intro i side a stem move row jet «near» frame fit
    have atJet:=bought i side a stem move row jet «near» frame fit
    refine ⟨?_,atJet⟩
    simpa only [norm_iteratedFDeriv_zero] using atJet 0 (Nat.zero_le J)

theorem OriginalTerminalTemplates.original_prepaid_gaussian_bounds_with_right (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (framePrice:ℝ) :
    ∃ K>0,book.RightBounds K ∧ ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      δ₁≤r/2 ∧ A.PrepaidGaussianBounds framePrice ∧
        ∀ J:ℕ,∃ cost>0,∀ scale∈Icc 0 r,book.AngularHaarJets δ₁ framePrice scale J cost := by
  classical
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  have data (i:«ι») := FiniteGaussianChartRooms.nominal_unit_sampling_fields
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=j₀) g imm old regular order rawRadius κ jets total geometry
    rawPos hk chart (originalCutoffBody atlas chart)
    (fun l=>originalCutoffBody_compact atlas chart l (cut l))
    (fun l=>originalCutoffBody_source atlas chart l (cut l)) menus i geom smooth hf hd hsf hds solved
    names met positive eb
  obtain ⟨K,hK,rights⟩:=book.whole_right_before_scale
    (fun i=>(data i).2.2.1) (fun i=>(data i).2.2.2.1) compact
  obtain ⟨δ₁,hδ,small,A,readers,M₀,hM,floorAt,jets,«λ»,«hλ»,V,hV,gaussian,gaussianJets⟩:=
    book.original_anchored_gaussian_prices_uniform_scales hr charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive
      haar compact mass framePrice
  let w:=min δ₁ (r/2)
  have wp:0<w:=lt_min hδ (half_pos hr)
  have cut₁:w≤δ₁:=min_le_left _ _
  obtain ⟨A'⟩:=book.has_anchors w wp (cut₁.trans small)
  have all (J:ℕ):∃ cost>0,∀ scale∈Icc 0 r,book.AngularHaarJets w framePrice scale J cost:=by
    obtain ⟨price,hp,atJ⟩:=jets J
    exact ⟨price,hp,fun u hu=>book.whole_column_restrict cut₁ (atJ u hu)⟩
  obtain ⟨_,_,_,_,_,upper⟩:=floorAt 1 zero_lt_one
  refine ⟨K,hK,rights,w,wp,cut₁.trans small,A',min_le_right _ _,
    ⟨?_,M₀,hM,?_,?_,?_,«λ»,«hλ»,V,hV,book.whole_column_restrict cut₁ gaussian,?_⟩,all⟩
  · intro J
    obtain ⟨p,hp,prices⟩:=readers J
    exact ⟨p,hp,fun δ h=>prices δ (h.trans cut₁)⟩
  · intro i side a stem move row jet close frame fit
    have bound:=(upper i side a stem (move.trans cut₁) row jet (close.trans cut₁) frame fit).1 r ⟨hr.le,le_rfl⟩
    refine ⟨bound,?_⟩
    intro k hk
    have zero:k=0:=Nat.eq_zero_of_le_zero hk
    simpa only [zero,norm_iteratedFDeriv_zero] using bound
  · intro held hheld
    obtain ⟨physical,hphysical,_,_,_,paid⟩:=floorAt held hheld
    obtain ⟨γ,hγ,margin⟩:=A'.coordinate_margin charts physical hphysical
    refine ⟨physical,hphysical,?_,γ,hγ,margin⟩
    intro i side a stem move row jet close frame fit gain v tested
    exact (paid i side a stem (move.trans cut₁) row jet (close.trans cut₁) frame fit).2 gain r ⟨hr,le_rfl⟩ v tested
  · intro J
    obtain ⟨p,hp,each⟩:=all J
    have bought:=each r ⟨hr.le,le_rfl⟩
    refine ⟨p,hp,?_⟩
    intro i side a stem move row jet close frame fit
    have atJet:=bought i side a stem move row jet close frame fit
    exact ⟨by simpa only [norm_iteratedFDeriv_zero] using atJet 0 (Nat.zero_le J),atJet⟩
  · intro J
    obtain ⟨p,hp,atJ⟩:=gaussianJets J
    exact ⟨p,hp,book.whole_column_restrict cut₁ atJ⟩

#print axioms OriginalTerminalTemplates.original_prepaid_gaussian_bounds_with_right

theorem OriginalTerminalTemplates.original_prepaid_gaussian_bounds (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      A.PrepaidGaussianBounds framePrice := by
  obtain ⟨d,hd,small,A,cash,_⟩:=book.original_prepaid_gaussian_bounds_uniform hr charts href imm old regular order
    rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass framePrice
  exact ⟨d,hd,small,A,cash⟩

/-- The same original orbit rooms cover the full-rank and signed stress tests
at the tolerance sent to the terminal installation. -/
def OriginalGaussianSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3

/-- Choose one installation tolerance from the full signed Gaussian chart
menus before any lower bound on the held columns is specified. -/
theorem FiniteGaussianChartRooms.original_gaussian_sampling_entrance
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    : ∃ radius>0,∃ tolerance>0,tolerance≤radius ∧
      OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) radius tolerance := by
  obtain ⟨r,hr,initial,hi,ir,orbit,recover,rank⟩:=
    FiniteGaussianChartRooms.original_rank_recovery_and_sampling (tensor:=j₀) (names:=names)
      (spray:=spray) (q:=q) (seed:=seed) (fields:=fields) basis₀ href imm old regular order
      rawRadius κ jets total geometry rawPos hk chart charts menus geom smooth hf hd hsf hds solved
      met positive eb laws haar bodies compact
  obtain ⟨book⟩:=originalTerminalOrbitBook.templates (tensor:=j₀) (names:=names)
    (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields)
    basis₀ chart met eb laws bodies r orbit
  obtain ⟨δ₁,hδ,small,A,paid⟩:=
    book.original_prepaid_gaussian_bounds hr charts href imm old regular order rawRadius κ jets
      total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass 3
  let tolerance:=min initial (δ₁/8)
  have early:tolerance≤ initial:=min_le_left _ _
  refine ⟨r,hr,tolerance,lt_min hi (div_pos hδ (by norm_num)),early.trans ir,orbit,?_,?_,
    book,δ₁,hδ,small,A,min_le_right _ _,paid⟩
  · intro i w hw x late frame nominal F close
    exact recover i w hw late frame F (close.trans early)
  · intro i w hw x late frame nominal F close
    exact rank i w hw late frame F (close.trans early)

def OriginalWeakGaussianSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
      (∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
      ∃ physical>0,∃ γ>0,A.CoordinateMargin physical γ ∧ book.TestedHaarFloor δ₁ 3 (radius^2) physical

def OriginalAllStageQuotedGaussianSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,A.WeakMaterialQuoteFamily tolerance physical γ scalar

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
