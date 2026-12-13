import CriticalEmbedding.Coefficients.Shape.RealizedRows
import CriticalEmbedding.Coefficients.Shape.SpatialGrids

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

section ReadMaterialRoom

variable {H : Type*} {μ : H → ∀ k,Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k,Set (NativeMarkSource 96 k)} {y : (CriticalEmbedding.E n)}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
  (P : MaterialHaarRoom μ body N y)

def MaterialHaarRoom.sheetLaw (j : Fin P.count) :=
  compactMaterialHaar (body (P.sheet j) (P.arity j)) (μ (P.sheet j) (P.arity j))

def MaterialHaarRoom.menu (z : Model) (hz : z∈P.window) :
    PhysicalMeanMenu N z (P.inDomain hz) (Σ j : Fin P.count,body (P.sheet j) (P.arity j)) :=
  physical_tagged_menu (hy:=P.inDomain hz) P.positiveCount
    ((P.graph.fiberEquiv z (P.inGraph hz)).symm.trans P.coordinates)
    (fun j => body (P.sheet j) (P.arity j)) P.sheetLaw (fun j => P.mark j z) (P.integrable z hz)

theorem MaterialHaarRoom.menu_column (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    (P.menu z hz).column j=N.primaryColumn z (P.sheetLaw j) (P.mark j z) :=
  physical_tagged_column (hy:=P.inDomain hz) P.positiveCount
    ((P.graph.fiberEquiv z (P.inGraph hz)).symm.trans P.coordinates)
    (fun j => body (P.sheet j) (P.arity j)) P.sheetLaw (fun j => P.mark j z) (P.integrable z hz) j

def MaterialHaarRoom.vector (z : Model) (j : Fin P.count) : CriticalEmbedding.E n :=
  nativeMeanGraphRead N P.graph P.coordinates z (N.primaryColumn z (P.sheetLaw j) (P.mark j z))

theorem MaterialHaarRoom.vector_eq (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    P.vector z j=(P.menu z hz).vector j := by
  rw [MaterialHaarRoom.vector,←P.menu_column z hz]
  exact nativeMeanGraphRead_menu N P.graph z (P.inDomain hz) (P.inGraph hz) (P.menu z hz)
    P.coordinates rfl j


/-- Laws and supports for the first radial election. Only successor
arities occur in the new room. The old zero index is retained so that
the family of laws is total. -/
def nativeRadialLaws {H : Type*} (μ : H→∀k,Measure (NativeMarkSource 96 k))
    (h : H) : (k : ℕ) → Measure (NativeMarkSource 96 k)
  | 0 => μ h 0
  | k+1 => nativeRadialLaw (μ h k)

def nativeRadialBodies {H : Type*} (body : H→∀k,Set (NativeMarkSource 96 k))
    (h : H) : (k : ℕ) → Set (NativeMarkSource 96 k)
  | 0 => body h 0
  | k+1 => nativeRadialBody (body h k)


theorem MaterialHaarRoom.vector_smooth (j : Fin P.count) :
    ContDiffOn ℝ ∞ (fun z => P.vector z j) P.window :=
  nativeMeanGraphColumn_smooth N P.graph P.coordinates P.window id contDiffOn_id
    (fun _ hz => P.inDomain hz) _ (P.regular j)

/-- One positive hull bound works on an open material neighborhood. Its
exponential weights and the cover's selected coefficients use exactly the
same projected columns as the original compact Haar integrals. -/
theorem MaterialHaarRoom.signed_cover (atCenter : (P.menu y P.atCenter).Signed) :
    ∃ O : Set Model,IsOpen O ∧ y∈O ∧ O⊆P.window ∧ ∃ a>0,
      (∀ z∈O,Metric.closedBall (0 : CriticalEmbedding.E n) a⊆convexHull ℝ (range (P.vector z))) ∧
      (∀ j,ContDiffOn ℝ ∞ (fun z => Real.exp (inner ℝ (P.vector z j)
        (matrixExponentialMomentInverse (P.vector z) 0))) O) ∧
      ∀ z,∀ hz : z∈O,∃ hz' : z∈P.window,
        let menu := P.menu z hz'
        menu.Signed ∧ (∑ j,menu.positiveWeight j • menu.vector j=0) ∧
          ∃ A : PhysicalMeanCover N z (P.inDomain hz') (Σ j : Fin P.count,body (P.sheet j) (P.arity j)),
            (∀ i,A.menu i=menu) ∧ ∀ (b : ℕ) (C : ℝ) (T : StrongDual ℝ Vg) (v : (N.row z).ker),
              A.leading (A.selected b C T) v=T v := by
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
  have atY : ∀ u : CriticalEmbedding.E n,u≠0 → ∃ j,0< inner ℝ (P.vector y j) u := by
    intro u hu
    obtain ⟨j,hj⟩ := atCenter u hu
    exact ⟨j,(P.vector_eq y P.atCenter j).symm ▸ hj⟩
  obtain ⟨O,op,yo,sub,a,ha,_,«hull»,signed⟩ :=
    exists_nativeMean_signed_window P.window P.openWindow P.vector P.vector_smooth y P.atCenter atY
  refine ⟨O,op,yo,sub,a,ha,«hull»,fun j => positive_mean_weights_smooth_on O op P.vector
    (fun l => (P.vector_smooth l).mono sub) signed j,?_⟩
  intro z hz
  have hz' := sub hz
  have h : (P.menu z hz').Signed := by
    intro u hu
    obtain ⟨j,hj⟩ := signed z hz u hu
    exact ⟨j,(P.vector_eq z hz' j) ▸ hj⟩
  refine ⟨hz',h,_,?_⟩
  · exact (P.menu z hz').positiveWeight_moment h
  · obtain ⟨_,_,_,A,same,select⟩ := signed_physical_cover (P.menu z hz') h
    exact ⟨A,same,select⟩



/-- The raw data in the finite-template mean selection theorem. All exterior
labels read the same original physical menu. The mask and guard of its
single partition member are both one. -/
def MaterialHaarRoom.templateRaw {m:ℕ} (slots:Fin m≃Fin P.count) (z:Model) (_:Fin m) :
    (Fin m→StrongDual ℝ Vg) × ((StrongDual ℝ Vg→L[ℝ]CriticalEmbedding.E n) × (ℝ×ℝ)) :=
  (fun j=>N.primaryColumn z (P.sheetLaw (slots j)) (P.mark (slots j) z),
    nativeMeanGraphRead N P.graph P.coordinates z,1,1)

theorem MaterialHaarRoom.templateRaw_smooth {m:ℕ} (slots:Fin m≃Fin P.count) :
    ContDiffOn ℝ ∞ (P.templateRaw slots) P.window := by
  apply contDiffOn_pi.mpr
  intro _
  exact (contDiffOn_pi.mpr (fun j=>P.regular (slots j))).prodMk
    (((nativeMeanGraphRead_smooth N P.graph P.coordinates).mono P.inDomain).prodMk
      (contDiffOn_const.prodMk contDiffOn_const))

/-- The same physical Gaussian family and its selected source labels read
the finite template through the actual kernel coordinates of its equation. -/
structure MaterialHaarRoom.FamilyReadings {m k:ℕ} (slots:Fin m≃Fin P.count)
    {I₀:Type*} [Fintype I₀] {site:MixedPhysicalSite (ℕ⊕ℕ) I₀ n M} {idx:I₀}
    {N₁:NormalMeanChart Vg k site.G (site.chart idx) site.slope}
    {A₀:Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
    [MeasurableSpace A₀] [BorelSpace A₀] {body₀:Set A₀}
    {A:(z:N₁.domain)→PhysicalMeanCover N₁ z.val z.property body₀}
    (family:SpatialGaussianFamily (site:=site) (i:=idx) A (Fin P.count)) where
  coordinate : (z:N₁.domain)→(N₁.row z.val).ker≃L[ℝ]CriticalEmbedding.E n
  enumeration : (z:N₁.domain)→(a:Fin m)→Fin m≃Fin (((A z).menu (family.labels z (slots a)).1).count)
  label : ∀ z a,enumeration z a a=(family.labels z (slots a)).2
  column : ∀ z a j,(P.templateRaw slots z.val a).1 j=
    ((A z).menu (family.labels z (slots a)).1).column (enumeration z a j)
  read : ∀ z a (H:StrongDual ℝ Vg),(P.templateRaw slots z.val a).2.1 H=
    coordinate z (N₁.projectMean z.val z.property H)
  mask : ∀ z a,(P.templateRaw slots z.val a).2.2.1=(A z).mask (family.labels z (slots a)).1
  guard : ∀ z a,(P.templateRaw slots z.val a).2.2.2=(A z).guard (family.labels z (slots a)).1

open GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The integral equation on a divided site retains its original plans, measures, and selected source labels. -/
def MaterialHaarRoom.PhysicalMeanPrice {m₀:ℕ} (slots:Fin m₀≃Fin P.count)
    {I₀:Type*} [Fintype I₀] (site:MixedPhysicalSite (ℕ⊕ℕ) I₀ n M) (idx:I₀)
    (J:ℕ) (v:{t:ℝ // 0<t}) (scalar price:ℝ) (keepFloor:Bool:=false) : Prop :=
  ∀ (k:ℕ) (equation:NormalMeanChart Vg k site.G (site.chart idx) site.slope),
    equation.stress=N.stress → equation.domain⊆P.window →
  ∀ (angle:Type) [NormedAddCommGroup angle] [NormedSpace ℝ angle] [FiniteDimensional ℝ angle]
    [MeasurableSpace angle] [BorelSpace angle] (angularBody:Set angle)
    (cover:(z:equation.domain)→PhysicalMeanCover equation z.val z.property angularBody)
    (family:SpatialGaussianFamily (site:=site) (i:=idx) cover (Fin P.count))
    (pol:∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j)),
    P.FamilyReadings slots family →
    ForcingJet J v equation.domain (equation.domain∩site.obs idx)
      (equation.materialMeanDifference cover (family.table pol) site.demand scalar 0) price ∧
    (∀ z:equation.domain,z.val∈site.obs idx→∀ j:Fin P.count,
      (cover z).guard (family.labels z j).1=1 →
      let coefficient:=(cover z).selected 0 scalar (equation.readGlobalMeanTensor site.demand z.val)
        (family.labels z j).1 (family.labels z j).2
      if keepFloor then 1≤coefficient else 0<coefficient) ∧ price≤price*site.δ^(-1:ℝ)

/-- The spectral ratio evaluated from the actual shader on its
own sheet of the physical Haar menu. -/
def MaterialHaarRoom.fieldRatio (j:Fin P.count) (z:Model) (t:body (P.sheet j) (P.arity j)) : ℝ :=
  let field:=P.original j
  let atMark:=(z,field.offset z+P.samplingRadius • t.val)
  nativePhysicalRatio N.stress (N.metric z) P.basis (N.row z) (fderiv ℝ N.row z)
    (field.frequency atMark) (field.angular.right atMark) (field.angular.left atMark)
    (field.angular.hessian atMark)

/-- The normalized first-election coordinates for a radial room. All
frequencies, both real Hessian forms, and both actual ground vectors
are recovered jointly on every positive-radius coordinate, before
choosing a position or taking its derivatives. -/
def MaterialHaarRoom.RadialGaussianReadings
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y')
    (labels:Fin P.count≃Fin P'.count) : Prop :=
  ∀j:Fin P.count,∃change:NativeMarkSource 96 (P.arity j+1)≃ₗᵢ[ℝ]NativeMarkSource 96 (P'.arity (labels j)),
    (∀θ:nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
      change.symm θ.val∈nativeRadialBody (body (P.sheet j) (P.arity j))) ∧
    ∀z:Model,∀shift:NativeMarkSource 96 (P'.arity (labels j)),
      let plane:=nativeRadialSourceSplit (P.arity j) (change.symm shift)
      let α:=1+P.samplingRadius/2+plane.2
      0<α→(P'.original (labels j)).gaussianParameters z shift=
        radialGaussianParameters n α ((P.original j).gaussianParameters z plane.1) ∧
        let oldPair:=(P.original j).physicalPairAtShift z plane.1
        (P'.original (labels j)).physicalPairAtShift z shift=((oldPair.1.1,α • oldPair.1.2),α • oldPair.2)

theorem MaterialHaarRoom.RadialGaussianReadings.gaussian
    {P:MaterialHaarRoom μ body N y} {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels) :
  ∀j:Fin P.count,∃change:NativeMarkSource 96 (P.arity j+1)≃ₗᵢ[ℝ]NativeMarkSource 96 (P'.arity (labels j)),
    (∀θ:nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
      change.symm θ.val∈nativeRadialBody (body (P.sheet j) (P.arity j))) ∧
    ∀z:Model,∀shift:NativeMarkSource 96 (P'.arity (labels j)),
      let plane:=nativeRadialSourceSplit (P.arity j) (change.symm shift)
      let α:=1+P.samplingRadius/2+plane.2
      0<α→(P'.original (labels j)).gaussianParameters z shift=
        radialGaussianParameters n α ((P.original j).gaussianParameters z plane.1) := by
  intro j
  obtain ⟨change,bodyMap,formula⟩:=same j
  exact ⟨change,bodyMap,fun z shift h=>(formula z shift h).1⟩

/-- The radial variable is added at the menu election, before choosing a
plan, energy certificate or spatial family. The same material domain,
coordinate graph, label list and full projected columns therefore feed
the original spatial-family constructor. Each new actual frequency has
its own affine radial coordinate in that constructor's sheet. -/
theorem MaterialHaarRoom.radial_purchase_with_parameters
    (haar : ∀ h k,(μ h k).IsAddHaarMeasure) (compact : ∀h k,IsCompact (body h k)) :
    ∃ P' : MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N y,
      ∃ labels : Fin P.count ≃ Fin P'.count,
        P.RadialGaussianReadings P' labels ∧ P'.window=P.window ∧ P'.samplingRadius=P.samplingRadius ∧ P'.basis=P.basis ∧
        P'.coordinates=P.coordinates ∧ P'.graph=P.graph ∧
        (∀ j,P'.arity (labels j)=P.arity j+1 ∧ P'.sheet (labels j)=P.sheet j) ∧
        (∀ z∈P.window,∀ j,
          N.primaryColumn z (P'.sheetLaw (labels j)) (P'.mark (labels j) z)=
            N.primaryColumn z (P.sheetLaw j) (P.mark j z) ∧ P'.vector z (labels j)=P.vector z j) ∧
        (∀ m₀ (slots : Fin m₀ ≃ Fin P.count),EqOn (P'.templateRaw (slots.trans labels)) (P.templateRaw slots) P.window) ∧
        (∀ m₀ (slots : Fin m₀ ≃ Fin P.count) (I₀ : Type*) [Fintype I₀]
            (site : MixedPhysicalSite (ℕ⊕ℕ) I₀ n M) (idx : I₀) J v scalar price keep,
          P.PhysicalMeanPrice slots site idx J v scalar price keep →
          P'.PhysicalMeanPrice (slots.trans labels) site idx J v scalar price keep) ∧
        ∀ j,
          let old := P.original j
          let fresh := P'.original (labels j)
          ∃ read : nativeRadialBody (body (P.sheet j) (P.arity j)) ≃ᵐ
                    nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
            MeasurePreserving read
              (compactMaterialHaar (nativeRadialBody (body (P.sheet j) (P.arity j)))
                (nativeRadialLaw (μ (P.sheet j) (P.arity j)))) (P'.sheetLaw (labels j)) ∧
            ∀ z∈P.window,∀ t,let key := nativeRadialAngularKey _ t
              let p := (z,old.offset z+P.samplingRadius • key.val)
              let q := (z,fresh.offset z+P'.samplingRadius • (read t).val)
              let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ t.val).2+1/2)
              fresh.frequency q=α • old.frequency p ∧
              fresh.angular.hessian q=α • old.angular.hessian p ∧
              N.primaryIntegrand z (P'.mark (labels j) z (read t))=N.primaryIntegrand z (P.mark j z key) ∧
              nativePhysicalRatio N.stress (N.metric z) P'.basis (N.row z) (fderiv ℝ N.row z)
                (fresh.frequency q) (fresh.angular.right q) (fresh.angular.left q) (fresh.angular.hessian q) =
              nativePhysicalRatio N.stress (N.metric z) P.basis (N.row z) (fderiv ℝ N.row z)
                (old.frequency p) (old.angular.right p) (old.angular.left p) (old.angular.hessian p) := by
  classical
  letI (h : H) (k : ℕ) : (μ h k).IsAddHaarMeasure := haar h k
  let K := fun j : Fin P.count => body (P.sheet j) (P.arity j)
  let μ₀ := fun j : Fin P.count => μ (P.sheet j) (P.arity j)
  let law := fun j : Fin P.count => compactMaterialHaar (nativeRadialBody (K j)) (nativeRadialLaw (μ₀ j))
  choose marks shaders parameters reading using fun j : Fin P.count => (P.original j).radial_parameters_with_pair P.radius_pos
  have proj (j : Fin P.count) : (law j).map (nativeRadialAngularKey (K j))=P.sheetLaw j :=
    nativeRadialLaw_angular (μ₀ j) (K j) (compact _ _)
  have int (z : Model) (hz : z∈P.window) (j : Fin P.count) :
      Integrable (fun t => N.primaryIntegrand z (marks j z t)) (law j) := by
    have h := P.integrable z hz j
    change Integrable (fun t => N.primaryIntegrand z (P.mark j z t)) (P.sheetLaw j) at h
    rw [←proj j] at h
    apply (h.comp_measurable (nativeRadialAngularKey_continuous (K j)).measurable).congr
    exact ae_of_all _ fun t => (reading j z hz t).2.2.1.symm
  have column (z : Model) (hz : z∈P.window) (j : Fin P.count) :
      N.primaryColumn z (law j) (marks j z)=N.primaryColumn z (P.sheetLaw j) (P.mark j z) := by
    change (∫t,N.primaryIntegrand z (marks j z t) ∂law j)=
      ∫t,N.primaryIntegrand z (P.mark j z t) ∂P.sheetLaw j
    have h := P.integrable z hz j
    change Integrable (fun t => N.primaryIntegrand z (P.mark j z t)) (P.sheetLaw j) at h
    rw [←proj j] at h ⊢
    rw [integral_map (nativeRadialAngularKey_continuous (K j)).measurable.aemeasurable h.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun t => (reading j z hz t).2.2.1)
  let P' : MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N y :=
    { count:=P.count,positiveCount:=P.positiveCount,sheet:=P.sheet,arity:=fun j => P.arity j+1
      mark:=marks,graph:=P.graph,coordinates:=P.coordinates,window:=P.window,openWindow:=P.openWindow
      atCenter:=P.atCenter,basis:=P.basis,samplingRadius:=P.samplingRadius,radius_pos:=P.radius_pos
      original:=shaders,inGraph:=P.inGraph,inDomain:=P.inDomain
      mass:=fun j => by
        have h := congrArg (fun ν : Measure (K j) => ν univ) (proj j)
        rw [Measure.map_apply (nativeRadialAngularKey_continuous (K j)).measurable MeasurableSet.univ,
          preimage_univ] at h
        exact h.symm ▸ P.mass j
      integrable:=int
      regular:=fun j => (P.regular j).congr (fun z hz => column z hz j) }
  have rawEq {m₀ : ℕ} (slots : Fin m₀ ≃ Fin P.count) :
      EqOn (P'.templateRaw slots) (P.templateRaw slots) P.window := by
    intro z hz
    funext a
    apply Prod.ext _ rfl
    exact funext (fun j => column z hz (slots j))
  refine ⟨P',Equiv.refl _,?_,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,?_,fun _ slots => rawEq slots,?_,?_⟩
  · intro j
    exact ⟨LinearIsometryEquiv.refl ℝ _,fun θ=>θ.property,parameters j⟩
  · intro z hz j
    refine ⟨column z hz j,?_⟩
    change nativeMeanGraphRead N P.graph P.coordinates z (N.primaryColumn z (law j) (marks j z))=_
    rw [column z hz j]
    rfl
  · intro m₀ slots I₀ _ site idx J v scalar price keep lawOld
    intro k equation stress sub angle _ _ _ _ _ K₁ covers family energy reads
    apply lawOld k equation stress sub angle K₁ covers family energy
    refine {
      coordinate:=reads.coordinate,enumeration:=reads.enumeration,label:=reads.label,
      column:=?_,read:=?_,mask:=?_,guard:=?_}
    · intro z a j
      have rawAt := congrFun (rawEq slots (sub z.property)) a
      exact (congrArg (fun u => u.1 j) rawAt).symm.trans (reads.column z a j)
    · intro z a H₀
      have rawAt := congrFun (rawEq slots (sub z.property)) a
      exact (congrArg (fun u => u.2.1 H₀) rawAt).symm.trans (reads.read z a H₀)
    · intro z a
      have rawAt := congrFun (rawEq slots (sub z.property)) a
      exact (congrArg (fun u => u.2.2.1) rawAt).symm.trans (reads.mask z a)
    · intro z a
      have rawAt := congrFun (rawEq slots (sub z.property)) a
      exact (congrArg (fun u => u.2.2.2) rawAt).symm.trans (reads.guard z a)
  · intro j
    exact ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,reading j⟩

/-- Forget the extension of the uncut Gaussian formulas off the measured
angular support while retaining the same chosen room and law. -/
theorem MaterialHaarRoom.radial_purchase
    (haar : ∀ h k,(μ h k).IsAddHaarMeasure) (compact : ∀h k,IsCompact (body h k)) :
    ∃ P' : MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N y,
      ∃ labels : Fin P.count ≃ Fin P'.count,
        P'.window=P.window ∧ P'.samplingRadius=P.samplingRadius ∧ P'.basis=P.basis ∧
        P'.coordinates=P.coordinates ∧ P'.graph=P.graph ∧
        (∀ j,P'.arity (labels j)=P.arity j+1 ∧ P'.sheet (labels j)=P.sheet j) ∧
        (∀ z∈P.window,∀ j,
          N.primaryColumn z (P'.sheetLaw (labels j)) (P'.mark (labels j) z)=
            N.primaryColumn z (P.sheetLaw j) (P.mark j z) ∧ P'.vector z (labels j)=P.vector z j) ∧
        (∀ m₀ (slots : Fin m₀ ≃ Fin P.count),EqOn (P'.templateRaw (slots.trans labels)) (P.templateRaw slots) P.window) ∧
        (∀ m₀ (slots : Fin m₀ ≃ Fin P.count) (I₀ : Type*) [Fintype I₀]
            (site : MixedPhysicalSite (ℕ⊕ℕ) I₀ n M) (idx : I₀) J v scalar price keep,
          P.PhysicalMeanPrice slots site idx J v scalar price keep →
          P'.PhysicalMeanPrice (slots.trans labels) site idx J v scalar price keep) ∧
        ∀ j,
          let old := P.original j
          let fresh := P'.original (labels j)
          ∃ read : nativeRadialBody (body (P.sheet j) (P.arity j)) ≃ᵐ
                    nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
            MeasurePreserving read
              (compactMaterialHaar (nativeRadialBody (body (P.sheet j) (P.arity j)))
                (nativeRadialLaw (μ (P.sheet j) (P.arity j)))) (P'.sheetLaw (labels j)) ∧
            ∀ z∈P.window,∀ t,let key := nativeRadialAngularKey _ t
              let p := (z,old.offset z+P.samplingRadius • key.val)
              let q := (z,fresh.offset z+P'.samplingRadius • (read t).val)
              let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ t.val).2+1/2)
              fresh.frequency q=α • old.frequency p ∧
              fresh.angular.hessian q=α • old.angular.hessian p ∧
              N.primaryIntegrand z (P'.mark (labels j) z (read t))=N.primaryIntegrand z (P.mark j z key) ∧
              nativePhysicalRatio N.stress (N.metric z) P'.basis (N.row z) (fderiv ℝ N.row z)
                (fresh.frequency q) (fresh.angular.right q) (fresh.angular.left q) (fresh.angular.hessian q) =
              nativePhysicalRatio N.stress (N.metric z) P.basis (N.row z) (fderiv ℝ N.row z)
                (old.frequency p) (old.angular.right p) (old.angular.left p) (old.angular.hessian p) := by
  obtain ⟨P',labels,_,fields⟩:=P.radial_purchase_with_parameters haar compact
  exact ⟨P',labels,fields⟩

theorem MaterialHaarRoom.templateRaw_columns {m:ℕ} (slots:Fin m≃Fin P.count)
    (z:Model) (hz:z∈P.window) (a j:Fin m) :
    (P.templateRaw slots z a).1 j=(P.menu z hz).column (slots j) ∧
    (P.templateRaw slots z a).2.1 ((P.templateRaw slots z a).1 j)=P.vector z (slots j) ∧
    (∀ H:StrongDual ℝ Vg,(P.templateRaw slots z a).2.1 H=
      (P.menu z hz).coordinates (N.projectMean z (P.inDomain hz) H)) ∧
    (P.templateRaw slots z a).2.2=(1,1) := by
  exact ⟨(P.menu_column z hz (slots j)).symm,rfl,
    fun H=>nativeMeanGraphRead_same N P.graph P.coordinates z (P.inDomain hz) (P.inGraph hz) H,
    rfl⟩

theorem MaterialHaarRoom.templateRaw_bound {m:ℕ} (slots:Fin m≃Fin P.count)
    (z:Model) (hz:z∈P.window) (A B:ℝ) (ca:∀ j,‖(P.menu z hz).column j‖≤A)
    (cb:‖nativeMeanGraphRead N P.graph P.coordinates z‖≤B) :
    ‖P.templateRaw slots z‖≤max A (max B 1) := by
  have pos : 0≤max A (max B 1) := zero_le_one.trans ((le_max_right B 1).trans (le_max_right _ _))
  apply (pi_norm_le_iff_of_nonneg pos).mpr
  intro a
  simp only [MaterialHaarRoom.templateRaw,Prod.norm_def,max_le_iff,norm_one]
  refine ⟨(pi_norm_le_iff_of_nonneg pos).mpr ?_,cb.trans ((le_max_left _ _).trans
    (le_max_right _ _)),(le_max_right B 1).trans (le_max_right _ _),
    (le_max_right B 1).trans (le_max_right _ _)⟩
  intro j
  rw [←P.menu_column z hz (slots j)]
  exact (ca (slots j)).trans (le_max_left _ _)


theorem MaterialHaarRoom.templateRaw_weighted {m:ℕ} (slots:Fin m≃Fin P.count)
    {Z:Set Model} (inside:Z⊆P.window) (v:{t:ℝ // 0<t}) (J:ℕ) (C R:ℝ)
    (col:∀ j:Fin P.count,WeightedJetBound J v Z
      (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) C)
    (read:WeightedJetBound J v Z (nativeMeanGraphRead N P.graph P.coordinates) R) :
    WeightedJetBound J v Z (P.templateRaw slots) (max C (max R 1)) := by
  let column:=fun (_:Fin m) (z:Model) (j:Fin m)=>N.primaryColumn z (P.sheetLaw (slots j)) (P.mark (slots j) z)
  let reader:=fun _:Fin m=>nativeMeanGraphRead N P.graph P.coordinates
  let one:=fun (_:Fin m) (_:Model)=>(1:ℝ)
  have unitFee:WeightedJetBound J v Z (fun _:Model=>(1:ℝ)) 1 := by
    simpa only [norm_one] using weighted_jet_constant (1:ℝ) Z v J
  have paid := nativeMaterialRaw_weighted_jets (fun _:Fin m=>m) (fun _:Fin m=>n)
    column reader one one P.openWindow inside (fun _ j=>P.regular (slots j))
    (fun _=>(nativeMeanGraphRead_smooth N P.graph P.coordinates).mono P.inDomain)
    (fun _=>contDiffOn_const) (fun _=>contDiffOn_const) v J C R 1 1
    (col ⟨0,P.positiveCount⟩).1 read.1 zero_le_one zero_le_one
    (fun _ j=>col (slots j)) (fun _=>read) (fun _=>unitFee) (fun _=>unitFee)
  simpa only [max_self] using paid


/-- The support margin and the zeroth order vector bound are supplied
before the spatial neighborhood. Continuity of this actual finite family
only decides the neighborhood on which half of the margin persists. -/
theorem MaterialHaarRoom.uniform_hull_window (γ M₀:ℝ) (positive:0<γ)
    (floor:∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,γ≤ inner ℝ (P.vector y j) u)
    (capped:∀ j,‖P.vector y j‖≤M₀) :
    ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆P.window ∧
      ∀ z∈W,(∀ j,‖P.vector z j‖≤M₀+γ/2) ∧
        (∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,γ/2≤ inner ℝ (P.vector z j) u) ∧
        Metric.closedBall (0:CriticalEmbedding.E n) (γ/2)⊆convexHull ℝ (range (P.vector z)) := by
  classical
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
  let W := P.window ∩ (fun z=>P.vector z-P.vector y) ⁻¹' Metric.ball (0:Fin P.count→CriticalEmbedding.E n) (γ/2)
  have smooth : ContDiffOn ℝ ∞ P.vector P.window := contDiffOn_pi.mpr P.vector_smooth
  have op : IsOpen W :=
    (smooth.sub contDiffOn_const).continuousOn.isOpen_inter_preimage P.openWindow Metric.isOpen_ball
  refine ⟨W,op,⟨P.atCenter,by simpa [W] using half_pos positive⟩,inter_subset_left,?_⟩
  intro z hz
  have move (j:Fin P.count) : ‖P.vector z j-P.vector y j‖≤γ/2 := by
    have h : ‖P.vector z-P.vector y‖<γ/2 := by
      simpa only [Metric.mem_ball,dist_zero_right] using hz.2
    exact (norm_le_pi_norm (P.vector z-P.vector y) j).trans h.le
  have margin (u:CriticalEmbedding.E n) (hu:‖u‖=1) : ∃ j,γ/2≤ inner ℝ (P.vector z j) u := by
    obtain ⟨j,hj⟩ := floor u hu
    have err := real_inner_le_norm (P.vector y j-P.vector z j) u
    rw [inner_sub_left,hu,mul_one,norm_sub_rev] at err
    exact ⟨j,by linarith [move j]⟩
  refine ⟨?_,margin,closedBall_subset_convexHull_of_finite_support (P.vector z) (γ/2) ?_⟩
  · intro j
    calc
      ‖P.vector z j‖ ≤ ‖P.vector z j-P.vector y j‖+‖P.vector y j‖ :=
        by simpa only [sub_add_cancel] using norm_add_le (P.vector z j-P.vector y j) (P.vector y j)
      _ ≤ M₀+γ/2 := by linarith [move j,capped j]
  · intro u hu
    obtain ⟨j,hj⟩ := margin u hu
    exact ⟨j,hj.trans_eq (real_inner_comm u (P.vector z j))⟩


/-- The full array of physical covectors, the projection reader and
both mask factors satisfy the zeroth order template price on one open
neighborhood. The loss of one in the bound is chosen before the state. -/
theorem MaterialHaarRoom.template_window {m:ℕ} (slots:Fin m≃Fin P.count)
    (γ A B:ℝ) (positive:0<γ)
    (floor:∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,γ≤ inner ℝ (P.vector y j) u)
    (columns:∀ j,‖(P.menu y P.atCenter).column j‖≤A)
    (reader:‖nativeMeanGraphRead N P.graph P.coordinates y‖≤B) :
    ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆P.window ∧
      ContDiffOn ℝ ∞ (P.templateRaw slots) W ∧
      ∀ z∈W,‖P.templateRaw slots z‖≤max A (max B 1)+1 ∧
        (∀ a:Fin m,∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,
          γ/2≤ inner ℝ ((P.templateRaw slots z a).2.1 ((P.templateRaw slots z a).1 j)) u) ∧
        Metric.closedBall (0:CriticalEmbedding.E n) (γ/2)⊆convexHull ℝ (range (P.vector z)) := by
  have upper (j:Fin P.count) : ‖P.vector y j‖≤B*A := by
    change ‖(nativeMeanGraphRead N P.graph P.coordinates y)
      (N.primaryColumn y (P.sheetLaw j) (P.mark j y))‖≤_
    rw [←P.menu_column y P.atCenter j]
    exact ((nativeMeanGraphRead N P.graph P.coordinates y).le_opNorm _).trans
      (mul_le_mul reader (columns j) (norm_nonneg _) ((norm_nonneg _).trans reader))
  obtain ⟨O,op,center,sub,hO⟩ := P.uniform_hull_window γ (B*A) positive floor upper
  let M₀ := max A (max B 1)+1
  let W := O∩(P.templateRaw slots) ⁻¹' Metric.ball 0 M₀
  have reg := P.templateRaw_smooth slots
  have ow : IsOpen W := (reg.mono sub).continuousOn.isOpen_inter_preimage op Metric.isOpen_ball
  have cy : y∈W := ⟨center,by
    change _root_.Dist.dist (P.templateRaw slots y) 0<M₀
    rw [dist_zero_right]
    exact (P.templateRaw_bound slots y P.atCenter A B columns reader).trans_lt (by dsimp [M₀];linarith)⟩
  refine ⟨W,ow,cy,inter_subset_left.trans sub,reg.mono (inter_subset_left.trans sub),?_⟩
  intro z hz
  have zprice : ‖P.templateRaw slots z‖<M₀ := by simpa only [Metric.mem_ball,dist_zero_right] using hz.2
  refine ⟨zprice.le,?_,(hO z hz.1).2.2⟩
  intro a u hu
  obtain ⟨j,hj⟩ := (hO z hz.1).2.1 u hu
  refine ⟨slots.symm j,?_⟩
  rw [(P.templateRaw_columns slots z (sub hz.1) a (slots.symm j)).2.1,slots.apply_symm_apply]
  exact hj


/-- The whole angular integral pulled back to one observing chart. Each
sheet retains its tagged compact Haar law and both original polarizations. -/
def MaterialHaarRoom.observerColumn (jObs : Vg≃ₗ[ℝ] SymmetricSquare Model)
    (obs : OpenPartialHomeomorph M Model) (j : Fin P.count) (z : Model) : StrongDual ℝ Vg :=
  let R := (eₙ:M→Model) ∘ (obs.symm:Model→M)
  let B := meanObserverStressMap jObs N.stress (fderiv ℝ R z)
  (N.primaryColumn (R z) (P.sheetLaw j) (P.mark j (R z))).comp B

/-- The source-frame derivative of every actual Haar column is paid on
one compact overlap. The unprojected coefficient, the original tensor
forcing, and the moving-coordinate correction all use the same map
between the two stress charts. -/
theorem MaterialHaarRoom.observer_compact_price
    (jObs : Vg≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model)
    (ho : obs∈IsManifold.maximalAtlas IM ∞ M) (he : eₙ∈IsManifold.maximalAtlas IM ∞ M)
    (K : Set Model) (compact : IsCompact K)
    (overlap : ∀ z∈K,z∈obs.target ∧ obs.symm z∈eₙ.source ∧ eₙ (obs.symm z)∈P.window) :
    let R := (eₙ:M→Model) ∘ (obs.symm:Model→M)
    let back := fun z => meanObserverStressMap jObs N.stress (fderiv ℝ R z)
    let col := fun j z => N.primaryColumn z (P.sheetLaw j) (P.mark j z)
    ∃ C>0,∀ z,∀ hz : z∈K,∀ j : Fin P.count,
      (∀ Q:Vg,P.observerColumn jObs obs j z Q =
        (P.menu (R z) (overlap z hz).2.2).column j (back z Q)) ∧
      (∀ Q:Vg,P.observerColumn jObs obs j z Q =
        ∫ θ,N.primaryIntegrand (R z) (P.mark j (R z) θ) (back z Q) ∂P.sheetLaw j) ∧
      (∀ η Q,fderiv ℝ (P.observerColumn jObs obs j) z η Q=
        fderiv ℝ (col j) (R z) (fderiv ℝ R z η) (back z Q)+
        col j (R z) (fderiv ℝ back z η Q)) ∧
      (∀ η Q,‖fderiv ℝ (P.observerColumn jObs obs j) z η Q-
        fderiv ℝ (col j) (R z) (fderiv ℝ R z η) (back z Q)‖≤C*‖η‖*‖Q‖) ∧
      (∀ (T : TensorSection (I:=IM) (M:=M)),
        EqOn N.forcing (integerFeedbackStressRead N.stress ∘ chartTensorField eₙ T) P.window →
        let row := fullRowDemand (N.metric (R z)) (N.row (R z)) (N.forcing (R z))
        let rem := fullKernelDemand (N.metric (R z)) (N.row (R z)) (N.forcing (R z))
        row.comp (back z)+rem.comp (back z)=integerFeedbackStressRead jObs (chartTensorField obs T z)) := by
  classical
  intro R back col
  let U := obs.target ∩ (obs.symm:Model→M) ⁻¹' eₙ.source
  have opU : IsOpen U := obs.symm.continuousOn.isOpen_inter_preimage obs.open_target eₙ.open_source
  have smoothR : ContDiffOn ℝ ∞ R U := by
    intro z hz
    exact (((contMDiffAt_of_mem_maximalAtlas he hz.2).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas ho hz.1)).contDiffAt).contDiffWithinAt
  let V := U∩R ⁻¹' P.window
  have opV : IsOpen V := smoothR.continuousOn.isOpen_inter_preimage opU P.openWindow
  have inside : K⊆V := fun z hz => ⟨⟨(overlap z hz).1,(overlap z hz).2.1⟩,(overlap z hz).2.2⟩
  have rV := smoothR.mono (show V⊆U from inter_subset_left)
  have sq := (smooth_symmetric_square_transport (E:=Model) (F:=Model) (n:=∞)).comp_contDiffOn
    (rV.fderiv_of_isOpen opV (m:=∞) (by simp))
  have smoothB : ContDiffOn ℝ ∞ back V := by
    change ContDiffOn ℝ ∞
      (fun z => N.stress.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((symmetricSquareMapL (fderiv ℝ R z)).comp jObs.toContinuousLinearEquiv.toContinuousLinearMap)) V
    exact contDiffOn_const.clm_comp (sq.clm_comp contDiffOn_const)
  have reg (j : Fin P.count) : ContDiffOn ℝ ∞ (fun z => col j (R z)) V :=
    (P.regular j).comp rV (fun _ hz => hz.2)
  let fee := fun z => ∑ j : Fin P.count, ‖col j (R z)‖*‖fderiv ℝ back z‖
  have cb := (smoothB.fderiv_of_isOpen opV (m:=∞) (by simp)).continuousOn
  have cf : ContinuousOn fee V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_finsetSum _ (fun j _ => (reg j).continuousOn.domRestrict.norm.mul cb.domRestrict.norm)
  obtain ⟨top,cap⟩ := compact.bddAbove_image (cf.mono inside)
  let C := max top 1
  refine ⟨C,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro z hz j
  have zv := inside hz
  have rw₀ : R z∈P.window := zv.2
  have hdR := (rV.contDiffAt (opV.mem_nhds zv)).differentiableAt (by simp)
  have hdB := (smoothB.contDiffAt (opV.mem_nhds zv)).differentiableAt (by simp)
  have hdc := ((P.regular j).contDiffAt (P.openWindow.mem_nhds rw₀)).differentiableAt (by simp)
  have raw : HasFDerivAt (P.observerColumn jObs obs j) _ z :=
    (hdc.hasFDerivAt.comp z hdR.hasFDerivAt).clm_comp hdB.hasFDerivAt
  have changeRead (η Q) : fderiv ℝ (P.observerColumn jObs obs j) z η Q =
      col j (R z) (fderiv ℝ back z η Q)+fderiv ℝ (col j) (R z) (fderiv ℝ R z η) (back z Q) :=
    congrArg (fun «D» : Model→L[ℝ] StrongDual ℝ Vg => «D» η Q) raw.fderiv
  have cost : ‖col j (R z)‖*‖fderiv ℝ back z‖≤C := calc
    _ ≤ fee z := Finset.single_le_sum (fun k _ => mul_nonneg (norm_nonneg (col k (R z))) (norm_nonneg _))
        (Finset.mem_univ j)
    _ ≤ top := cap ⟨z,hz,rfl⟩
    _ ≤ C := le_max_left _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro Q
    exact DFunLike.congr_fun (P.menu_column (R z) rw₀ j).symm (back z Q)
  · intro Q
    change N.primaryColumn (R z) (P.sheetLaw j) (P.mark j (R z)) (back z Q)=_
    rw [NormalMeanChart.primaryColumn,ContinuousLinearMap.integral_apply (P.integrable (R z) rw₀ j)]
  · intro η Q
    simpa only [add_comm] using changeRead η Q
  · intro η Q
    rw [changeRead,add_sub_cancel_right]
    calc
      _ ≤ ‖col j (R z)‖*‖(fderiv ℝ back z η) Q‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖col j (R z)‖*((‖fderiv ℝ back z‖*‖η‖)*‖Q‖) := by
        exact mul_le_mul_of_nonneg_left (((fderiv ℝ back z η).le_opNorm Q).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ back z).le_opNorm η) (norm_nonneg Q))) (norm_nonneg _)
      _ = (‖col j (R z)‖*‖fderiv ℝ back z‖)*‖η‖*‖Q‖ := by ring
      _ ≤ C*‖η‖*‖Q‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right cost (norm_nonneg η)) (norm_nonneg Q)
  · intro T paid row rem
    change (fullRowDemand (N.metric (R z)) (N.row (R z)) (N.forcing (R z))).comp (back z)+
      (fullKernelDemand (N.metric (R z)) (N.row (R z)) (N.forcing (R z))).comp (back z)=_
    rw [←ContinuousLinearMap.add_comp,fullDemandParts_sum,paid rw₀]
    exact mean_observer_tensor_read jObs N.stress obs eₙ ho he T z (overlap z hz).1 (overlap z hz).2.1


/-- In the chart used to purchase the Haar room the observer change
is the identity on a neighborhood. Its cost vanishes at every jet order. -/
theorem MaterialHaarRoom.purchasing_chart_jets (j : Fin P.count) (z : Model) (hz : z∈eₙ.target) :
    let H := P.observerColumn N.stress eₙ j
    let L := fun p => N.primaryColumn p (P.sheetLaw j) (P.mark j p)
    H=ᶠ[𝓝 z] L ∧ ∀ k : ℕ,iteratedFDeriv ℝ k H z=iteratedFDeriv ℝ k L z := by
  intro H L
  let R := (eₙ:M→Model) ∘ (eₙ.symm:Model→M)
  have align (w : Model) (hw : w∈eₙ.target) : R=ᶠ[𝓝 w] id :=
    (eₙ.open_target.mem_nhds hw).mono (fun u h => eₙ.right_inv h)
  have eqn : H=ᶠ[𝓝 z] L := by
    filter_upwards [eₙ.open_target.mem_nhds hz] with p hp
    have dr : fderiv ℝ R p=ContinuousLinearMap.id ℝ Model :=
      ((hasFDerivAt_id (𝕜:=ℝ) p).congr_of_eventuallyEq (align p hp)).fderiv
    have back : meanObserverStressMap N.stress N.stress (fderiv ℝ R p)=ContinuousLinearMap.id ℝ Vg := by
      rw [dr]
      apply ContinuousLinearMap.ext
      intro v
      change N.stress.symm (symmetricSquareMapL (ContinuousLinearMap.id ℝ Model) (N.stress v))=v
      simp only [symmetricSquareMapL_apply,symmetricSquareMap_id,LinearEquiv.symm_apply_apply]
    change (L (R p)).comp (meanObserverStressMap N.stress N.stress (fderiv ℝ R p))=L p
    simp only [back,(align p hp).self_of_nhds,id_eq,ContinuousLinearMap.comp_id]
  exact ⟨eqn,fun k => (eqn.iteratedFDeriv ℝ k).eq_of_nhds⟩


private theorem MaterialHaarRoom.positive_original_column (z : Model) (hz : z∈P.window)
    (signed : (P.menu z hz).Signed) (v : Vg) (null : v∈(N.row z).ker) (nz : v≠0) :
    ∃ j : Fin P.count,0<N.primaryColumn z (P.sheetLaw j) (P.mark j z) v := by
  let A := P.menu z hz
  let K := (N.row z).ker
  let q : K := ⟨v,null⟩
  let B : K→L[ℝ] StrongDual ℝ K :=
    ((N.metric z).toContinuousLinearMap.bilinearComp K.subtypeL K.subtypeL).flip
  let dual := (B q).comp A.coordinates.symm.toContinuousLinearMap
  let sharp : CriticalEmbedding.E A.dim ≃ₗᵢ[ℝ] StrongDual ℝ (CriticalEmbedding.E A.dim) :=
    InnerProductSpace.toDual ℝ _
  let u := sharp.symm dual
  have read (w : K) : inner ℝ (A.coordinates w) u=N.metric z (w:Vg) v := by
    calc
      _ = inner ℝ u (A.coordinates w) := real_inner_comm _ _
      _ = dual (A.coordinates w) :=
        congrArg (fun t : StrongDual ℝ (CriticalEmbedding.E A.dim) => t (A.coordinates w))
          (sharp.apply_symm_apply dual)
      _ = _ := by
        change N.metric z (A.coordinates.symm (A.coordinates w) : K) v=_
        rw [A.coordinates.symm_apply_apply]
  have unz : u≠0 := by
    intro zero
    have eqn := read q
    rw [zero,inner_zero_right] at eqn
    exact (N.positive z (P.inDomain hz) v nz).ne' eqn.symm
  obtain ⟨j,hj⟩ := signed u unz
  change 0< inner ℝ (A.coordinates (N.projectMean z (P.inDomain hz) (A.column j))) u at hj
  rw [read] at hj
  have trueRead := projected_mean_kernel_read (N:=N) (y:=z) (hy:=P.inDomain hz) (A.column j) q
  have hcol : 0<A.column j v := hj.trans_eq trueRead
  change 0<(P.menu z hz).column j v at hcol
  rw [P.menu_column z hz j] at hcol
  exact ⟨j,hcol⟩

/-- The finite, signed Haar menu pays a positive margin in the actual
prescribed norm on a compact part of its material window. The two signs
may use different harmonic sheets of the original menu. -/
theorem MaterialHaarRoom.prescribed_stress_margins (atCenter : (P.menu y P.atCenter).Signed)
    (basis : Basis (Fin n) ℝ Model) (c : M)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    ∃ O : Set Model,IsOpen O ∧ y∈O ∧ O⊆P.window ∧
    ∀ K : Set Model,IsCompact K → K⊆O →
      ∀ charts : ∀ z∈K,z∈eₙ.target ∧ eₙ.symm z∈(extChartAt IM c).source,
      ∃ κ>0,∀ z,∀ hz:z∈K,∀ Q:Old (eₙ.symm z),Q≠0 →
        let χ := originalChartTensorEquiv N.stress (charts z hz).2
        χ Q∈(N.row z).ker →
        let norm₀ := Real.sqrt (stressMetricForm g (eₙ.symm z) Q Q)
        ∃ j k : Fin P.count,κ*norm₀<N.primaryColumn z (P.sheetLaw j) (P.mark j z) (χ Q) ∧
          N.primaryColumn z (P.sheetLaw k) (P.mark k z) (χ Q)< -(κ*norm₀) := by
  classical
  obtain ⟨O,op,yo,ow,_,_,_,_,selected⟩ := P.signed_cover atCenter
  refine ⟨O,op,yo,ow,?_⟩
  intro K compact within charts
  let ref := extChartAt IM c
  have enQuad {y : Model} (hy : y∈ref.target) (v : Vg) :
      (v≠0 → 0<nominalChartEnergy basis c N.stress g (y,v)) ∧
        ∀ r : ℝ,nominalChartEnergy basis c N.stress g (y,r • v)=r*r*nominalChartEnergy basis c N.stress g (y,v) := by
    let x := ref.symm y
    have hx : x∈ref.source := ref.map_target hy
    have atPoint (u : Vg) : nominalChartEnergy basis c N.stress g (y,u)=
        stressMetricForm g x ((originalChartTensorEquiv N.stress hx).symm u) ((originalChartTensorEquiv N.stress hx).symm u) := by
      simpa only [x,ref.right_inv hy] using nominalChartEnergy_original basis c N.stress g x hx u
    rw [atPoint]
    constructor
    · intro hv
      apply stressMetricForm_pos
      exact fun hz => hv ((originalChartTensorEquiv N.stress hx).symm.injective (hz.trans (map_zero _).symm))
    · intro r
      rw [atPoint,_root_.map_smul]
      change stressMetricCLM g x (r • _) (r • _)=r*r*stressMetricCLM g x _ _
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
  let point := fun z : Model => ref (eₙ.symm z)
  let Z := K ×ˢ (Metric.sphere (0:Vg) 1)
  have cmp : IsCompact Z := compact.prod (isCompact_sphere _ _)
  have neF : (Finset.univ : Finset (Fin P.count)).Nonempty := ⟨⟨0,P.positiveCount⟩,Finset.mem_univ _⟩
  let col := fun (j : Fin P.count) z => N.primaryColumn z (P.sheetLaw j) (P.mark j z)
  let peak := fun p : Model×Vg => Finset.univ.sup' neF (fun j : Fin P.count => col j p.1 p.2)
  let en := fun p : Model×Vg => nominalChartEnergy basis c N.stress g (point p.1,p.2)
  let margin := fun p : Model×Vg => (‖N.row p.1 p.2‖+max 0 (peak p))/Real.sqrt (en p)
  have kWindow : K⊆P.window := fun _ hz => ow (within hz)
  have rowC : ContinuousOn (fun p : Model×Vg => N.row p.1 p.2) Z :=
    (N.rowSmooth.continuousOn.comp continuousOn_fst (fun _ hz => P.inDomain (kWindow hz.1))).clm_apply
      continuousOn_snd
  have peakC : ContinuousOn peak Z := ContinuousOn.finset_sup'_apply neF (fun j _ =>
    ((P.regular j).continuousOn.comp continuousOn_fst (fun _ hz => kWindow hz.1)).clm_apply continuousOn_snd)
  have ep (z : Model) (hz : z∈K) : point z∈ref.target := ref.map_source (charts z hz).2
  have cp : ContinuousOn point K := ref.continuousOn.comp
    (eₙ.continuousOn_symm.mono (fun z hz => (charts z hz).1)) (fun z hz => (charts z hz).2)
  have cE : ContinuousOn en Z := (nominalChartEnergy_continuousOn basis c N.stress g).comp
    ((cp.comp continuousOn_fst (fun _ hz => hz.1)).prodMk continuousOn_snd) (fun p hp => ⟨ep p.1 hp.1,mem_univ _⟩)
  have unitNz (p : Model×Vg) (hp : p∈Z) : p.2≠0 := by
    have one := mem_sphere_zero_iff_norm.mp hp.2
    intro zero
    exact (ne_of_lt (zero_lt_one : (0:ℝ)<1)) (by simpa only [zero,norm_zero] using one)
  have enPos (p : Model×Vg) (hp : p∈Z) : 0<en p :=
    (enQuad (ep p.1 hp.1) p.2).1 (unitNz p hp)
  have pkPos (p : Model×Vg) (hp : p∈Z) (ker₀ : p.2∈(N.row p.1).ker) : 0<peak p := by
    obtain ⟨hw,sn,_⟩ := selected p.1 (within hp.1)
    obtain ⟨j,hj⟩ := P.positive_original_column p.1 hw sn p.2 ker₀ (unitNz p hp)
    exact hj.trans_le (Finset.le_sup' _ (Finset.mem_univ j))
  have pos (p : Model×Vg) (hp : p∈Z) : 0<margin p := by
    apply div_pos _ (Real.sqrt_pos.mpr (enPos p hp))
    by_cases hit : N.row p.1 p.2=0
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) ((pkPos p hp hit).trans_le (le_max_right _ _))
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hit) (le_max_left _ _)
  have cm : ContinuousOn margin Z := (rowC.norm.add (continuousOn_const.max peakC)).div
    (Real.continuous_sqrt.comp_continuousOn cE) (fun p hp => (Real.sqrt_pos.mpr (enPos p hp)).ne')
  obtain ⟨a,ha,floor⟩ : ∃ a>0,∀ p∈Z,a<margin p := by
    by_cases available : Z.Nonempty
    · obtain ⟨b,hb,minimum⟩ := cmp.exists_isMinOn available cm
      exact ⟨margin b/2,half_pos (pos b hb),fun _ hp => (half_lt_self (pos b hb)).trans_le (minimum hp)⟩
    · exact ⟨1,zero_lt_one,fun p hp => (available ⟨p,hp⟩).elim⟩
  refine ⟨a,ha,?_⟩
  intro z hz Q nz χ null norm₀
  have read (v : Vg) (nv : v≠0) (kv : v∈(N.row z).ker) :
      ∃ i : Fin P.count, a*Real.sqrt (en (z,v))<col i z v := by
    let u := ‖v‖⁻¹ • v
    have idv : ‖v‖ • u=v := by
      change ‖v‖ • (‖v‖⁻¹ • v)=v
      rw [smul_smul,mul_inv_cancel₀ (norm_pos_iff.mpr nv).ne',one_smul]
    have ku : u∈(N.row z).ker := (N.row z).ker.smul_mem _ kv
    have pu : (z,u)∈Z := ⟨hz,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm nv)⟩
    have paid := floor (z,u) pu
    have root : 0<Real.sqrt (en (z,u)) := Real.sqrt_pos.mpr (enPos (z,u) pu)
    have live := pkPos (z,u) pu ku
    have paid' : a*Real.sqrt (en (z,u))<peak (z,u) := by
      apply (lt_div_iff₀ root).mp
      simpa only [margin,show N.row z u=0 from ku,norm_zero,zero_add,max_eq_right live.le] using paid
    obtain ⟨i,hi⟩ : ∃ i : Fin P.count,a*Real.sqrt (en (z,u))<col i z u := by
      by_contra! all
      exact paid'.not_ge (Finset.sup'_le neF _ (fun i _ => all i))
    have scaled : Real.sqrt (en (z,v)) = ‖v‖*Real.sqrt (en (z,u)) := by
      calc
        _ = Real.sqrt (en (z,‖v‖ • u)) := by rw [idv]
        _ = Real.sqrt ((‖v‖*‖v‖)*en (z,u)) := congrArg Real.sqrt
          ((enQuad (ep z hz) u).2 ‖v‖)
        _ = _ := by rw [Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self (norm_nonneg v)]
    refine ⟨i,?_⟩
    calc
      _ = ‖v‖*(a*Real.sqrt (en (z,u))) := by rw [scaled]; ring
      _ < ‖v‖*col i z u := mul_lt_mul_of_pos_left hi (norm_pos_iff.mpr nv)
      _ = col i z v := ((col i z).map_smul ‖v‖ u).symm.trans (congrArg (col i z) idv)
  have χnz : χ Q≠0 := fun h => nz (χ.injective (h.trans (map_zero χ).symm))
  obtain ⟨j,hj⟩ := read (χ Q) χnz null
  obtain ⟨k,hk⟩ := read (-(χ Q)) (neg_ne_zero.mpr χnz) ((N.row z).ker.neg_mem null)
  have match₁ : en (z,χ Q)=stressMetricForm g (eₙ.symm z) Q Q := by
    simpa only [χ.symm_apply_apply] using nominalChartEnergy_original basis c N.stress g
      (eₙ.symm z) (charts z hz).2 (χ Q)
  have match₂ : en (z,-(χ Q))=en (z,χ Q) := by
    simpa only [neg_one_smul,neg_one_mul,neg_neg,one_mul] using
      (enQuad (ep z hz) (χ Q)).2 (-1)
  rw [match₂,match₁,map_neg] at hk
  rw [match₁] at hj
  exact ⟨j,k,hj,by change col k z (χ Q)< -(a*Real.sqrt (stressMetricForm g (eₙ.symm z) Q Q)); linarith only [hk]⟩

/-- The selected singleton menu's full material forcing field in the
original compact angular source. This expression uses the original
Gram inverse and the actual row-dependent projection. -/
def MaterialHaarRoom.selectedField (C : ℝ) (H₀ : Model→StrongDual ℝ Vg) (z : Model) :
    StrongDual ℝ Vg :=
  ∑ j, (C*nativeMeanOffset P.vector (fun _=>1) j z +
    nativeMeanResponse P.vector (fun _=>1) (nativeMeanGraphRead N P.graph P.coordinates) j z (H₀ z)) •
    (N.primaryColumn z (P.sheetLaw j) (P.mark j z))

theorem MaterialHaarRoom.selectedField_read (C : ℝ) (H₀ : Model→StrongDual ℝ Vg)
    (z : Model) (hz : z∈P.window) :
    P.selectedField C H₀ z=(P.menu z hz).fullMean ((P.menu z hz).intensity C 1 (H₀ z)) := by
  classical
  let menu := P.menu z hz
  have vec : P.vector z=menu.vector := funext (P.vector_eq z hz)
  have read : nativeMeanGraphRead N P.graph P.coordinates z (H₀ z) =
      menu.coordinates (N.projectMean z (P.inDomain hz) (H₀ z)) :=
    nativeMeanGraphRead_same N P.graph P.coordinates z (P.inDomain hz) (P.inGraph hz) (H₀ z)
  change (∑ j, _ • _) = ∑ j,menu.intensity C 1 (H₀ z) j • menu.column j
  apply Finset.sum_congr rfl
  intro j _
  rw [nativeMeanResponse_apply,show menu.column j=_ from P.menu_column z hz j]
  change (C*(1^2*Real.exp (inner ℝ (P.vector z j) (matrixExponentialMomentInverse (P.vector z) 0)))+
    1^2*inner ℝ (P.vector z j) ((matrixExponentialHessian (P.vector z) 0).inverse
      (nativeMeanGraphRead N P.graph P.coordinates z (H₀ z)))) • _ = _
  rw [vec,read]
  simp only [PhysicalMeanMenu.intensity,PhysicalMeanMenu.positiveWeight,PhysicalMeanMenu.gramCoefficient,
    one_pow,one_mul]

theorem MaterialHaarRoom.selectedField_smooth (C : ℝ) (H₀ : Model→StrongDual ℝ Vg)
    (O : Set Model) (openO : IsOpen O) (sub : O⊆P.window)
    (signed : ∀ z,∀ hz:z∈O,(P.menu z (sub hz)).Signed) (trueField : ContDiffOn ℝ ∞ H₀ O) :
    ContDiffOn ℝ ∞ (P.selectedField C H₀) O := by
  classical
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
  have regular (j : Fin P.count) := (P.vector_smooth j).mono sub
  have positive (z : Model) (hz : z∈O) (u : CriticalEmbedding.E n) (hu : u≠0) :
      ∃ j,0< inner ℝ (P.vector z j) u := by
    obtain ⟨j,h⟩ := signed z hz u hu
    exact ⟨j,(P.vector_eq z (sub hz) j).symm ▸ h⟩
  have graph := (nativeMeanGraphRead_smooth N P.graph P.coordinates).mono (sub.trans P.inDomain)
  have term (j : Fin P.count) :
      ContDiffOn ℝ ∞ (fun z => (C*nativeMeanOffset P.vector (fun _=>1) j z+
        nativeMeanResponse P.vector (fun _=>1) (nativeMeanGraphRead N P.graph P.coordinates) j z (H₀ z)) •
        N.primaryColumn z (P.sheetLaw j) (P.mark j z)) O :=
    ((contDiffOn_const.mul (nativeMeanOffset_smoothOn O openO P.vector _ regular contDiffOn_const positive j)).add
      ((nativeMeanResponse_smoothOn O openO P.vector _ _ regular contDiffOn_const graph positive j).clm_apply
        trueField)).smul ((P.regular j).mono sub)
  exact ContDiffOn.sum (s:=Finset.univ) (fun j _ => term j)

/-- The selected full Haar field determines the grade-zero difference of
the same table. On each compact subset of this measured domain its actual
derivatives have one price at each requested finite order. -/
theorem MaterialHaarRoom.selected_table_zero_price
    {Θ : Type*} [MeasurableSpace Θ] {e₁ : OpenPartialHomeomorph M Model}
    {σ₁ : ℝ} {h₁ : ℕ} (D₁ : NormalMeanChart Vg h₁ Fₙ e₁ σ₁)
    (A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (sub : D₁.domain⊆P.window) (signed : ∀ z,∀ hz:z∈D₁.domain,(P.menu z (sub hz)).Signed)
    (raw : ContDiffOn ℝ ∞ (chartTensorField e₁ T.val) D₁.domain)
    (named : EqOn (D₁.primaryMeanLeadingOnChart A table T C)
      (P.selectedField C (D₁.readGlobalMeanTensor T)) D₁.domain) :
    let delta := D₁.materialMeanDifference A table T C 0
    EqOn delta (fun z => P.selectedField C (D₁.readGlobalMeanTensor T) z-D₁.readGlobalMeanTensor T z)
      D₁.domain ∧ ContDiffOn ℝ ∞ delta D₁.domain ∧
      ∀ (K : Set Model),IsCompact K→K⊆D₁.domain→∀ J:ℕ,∃ b≥0,
        ∀ z∈K,∀ k≤J,‖iteratedFDeriv ℝ k delta z‖≤b := by
  intro delta
  have hr : ContDiffOn ℝ ∞ (D₁.readGlobalMeanTensor T) D₁.domain := by
    rw [D₁.readGlobalMeanTensor_eq_fixedStressRead T]
    exact (integerFeedbackStressRead D₁.stress).contDiff.comp_contDiffOn raw
  have whole : EqOn delta
      (fun z => P.selectedField C (D₁.readGlobalMeanTensor T) z-D₁.readGlobalMeanTensor T z)
      D₁.domain := by
    intro z hz
    have h : D₁.primaryMeanLeadingOnChart A table T C z-delta z=D₁.readGlobalMeanTensor T z := by
      simpa only [NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hz] using
        (D₁.materialMeanDifference_coefficients A table T C ⟨z,hz⟩).1
    change delta z=P.selectedField C (D₁.readGlobalMeanTensor T) z-D₁.readGlobalMeanTensor T z
    rw [←named hz,←h]
    abel
  have regular : ContDiffOn ℝ ∞ delta D₁.domain :=
    ((P.selectedField_smooth C _ D₁.domain D₁.openDomain sub signed hr).sub hr).congr (fun _ hz=>whole hz)
  refine ⟨whole,regular,?_⟩
  intro K compact inDomain J
  obtain ⟨b,pos,rows⟩ := exists_compact_coefficient_jet_price (fun _ : Unit=>K) (fun _=>compact)
    (fun _=>delta) (fun _ z hz=>regular.contDiffAt (D₁.openDomain.mem_nhds (inDomain hz))) 0 J
  exact ⟨b,pos,fun z hz k hk=>by simpa only [Nat.add_zero] using rows () k hk z hz⟩

/-- The actual polynomial mark on one elected sheet, with a scalar cutoff
applied to the frequency, the two quadratic forms and the two ground vectors.
The width and the constant material weight have their original values. -/
def MaterialHaarRoom.sheetPolynomial (j : Fin P.count) (gain : ℝ)
    (p : Model × NativeMarkSource 96 (P.arity j)) (d : ℝ) :
    PolynomialMark (Fin 1) n (criticalDim n) :=
  let sheet := P.original j
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  ⟨d,1,gain • sheet.frequency p,
    gain • markHessianForm (sheet.angular.hessian p) coord Complex.imCLM,
    gain • markHessianForm (sheet.angular.hessian p) coord Complex.reCLM,
    fun _ => gain • sheet.angular.realGround 0 p,fun _ => gain • sheet.angular.realGround 1 p⟩

/-- The polynomial delivered to the plan reads this very shader at the
translated angle. The width coordinate is independent of its Gaussian data. -/
theorem MaterialHaarRoom.sheetPolynomial_parameters (j:Fin P.count) (z:Model)
    (shift:NativeMarkSource 96 (P.arity j)) (d:ℝ) :
    let mark:=P.sheetPolynomial j 1 (z,(P.original j).offset z+shift) d
    (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))=
      (P.original j).gaussianParameters z shift := by
  simp only [MaterialHaarRoom.sheetPolynomial,MaterialHaarField.gaussianParameters,one_smul]

/-- Bounds on the uncut polynomials of the chosen room, including the
actual angular support and the original map from angular increments to fields. -/
def MaterialHaarRoom.PolynomialGaussianBounds (radius «λ» value:ℝ) : Prop :=
  ∀ z∈P.window,∀ j:Fin P.count,∀ scale∈Icc 0 radius,∀ θ:body (P.sheet j) (P.arity j),∀ d:ℝ,
    let mark:=P.sheetPolynomial j 1 (z,(P.original j).offset z+scale • θ.val) d
    (∀ u:Model,«λ»*‖u‖^2≤mark.damping u u) ∧
      ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤value

/-- A single bound applies to the Gaussian tuple at every actual
positive label radius through the original book radius. -/
theorem radialGaussianParameters_norm_le {r α value:ℝ} (rpos:0≤r)
    (scale:α∈Icc 1 (1+r)) (v:RadialGaussianTuple n) (upper:‖v‖≤value) :
    ‖radialGaussianParameters n α v‖≤((1+r)+(1+r)^n)*value := by
  let a:=1+r
  have ha : 1≤a := by dsimp [a]; linarith
  have hα : 0<α := zero_lt_one.trans_le scale.1
  have one : 1≤α^n := one_le_pow₀ scale.1 n
  have sqrtOne : 1≤Real.sqrt (α^n) := by simpa using Real.sqrt_le_sqrt one
  have sqle {c:ℝ} (hc:1≤c) : Real.sqrt c≤c := by
    have sq:=Real.sq_sqrt (zero_le_one.trans hc)
    have root:=Real.sqrt_nonneg c
    nlinarith only [sq,root,hc,sq_nonneg (Real.sqrt c-1)]
  have valueNonneg := (norm_nonneg v).trans upper
  have maxGround : radialGroundGain n α≤a^n := by
    unfold radialGroundGain
    apply (div_le_iff₀ hα).mpr
    calc
      _ ≤ α^n := (sqle sqrtOne).trans (sqle one)
      _ ≤ a^n := pow_le_pow_left₀ hα.le scale.2 _
      _ ≤ a^n*α := le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans ha) _) scale.1
  have gain : ‖radialGroundGain n α‖≤a+a^n := by
    rw [Real.norm_eq_abs,abs_of_pos (radialGroundGain_pos n hα)]
    exact maxGround.trans (le_add_of_nonneg_left (zero_le_one.trans ha))
  have unit : ‖α‖≤a+a^n := by
    rw [Real.norm_eq_abs,abs_of_pos hα]
    exact scale.2.trans (le_add_of_nonneg_right (pow_nonneg (zero_le_one.trans ha) _))
  have first : ‖v.1‖≤value := (le_max_left _ _).trans upper
  have rest : ‖v.2‖≤value := (le_max_right _ _).trans upper
  have second : ‖v.2.1‖≤value := (le_max_left _ _).trans rest
  have tail : ‖v.2.2‖≤value := (le_max_right _ _).trans rest
  have third : ‖v.2.2.1‖≤value := (le_max_left _ _).trans tail
  have ground : ‖v.2.2.2‖≤value := (le_max_right _ _).trans tail
  have upper₁ {s b:ℝ} (xs:s≤a+a^n) (ys:b≤value) (pos:0≤b) :=
    mul_le_mul xs ys pos (add_nonneg (zero_le_one.trans ha) (pow_nonneg (zero_le_one.trans ha) _))
  simp only [radialGaussianParameters,Prod.norm_def,norm_smul,max_le_iff]
  exact ⟨upper₁ unit first (norm_nonneg _),upper₁ unit second (norm_nonneg _),
    upper₁ unit third (norm_nonneg _),upper₁ gain ((le_max_left _ _).trans ground) (norm_nonneg _),
    upper₁ gain ((le_max_right _ _).trans ground) (norm_nonneg _)⟩

/-- The selected radial Gaussian room retains the old positive damping
at every sampled offset. The zeroth parameter bound is paid before any
later amplitude or grade is specified. -/
theorem MaterialHaarRoom.RadialGaussianReadings.polynomial_bounds
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels)
    (window:P'.window=P.window) {radius damp value:ℝ} (cap:0<P.samplingRadius)
    (below:P.samplingRadius≤radius) (dpos:0≤damp)
    (paid:P.PolynomialGaussianBounds P.samplingRadius damp value) :
    P'.PolynomialGaussianBounds P.samplingRadius damp (((1+radius)+(1+radius)^n)*value) := by
  intro z hz label s hs θ d
  let j:=labels.symm label
  obtain ⟨l,rfl⟩:=labels.surjective label
  obtain ⟨change,bodyMap,formula⟩:=same.gaussian l
  let read:=nativeRadialSourceSplit (P.arity l) (change.symm θ.val)
  let old:(body (P.sheet l) (P.arity l)):=⟨read.1,(bodyMap θ).1⟩
  let α:=1+P.samplingRadius/2+s*read.2
  have rad : -(1/2:ℝ)≤read.2 ∧ read.2≤1/2 := (bodyMap θ).2
  have lo:=mul_le_mul_of_nonneg_left rad.1 hs.1
  have hi:=mul_le_mul_of_nonneg_left rad.2 hs.1
  have range:α∈Icc 1 (1+radius) := by
    refine ⟨?_,?_⟩ <;> dsimp only [α] <;> linarith [hs.2]
  have positive:0<α:=zero_lt_one.trans_le range.1
  let tuple := (P.original l).gaussianParameters z (s • old.val)
  have eq : (P'.original (labels l)).gaussianParameters z (s • θ.val)=
      radialGaussianParameters n α tuple := by
    have gate : 0<1+P.samplingRadius/2+
        (nativeRadialSourceSplit (P.arity l) (change.symm (s • θ.val))).2 := by
      simpa [α,read,map_smul,smul_eq_mul] using positive
    simpa only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using formula z (s • θ.val) gate
  have oldPaid:=paid z (window ▸ hz) l s hs old d
  have tupleEq:=P.sheetPolynomial_parameters l z (s • old.val) d
  have paid₀ : ‖tuple‖≤value := tupleEq ▸ oldPaid.2
  have freshEq:=(P'.sheetPolynomial_parameters (labels l) z (s • θ.val) d).trans eq
  constructor
  · intro u
    have damping:=congrArg (fun v:RadialGaussianTuple n=>v.2.1 u u) freshEq
    rw [damping]
    have oldDamp:=congrArg (fun v:RadialGaussianTuple n=>v.2.1 u u) tupleEq
    have hpaid:=oldPaid.1 u
    rw [oldDamp] at hpaid
    change damp*‖u‖^2≤α*(tuple.2.1 u u)
    exact hpaid.trans (le_mul_of_one_le_left (le_trans (mul_nonneg dpos (sq_nonneg _)) hpaid) range.1)
  · rw [freshEq]
    exact radialGaussianParameters_norm_le (cap.le.trans below) range tuple paid₀

end ReadMaterialRoom
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
