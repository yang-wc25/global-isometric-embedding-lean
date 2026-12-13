import CriticalEmbedding.Coefficients.Shape.ColumnRatios
import CriticalEmbedding.Coefficients.Shape.MomentLayouts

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

theorem OriginalTerminalTemplates.Anchors.HaarMenu.count_le
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) : P.count≤Fintype.card earlyLabel := by
  classical
  calc
    P.count = Fintype.card (Fin P.count) := (Fintype.card_fin _).symm
    _ = Fintype.card menu.active := Fintype.card_congr menu.index
    _ = menu.active.card := Fintype.card_coe _
    _ ≤ Fintype.card earlyLabel := Finset.card_le_univ _

theorem OriginalTerminalTemplates.Anchors.material_haar_room_covering_at_scale
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (O B:Set Model)
    (openO:IsOpen O) (atO:y∈O) (same:EqOn N.forcing demand O) (forceBody:B⊆O)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (graphBody:B⊆graph.domain)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (cells:∀ l:earlyLabel,(∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) →
      ∃ direction:Vg,∃ radius:ℝ,(anchors.frozen l).Box book N y direction radius ∧ B⊆Metric.ball y radius) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ B⊆P.window ∧ P.window⊆O ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P angularScale,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  classical
  let active : Finset earlyLabel := Finset.univ.filter fun l=>∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v
  have selected (l:earlyLabel) : l∈active ↔ ∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v := by
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
  obtain ⟨nullity,v₀,ker₀,unit₀⟩ := actual_full_row_unit_stress basis₀ «D» j₀ g x hx names
    (N.row y) (N.onto y atN)
  obtain ⟨l₀,hit₀⟩ := select v₀ ker₀ unit₀
  letI : Nonempty active := ⟨⟨l₀,(selected l₀).mpr ⟨v₀,ker₀,unit₀,hit₀⟩⟩⟩
  let count := Fintype.card active
  let idx : Fin count ≃ active := (Fintype.equivFin active).symm
  have find (v:Vg) (ker:v∈(N.row y).ker) (unit:unitOn v) :
      ∃ j:Fin count,validLabel (idx j).val v := by
    obtain ⟨l,hit⟩ := select v ker unit
    let label:active := ⟨l,(selected l).mpr ⟨v,ker,unit,hit⟩⟩
    exact ⟨idx.symm label,by simpa only [Equiv.apply_symm_apply] using hit⟩
  choose direction rad box contains using fun j:Fin count =>
    cells (idx j).val ((selected (idx j).val).mp (idx j).property)
  have paid (j:Fin count) := (anchors.frozen (idx j).val).haar_gaussian_field_with_pair_at_scale (registry:=book) (N:=N)
    metricPos stressEq isHaar compact mass y (direction j) (rad j) (box j) angularScale positiveScale atMost
  let field (j:Fin count) := (paid j).2.1.choose
  let coordI : (N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E n := by
    let e := (stdOrthonormalBasis ℝ (N.row y).ker).repr
    exact (congrArg (fun k=>(N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E k) nullity).mp e
  let W := (O∩graph.domain)∩⋂ j:Fin count,Metric.ball y (rad j)
  have opened : IsOpen W :=
    (openO.inter graph.isOpen_domain).inter (isOpen_iInter_of_finite fun _=>Metric.isOpen_ball)
  have yc : y∈W := ⟨⟨atO,graph.center_mem⟩,mem_iInter.mpr fun j=>Metric.mem_ball_self (box j).1⟩
  have into (j:Fin count) : W⊆Metric.ball y (rad j) := fun _ h=>mem_iInter.mp h.2 j
  let P : MaterialHaarRoom (laws i) (bodies i) N y :=
    { count:=count,positiveCount:=Fintype.card_pos,sheet:=fun j=>fixedSheet (idx j).val,
      arity:=fun j=>fixedArity (idx j).val,mark:=fun j=>(anchors.frozen (idx j).val).haarMarkAtScale (registry:=book) (N:=N) angularScale,
      graph:=graph,coordinates:=coordI.toContinuousLinearEquiv,window:=W,openWindow:=opened,atCenter:=yc,
      basis:=eb,samplingRadius:=angularScale,radius_pos:=positiveScale,
      original:=fun j=>{
        anchor:=(field j).anchor,frequency:=(field j).frequency,
        angular:=(field j).angular,offset:=(field j).offset,offsetSmooth:=(field j).offsetSmooth.mono (into j),
        inside:=fun z hz t=>(field j).inside z (into j hz) t,
        realizes:=fun z hz t=>(field j).realizes z (into j hz) t},
      inGraph:=fun _ h=>h.1.2,inDomain:=fun _ h=>graphInside h.1.2,mass:=fun j=>(paid j).1,
      integrable:=fun z hz j=>((paid j).2.2.2 z (into j hz)).1,
      regular:=fun j=>(paid j).2.2.1.mono (into j) }
  refine ⟨P,rfl,fun z hz=>⟨⟨forceBody hz,graphBody hz⟩,mem_iInter.mpr fun j=>contains j hz⟩,
    fun _ hz=>hz.1.1,fun _ hz=>same hz.1.1,?_,?_⟩
  · apply physical_menu_signed_of_unit_stresses (P.menu y P.atCenter) j₀ g x hx
    intro v ker unit
    obtain ⟨j,live,within,_,d₁,checked⟩ := find v ker unit
    have charged := (anchors.frozen (idx j).val).haar_gaussian_field_and_ratio_at_scale (registry:=book) (N:=N)
      metricPos stressEq isHaar compact mass y v d₁ checked angularScale positiveScale atMost
    have signed := ((charged.2.2.2 y (Metric.mem_ball_self checked.1)).2 v (Metric.mem_ball_self checked.1)).2
    refine ⟨j,?_⟩
    rw [P.menu_column y P.atCenter]
    simpa using signed
  · let menu : anchors.HaarMenu hx stamp kernel frames P angularScale :=
      {active:=active,index:=idx,order_eq:=HEq.rfl,selected:=selected,hits:=find,radius:=rfl,scale_le:=atMost,
            basis_eq:=rfl,sheet_eq:=fun _=>rfl,arity_eq:=fun _=>rfl,mark_eq:=fun _=>HEq.rfl,
            gaussian_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.1 z hz)),
            ratio_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.2.1 z hz)),
            pair_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.2.2 z hz)),
            column_eq:=fun _ _=>rfl,coordinates_norm:=fun u=>coordI.symm.norm_map u,
            center_projection:=proj,inclusion_bound:=fun z hz=>inclusion z hz.1.2}
    exact ⟨menu,⟨{
      forcingDomain:=O,open_forcing:=openO,center:=atO,forcing_eq:=same,
      direction:=direction,radius:=rad,box:=box,window_eq:=rfl}⟩⟩

private theorem OriginalTerminalTemplates.Anchors.material_haar_room_covering
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (O B:Set Model)
    (openO:IsOpen O) (atO:y∈O) (same:EqOn N.forcing demand O) (forceBody:B⊆O)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (graphBody:B⊆graph.domain)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (cells:∀ l:earlyLabel,(∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) →
      ∃ direction:Vg,∃ radius:ℝ,(anchors.frozen l).Box book N y direction radius ∧ B⊆Metric.ball y radius) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ B⊆P.window ∧ P.window⊆O ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  exact anchors.material_haar_room_covering_at_scale (N:=N) hx stamp kernel frames metricPos
    stressEq isHaar compact mass r (δpos.trans_le δsmall) le_rfl atN demand O B openO atO same
    forceBody graph graphInside proj inclusion graphBody select cells

/-- The labels are indexed before the row is reached. At the first
choice of a physical menu, select the active subset of these labels.
Multiple stress tests selecting one label read its identical frozen
angular function. No choice of a representative stress renames it. -/
theorem OriginalTerminalTemplates.Anchors.material_haar_room_with_window
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  classical
  obtain ⟨O,same,openO,atO⟩ := mem_nhds_iff.mp force
  obtain ⟨graph,graphInside,proj,inclusion⟩ := exists_normalized_mean_kernel_graph N y atN
  have cells (l:earlyLabel) (selected:∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) :
      ∃ v:Vg,∃ s:ℝ,(anchors.frozen l).Box book N y v s ∧ (∅:Set Model)⊆Metric.ball y s := by
    obtain ⟨v,_,_,_,_,_,s,box⟩ := selected
    exact ⟨v,s,box,empty_subset _⟩
  obtain ⟨P,_,_,_,pay,signed,menu,receipt⟩ := anchors.material_haar_room_covering
    (N:=N) hx stamp kernel frames metricPos stressEq isHaar compact mass atN demand O ∅
    openO atO same (empty_subset _) graph graphInside proj inclusion (empty_subset _) select cells
  exact ⟨P,pay,signed,menu,receipt⟩

/-- Select the actual finite Haar menu on a specified material ball.
Every active angular field is certified throughout the ball before it
enters the plan. Its graph is the supplied normalized kernel graph. -/
theorem OriginalTerminalTemplates.Anchors.material_haar_room_on_ball_at_scale
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg)
    (s:ℝ) (hs:0<s) (small:s≤r) (force:EqOn N.forcing demand (Metric.ball y s))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y s⊆graph.domain)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    («near»:∀ z∈Metric.ball y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤r)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (registered:∀ (l:earlyLabel) (v:Vg),validLabel l v →
      ∃ live:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ mem:live∈(anchors.family i true l.1).window l.2,
        (anchors.matched l live mem).nominalJetPair book=nominal) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y s ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P angularScale,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  have cells (l:earlyLabel) (sel:∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) :
      ∃ dir:Vg,∃ t:ℝ,(anchors.frozen l).Box book N y dir t ∧ Metric.ball y s⊆Metric.ball y t := by
    obtain ⟨v,_,_,hit⟩ := sel
    obtain ⟨live,mem,pair⟩ := registered l v hit
    refine ⟨live.val.1.2,s,anchors.frozen_box_on_ball l live mem N y s hs small (fit.trans graphInside) ?_,
      Subset.rfl⟩
    intro z hz
    change _root_.Dist.dist (N.row z,fderiv ℝ N.row z) ((anchors.matched l live mem).nominalJetPair book)≤r
    rw [pair]
    exact «near» z hz
  obtain ⟨P,gp,within,sub,forcing,signed,menu,receipt⟩ := anchors.material_haar_room_covering_at_scale
    (N:=N) hx stamp kernel frames metricPos stressEq isHaar compact mass angularScale positiveScale atMost atN demand
    (Metric.ball y s) (Metric.ball y s) Metric.isOpen_ball (Metric.mem_ball_self hs) force
    Subset.rfl graph graphInside proj inclusion fit select cells
  exact ⟨P,gp,Subset.antisymm sub within,forcing,signed,menu,receipt⟩

theorem OriginalTerminalTemplates.Anchors.material_haar_room_on_ball
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg)
    (s:ℝ) (hs:0<s) (small:s≤r) (force:EqOn N.forcing demand (Metric.ball y s))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y s⊆graph.domain)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    («near»:∀ z∈Metric.ball y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤r)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (registered:∀ (l:earlyLabel) (v:Vg),validLabel l v →
      ∃ live:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ mem:live∈(anchors.family i true l.1).window l.2,
        (anchors.matched l live mem).nominalJetPair book=nominal) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y s ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  exact anchors.material_haar_room_on_ball_at_scale (N:=N) hx stamp kernel frames metricPos
    stressEq isHaar compact mass r (δpos.trans_le δsmall) le_rfl atN demand s hs small force
    graph graphInside proj inclusion fit nominal «near» select registered

theorem OriginalTerminalTemplates.Anchors.material_haar_room
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ Nonempty (anchors.HaarMenu hx stamp kernel frames P) := by
  obtain ⟨P,same,signed,menu,_⟩ := anchors.material_haar_room_with_window (N:=N) hx stamp kernel frames
    metricPos stressEq isHaar compact mass atN demand force select
  exact ⟨P,same,signed,⟨menu⟩⟩

include hh rawSmooth in
/-- The reached material slot selects a subset of the early labels before constructing its Haar room. -/
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_with_window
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
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  apply anchors.material_haar_room_with_window (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    atN demand force
  intro v null unit
  obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
  obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
  exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress «near»

include hh rawSmooth in
/-- Buy a reached room on the specified ball using the full measured pair
throughout it and the same original angular kernel at its center. -/
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_on_ball_at_scale
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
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
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (t:ℝ) (ht:0<t) (small:t≤r)
    (force:EqOn N.forcing demand (Metric.ball y t))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y t⊆graph.domain)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:∀ z∈Metric.ball y t,_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P angularScale,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  let nominal:=(originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
  apply anchors.material_haar_room_on_ball_at_scale (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    angularScale positiveScale atMost atN demand t ht small force graph graphInside proj inclusion fit nominal (fun z hz=>(«near» z hz).le)
  · intro v null unit
    obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
    obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
    exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress («near» y (Metric.mem_ball_self ht))
  · intro l v hit
    obtain ⟨live,mem,physical,_⟩ := hit
    refine ⟨live,mem,?_⟩
    exact OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      (anchors.matched l live mem) v physical

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_on_ball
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
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (t:ℝ) (ht:0<t) (small:t≤r)
    (force:EqOn N.forcing demand (Metric.ball y t))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y t⊆graph.domain)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:∀ z∈Metric.ball y t,_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  let nominal:=(originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
  apply anchors.material_haar_room_on_ball (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    atN demand t ht small force graph graphInside proj inclusion fit nominal (fun z hz=>(«near» z hz).le)
  · intro v null unit
    obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
    obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
    exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress («near» y (Metric.mem_ball_self ht))
  · intro l v hit
    obtain ⟨live,mem,physical,_⟩ := hit
    refine ⟨live,mem,?_⟩
    exact OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      (anchors.matched l live mem) v physical

include hh rawSmooth in
/-- The prescribed forcing plateau and its purchased kernel graph define the first Haar room on the same ball. -/
theorem OriginalTerminalTemplates.Anchors.reached_first_room_of_plateau_at_scale (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r)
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
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (field:Model→Vg→L[ℝ]CriticalEmbedding.E qFrame)
    (metAt:N.metric y=met) (row:N.row y=field y) (jet:fderiv ℝ N.row y=fderiv ℝ field y)
    (nodes:OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx
      (field y) (fderiv ℝ field y))
    (demand:Model→StrongDual ℝ Vg) (t δread:ℝ) (ht:0<t) (small:2*t≤r) (readCap:δread≤r)
    (force:∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] demand)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (fit:Metric.closedBall y (2*t)⊆graph.domain) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2)
    («near»:∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δread) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P angularScale,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  have extend:t≤2*t:=by linarith only [ht]
  have atN:y∈N.domain:=graphInside (fit (Metric.mem_closedBall_self (ht.le.trans extend)))
  have hits := OriginalTrueKernelNodes.normal_mean_rooms_at
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh)
    (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    j₀ basis₀ met eb chart laws bodies r i x hx N y atN field stressEq metAt row jet nodes
  have inner:Metric.ball y t⊆Metric.closedBall y (2*t):=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall extend)
  exact anchors.reached_material_haar_room_on_ball_at_scale
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx angularScale hscale.1 hscale.2 a charts center hy actual solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth metricPos stressEq isHaar compact mass
    atN demand t ht (extend.trans small) (fun z hz=>(force z (Metric.ball_subset_closedBall hz)).eq_of_nhds)
    graph graphInside proj inclusion (inner.trans fit) hits (fun z hz=>(«near» z (inner hz)).trans_le readCap)

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_first_room_of_plateau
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
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (field:Model→Vg→L[ℝ]CriticalEmbedding.E qFrame)
    (metAt:N.metric y=met) (row:N.row y=field y) (jet:fderiv ℝ N.row y=fderiv ℝ field y)
    (nodes:OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx
      (field y) (fderiv ℝ field y))
    (demand:Model→StrongDual ℝ Vg) (t δread:ℝ) (ht:0<t) (small:2*t≤r) (readCap:δread≤r)
    (force:∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] demand)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (fit:Metric.closedBall y (2*t)⊆graph.domain) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2)
    («near»:∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δread) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) :=
  anchors.reached_first_room_of_plateau_at_scale (N:=N)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx r ⟨δpos.trans_le δsmall,le_rfl⟩ a charts center hy actual solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth metricPos stressEq isHaar compact mass field metAt row jet nodes
    demand t δread ht small readCap force graph fit graphInside proj inclusion «near»

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The initial amplitude is selected from the funded atlas, two row
bounds and the frame bounds. The same entry covers both displaced
bands, the kernel graph and the Taylor width of the physical atlas. -/
theorem FundedPolarChartCover.initial_gaussian_flight_threshold
    (J:ℕ) (rowLow rowHigh frameFirst frameHigh K limit η b:ℝ)
    (frameFirstNonneg:0≤frameFirst) (frameHighNonneg:0≤frameHigh)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let fee:=1+|rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512| + |rowHigh|
    let motion:=min η (min limit ((1/8)/(1+|K|)))
    ∃ entry>0,entry≤1 ∧ ∀ (blocks:PhysicalTransferBlocks atlas)
      (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1)
      (F₀:M→Target) (μ:ℝ) (state:State),
      PhysicalIterationStandard atlas centers width small blocks.block g F₀ ((width:ℝ)*μ) 0 state →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let β:=state.width*state.amplitude^(blocks.block 0).ε
      let u:=β*state.amplitude^(blockExponent 0/1024)
      0<u ∧ 4*u≤β ∧ 2*β≤atlas.radius ∧
      ∀ (par:PhysicalFeedbackParameters n 0) (z:ℝ),sampledFeedbackBand true par z →
        let d:=b*Real.sqrt (state.amplitude^z)
        0<d ∧ 2*d≤u ∧ 2*d≤1 ∧
        fee*((2*d)/u)≤motion ∧ frameFirst*(2*d)≤η ∧ (1+frameHigh)*((2*d)/u)≤min 1 η ∧
        ∀ a∈rooms.centers,let i:=rooms.chart a
          let point:=fun v:Model => centers i+(width:ℝ) • v
          let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
          ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
            Metric.closedBall y (4*u)⊆point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a/4) ∧
            Metric.closedBall y (4*u)⊆atlas.observationSet centers width i∩(native.chart i).target := by
  classical
  intro κ fee motion
  obtain ⟨gap,gapPos,geometry⟩:=rooms.native_interpolation_collars
  let α:ℝ:=blockExponent 0/1024
  let gain:=physicalFeedbackMargin 0-α-blockExponent 0/512
  let roomFee:=min (gap/4) ((1:ℝ)/4)
  have alphaPos:0<α:=div_pos (blockExponent_pos 0) (by norm_num)
  have gainPos:0<gain:=by
    dsimp only [gain,α,physicalFeedbackMargin]
    linarith only [blockExponent_pos 0]
  have roomPos:0<roomFee:=lt_min (div_pos gapPos (by norm_num)) (by norm_num)
  have motionPos:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have feeOne:1≤fee:=by
    dsimp only [fee]
    linarith only [abs_nonneg (rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512),
      abs_nonneg rowHigh]
  have doublePos:0<2*b:=mul_pos (by norm_num) bPos
  have rowNonneg:0≤(2*b)*fee:=mul_nonneg doublePos.le (zero_le_one.trans feeOne)
  have frameNonneg:0≤(2*b)*(1+frameHigh):=
    mul_nonneg doublePos.le (add_nonneg zero_le_one frameHighNonneg)
  obtain ⟨atlasCap,atlasPos,atlasOne,taylor⟩:=atlasTaylorWidth_threshold atlas.radius_pos
    (div_pos (blockExponent_pos 0) (by norm_num : 0<(2048:ℝ)))
  obtain ⟨frameCap,framePos,radii⟩:=feedback_flight_radius_cap 0 (2*b) frameFirst gap
    (min 1 η) doublePos frameFirstNonneg gapPos (lt_min zero_lt_one etaPos)
  let collarCap:=fixedSourceThreshold 1 α roomFee
  let rowCap:=fixedSourceThreshold ((2*b)*fee) gain (min motion 1)
  let highCap:=fixedSourceThreshold ((2*b)*(1+frameHigh)) gain (min 1 η)
  have pC:0<collarCap:=(fixedSourceThreshold_spec (by norm_num : 0≤(1:ℝ)) alphaPos roomPos).1
  have pR:0<rowCap:=(fixedSourceThreshold_spec rowNonneg gainPos (lt_min motionPos zero_lt_one)).1
  have pH:0<highCap:=(fixedSourceThreshold_spec frameNonneg gainPos (lt_min zero_lt_one etaPos)).1
  let entry:=min atlasCap (min collarCap (min rowCap (min frameCap highCap)))
  refine ⟨entry,lt_min atlasPos (lt_min pC (lt_min pR (lt_min framePos pH))),
    (min_le_left _ _).trans atlasOne,?_⟩
  intro blocks centers width small F₀ μ state standard exponent under β u
  have hAtlas:=under.trans (min_le_left _ _)
  have afterAtlas:=under.trans (min_le_right _ _)
  have hCollar:=afterAtlas.trans (min_le_left _ _)
  have afterCollar:=afterAtlas.trans (min_le_right _ _)
  have hRow:=afterCollar.trans (min_le_left _ _)
  have bothFrame:=afterCollar.trans (min_le_right _ _)
  have hFrame:=bothFrame.trans (min_le_left _ _)
  have hHigh:=bothFrame.trans (min_le_right _ _)
  have betaPos:0<β:=mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have betaOne:β≤1:=by
    dsimp only [β]
    apply (mul_le_of_le_one_right state.width_pos.le _).trans state.width_le_one
    rw [exponent]
    exact Real.rpow_le_one state.positive.le state.small.le (div_nonneg (blockExponent_pos 0).le (by norm_num))
  have uPos:0<u:=mul_pos betaPos (Real.rpow_pos_of_pos state.positive _)
  have fraction:state.amplitude^α≤roomFee:=by
    simpa only [one_mul] using native_interpolation_buffer_fee (w:=1) state.positive le_rfl
      (blockExponent_pos 0) roomPos hCollar
  have internal:4*u≤β:=by
    have q:=mul_le_mul_of_nonneg_left (fraction.trans (min_le_right _ _)) betaPos.le
    change 4*(β*state.amplitude^α)≤β
    linarith only [q]
  have room:4*u≤gap:=by
    have q:β*state.amplitude^α≤gap/4:=
      (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) betaOne).trans
        (fraction.trans (min_le_left _ _))
    change 4*(β*state.amplitude^α)≤gap
    linarith only [q]
  have atlasWidth:2*β≤atlas.radius:=by
    dsimp only [β]
    rw [exponent]
    exact (taylor state.amplitude state.width state.positive hAtlas state.width_pos state.width_le_one).2.2
  refine ⟨uPos,internal,atlasWidth,?_⟩
  intro par z band d
  obtain ⟨_,_,_,_,rootPos,_,_,_,_,pay⟩:=native_flight_interpolation_window standard exponent par z band.floor
  have dPos:0<d:=mul_pos bPos rootPos
  have frame:=radii state.positive state.small.le hFrame band.floor
  have eqD:(2*b)*Real.sqrt (state.amplitude^z)=2*d:=by dsimp only [d];ring
  have rowFee:fee*((2*d)/u)≤min motion 1:=by
    calc fee*((2*d)/u)=((2*b)*fee)*(Real.sqrt (state.amplitude^z)/u):=by dsimp only [d];ring
         _≤min motion 1:=pay _ rowNonneg _ (lt_min motionPos zero_lt_one) hRow
  have highFee:(1+frameHigh)*((2*d)/u)≤min 1 η:=by
    calc (1+frameHigh)*((2*d)/u)=((2*b)*(1+frameHigh))*(Real.sqrt (state.amplitude^z)/u):=by dsimp only [d];ring
         _≤min 1 η:=pay _ frameNonneg _ (lt_min zero_lt_one etaPos) hHigh
  have inside:2*d≤u:=(div_le_one uPos).mp
    ((le_mul_of_one_le_left (div_nonneg (by positivity) uPos.le) feeOne).trans
      (rowFee.trans (min_le_right _ _)))
  refine ⟨dPos,inside,eqD ▸ frame.2.1,rowFee.trans (min_le_left _ _),
    eqD ▸ frame.2.2.2.trans (min_le_right _ _),highFee,?_⟩
  intro a ha i point native y hy
  obtain ⟨_,_,observations,full⟩:=geometry a ha centers width small
  exact ⟨full (4*u) room y hy,(full (4*u) room y hy).trans observations⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
theorem FundedPolarChartCover.integral_gaussian_flight_threshold (stage:ℕ)
    (J:ℕ) (rowLow rowHigh frameFirst frameHigh K limit η b:ℝ)
    (frameFirstNonneg:0≤frameFirst) (frameHighNonneg:0≤frameHigh)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let fee:=1+|rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512| + |rowHigh|
    let motion:=min η (min limit ((1/8)/(1+|K|)))
    ∃ entry>0,entry≤1 ∧ ∀ (blocks:PhysicalTransferBlocks atlas)
      (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1)
      (F₀:M→Target) (μ:ℝ) (state:State),
      PhysicalIterationStandard atlas centers width small blocks.block g F₀ ((width:ℝ)*μ) stage state →
      (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
      let β:=state.width*state.amplitude^(blocks.block stage).ε
      let u:=β*state.amplitude^(blockExponent stage/1024)
      0<u ∧ 4*u≤β ∧ 2*β≤atlas.radius ∧
      ∀ (par:PhysicalFeedbackParameters n stage) (z:ℝ),sampledFeedbackBand true par z →
        let d:=b*Real.sqrt (state.amplitude^z)
        0<d ∧ 2*d≤u ∧ 2*d≤1 ∧
        fee*((2*d)/u)≤motion ∧ frameFirst*(2*d)≤η ∧ (1+frameHigh)*((2*d)/u)≤min 1 η ∧
        ∀ a∈rooms.centers,let i:=rooms.chart a
          let point:=fun v:Model => centers i+(width:ℝ) • v
          let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
          ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
            Metric.closedBall y (4*u)⊆point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a/4) ∧
            Metric.closedBall y (4*u)⊆atlas.observationSet centers width i∩(native.chart i).target := by
  classical
  intro κ fee motion
  obtain ⟨gap,gapPos,geometry⟩:=rooms.native_interpolation_collars
  let α:ℝ:=blockExponent stage/1024
  let gain:=physicalFeedbackMargin stage-α-blockExponent stage/512
  let roomFee:=min (gap/4) ((1:ℝ)/4)
  have alphaPos:0<α:=div_pos (blockExponent_pos stage) (by norm_num)
  have gainPos:0<gain:=by
    dsimp only [gain,α,physicalFeedbackMargin]
    linarith only [blockExponent_pos stage]
  have roomPos:0<roomFee:=lt_min (div_pos gapPos (by norm_num)) (by norm_num)
  have motionPos:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have feeOne:1≤fee:=by
    dsimp only [fee]
    linarith only [abs_nonneg (rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512),
      abs_nonneg rowHigh]
  have doublePos:0<2*b:=mul_pos (by norm_num) bPos
  have rowNonneg:0≤(2*b)*fee:=mul_nonneg doublePos.le (zero_le_one.trans feeOne)
  have frameNonneg:0≤(2*b)*(1+frameHigh):=
    mul_nonneg doublePos.le (add_nonneg zero_le_one frameHighNonneg)
  obtain ⟨atlasCap,atlasPos,atlasOne,taylor⟩:=atlasTaylorWidth_threshold atlas.radius_pos
    (div_pos (blockExponent_pos stage) (by norm_num : 0<(2048:ℝ)))
  obtain ⟨frameCap,framePos,radii⟩:=feedback_flight_radius_cap stage (2*b) frameFirst gap
    (min 1 η) doublePos frameFirstNonneg gapPos (lt_min zero_lt_one etaPos)
  let collarCap:=fixedSourceThreshold 1 α roomFee
  let rowCap:=fixedSourceThreshold ((2*b)*fee) gain (min motion 1)
  let highCap:=fixedSourceThreshold ((2*b)*(1+frameHigh)) gain (min 1 η)
  have pC:0<collarCap:=(fixedSourceThreshold_spec (by norm_num : 0≤(1:ℝ)) alphaPos roomPos).1
  have pR:0<rowCap:=(fixedSourceThreshold_spec rowNonneg gainPos (lt_min motionPos zero_lt_one)).1
  have pH:0<highCap:=(fixedSourceThreshold_spec frameNonneg gainPos (lt_min zero_lt_one etaPos)).1
  let entry:=min atlasCap (min collarCap (min rowCap (min frameCap highCap)))
  refine ⟨entry,lt_min atlasPos (lt_min pC (lt_min pR (lt_min framePos pH))),
    (min_le_left _ _).trans atlasOne,?_⟩
  intro blocks centers width small F₀ μ state standard exponent under β u
  have hAtlas:=under.trans (min_le_left _ _)
  have afterAtlas:=under.trans (min_le_right _ _)
  have hCollar:=afterAtlas.trans (min_le_left _ _)
  have afterCollar:=afterAtlas.trans (min_le_right _ _)
  have hRow:=afterCollar.trans (min_le_left _ _)
  have bothFrame:=afterCollar.trans (min_le_right _ _)
  have hFrame:=bothFrame.trans (min_le_left _ _)
  have hHigh:=bothFrame.trans (min_le_right _ _)
  have betaPos:0<β:=mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have betaOne:β≤1:=by
    dsimp only [β]
    apply (mul_le_of_le_one_right state.width_pos.le _).trans state.width_le_one
    rw [exponent]
    exact Real.rpow_le_one state.positive.le state.small.le (div_nonneg (blockExponent_pos stage).le (by norm_num))
  have uPos:0<u:=mul_pos betaPos (Real.rpow_pos_of_pos state.positive _)
  have fraction:state.amplitude^α≤roomFee:=by
    simpa only [one_mul] using native_interpolation_buffer_fee (w:=1) state.positive le_rfl
      (blockExponent_pos stage) roomPos hCollar
  have internal:4*u≤β:=by
    have q:=mul_le_mul_of_nonneg_left (fraction.trans (min_le_right _ _)) betaPos.le
    change 4*(β*state.amplitude^α)≤β
    linarith only [q]
  have room:4*u≤gap:=by
    have q:β*state.amplitude^α≤gap/4:=
      (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) betaOne).trans
        (fraction.trans (min_le_left _ _))
    change 4*(β*state.amplitude^α)≤gap
    linarith only [q]
  have atlasWidth:2*β≤atlas.radius:=by
    dsimp only [β]
    rw [exponent]
    exact (taylor state.amplitude state.width state.positive hAtlas state.width_pos state.width_le_one).2.2
  refine ⟨uPos,internal,atlasWidth,?_⟩
  intro par z band d
  obtain ⟨_,_,_,_,rootPos,_,_,_,_,pay⟩:=native_flight_interpolation_window standard exponent par z band.floor
  have dPos:0<d:=mul_pos bPos rootPos
  have frame:=radii state.positive state.small.le hFrame band.floor
  have eqD:(2*b)*Real.sqrt (state.amplitude^z)=2*d:=by dsimp only [d];ring
  have rowFee:fee*((2*d)/u)≤min motion 1:=by
    calc fee*((2*d)/u)=((2*b)*fee)*(Real.sqrt (state.amplitude^z)/u):=by dsimp only [d];ring
         _≤min motion 1:=pay _ rowNonneg _ (lt_min motionPos zero_lt_one) hRow
  have highFee:(1+frameHigh)*((2*d)/u)≤min 1 η:=by
    calc (1+frameHigh)*((2*d)/u)=((2*b)*(1+frameHigh))*(Real.sqrt (state.amplitude^z)/u):=by dsimp only [d];ring
         _≤min 1 η:=pay _ frameNonneg _ (lt_min zero_lt_one etaPos) hHigh
  have inside:2*d≤u:=(div_le_one uPos).mp
    ((le_mul_of_one_le_left (div_nonneg (by positivity) uPos.le) feeOne).trans
      (rowFee.trans (min_le_right _ _)))
  refine ⟨dPos,inside,eqD ▸ frame.2.1,rowFee.trans (min_le_left _ _),
    eqD ▸ frame.2.2.2.trans (min_le_right _ _),highFee,?_⟩
  intro a ha i point native y hy
  obtain ⟨_,_,observations,full⟩:=geometry a ha centers width small
  exact ⟨full (4*u) room y hy,(full (4*u) room y hy).trans observations⟩

#print axioms FundedPolarChartCover.integral_gaussian_flight_threshold

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The tests on a first state are made on the purchased atlas. Both feedback
bands use the same interpolation and observation collars. -/
def FundedPolarChartCover.InitialFlightAt
    (J:ℕ) (rowLow rowHigh frameFirst frameHigh K limit η b entry:ℝ) : Prop :=
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let fee:=1+|rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512| + |rowHigh|
    let motion:=min η (min limit ((1/8)/(1+|K|)))
    ∀ (blocks:PhysicalTransferBlocks atlas)
      (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1)
      (F₀:M→Target) (μ:ℝ) (state:State),
      PhysicalIterationStandard atlas centers width small blocks.block g F₀ ((width:ℝ)*μ) 0 state →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let β:=state.width*state.amplitude^(blocks.block 0).ε
      let u:=β*state.amplitude^(blockExponent 0/1024)
      0<u ∧ 4*u≤β ∧ 2*β≤atlas.radius ∧
      ∀ (par:PhysicalFeedbackParameters n 0) (z:ℝ),sampledFeedbackBand true par z →
        let d:=b*Real.sqrt (state.amplitude^z)
        0<d ∧ 2*d≤u ∧ 2*d≤1 ∧
        fee*((2*d)/u)≤motion ∧ frameFirst*(2*d)≤η ∧ (1+frameHigh)*((2*d)/u)≤min 1 η ∧
        ∀ a∈rooms.centers,let i:=rooms.chart a
          let point:=fun v:Model => centers i+(width:ℝ) • v
          let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
          ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
            Metric.closedBall y (4*u)⊆point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a/4) ∧
            Metric.closedBall y (4*u)⊆atlas.observationSet centers width i∩(native.chart i).target

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Buy the interpolation collar, the relative-frame entry and both physical
scales before the held curvature. The first standard state later uses this
entry on the actual installed map. -/
theorem FundedPolarChartCover.initial_affine_flight_purchase
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ valueCost firstCost K limit η b:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low) (hu:0≤U₀) (hc:0≤valueCost)
    (hf:0≤firstCost) (hk:0≤K) (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,
    ∃ entry>0,entry≤1 ∧ entry≤firstRelativeFrameEntry n (criticalDim n) L₀ a₀ Λ b hα bPos ∧
      rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit η b entry ∧
      InitialAffineFlightPrices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
        m₀ (J+513) L₀ a₀ bill low U₀ valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ := by
  obtain ⟨r₁,r₁pos,r₂,r₂pos,f₁,f₁pos,f₂,f₂pos,Λ,nonneg,fields⟩:=
    initial_elected_affine_row_frame_prices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      m₀ (J+513) a₀ L₀ bill low U₀ valueCost firstCost K hα hb hl hu hc hf hk
  obtain ⟨collar,collarPos,collarOne,across⟩:=rooms.initial_gaussian_flight_threshold (g:=g)
    J r₁ r₂ f₁ f₂ K limit η b f₁pos.le f₂pos.le limitPos etaPos bPos
  let frameEntry:=firstRelativeFrameEntry n (criticalDim n) L₀ a₀ Λ b hα bPos
  have framePos:0<frameEntry:=(firstRelativeFrameEntry_spec n (criticalDim n) L₀ a₀ Λ b hα bPos).1
  refine ⟨r₁,r₁pos,r₂,r₂pos,f₁,f₁pos,f₂,f₂pos,Λ,nonneg,min collar frameEntry,
    lt_min collarPos framePos,(min_le_left _ _).trans collarOne,min_le_right _ _,?_,fields⟩
  intro κ fee motion blocks centers width small F₀ μ state standard exponent used
  exact across blocks centers width small F₀ μ state standard exponent (used.trans (min_le_left _ _))


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence in
theorem first_flight_field_slice {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (field:Model→X→L[ℝ]Y) (y:Model) (J:ℕ)
    (w u t:Installation.FiniteInstallationFamily.Scale) (tu:(t:ℝ)≤u) (uw:(u:ℝ)≤w) (C A η:ℝ)
    (smooth:ContDiffOn ℝ ∞ field (Metric.ball y (4*(u:ℝ))))
    (high:WeightedJetBound (max 1 J) w (Metric.ball y (4*(u:ℝ))) field C)
    (base:‖field y‖≤A) (hη:0<η) (fee:(1+C)*((t:ℝ)/(u:ℝ))≤η) :
    (∀z∈Metric.closedBall y (t:ℝ),‖field z-field y‖≤η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) field (A+η) := by
  have into:Metric.closedBall y (u:ℝ)⊆Metric.ball y (4*(u:ℝ)):=by
    intro z hz
    exact lt_of_le_of_lt (show _root_.Dist.dist z y≤(u:ℝ) from hz) (by linarith only [u.property])
  have fine:WeightedJetBound (max 1 J) w (Metric.closedBall y (u:ℝ)) field C:=
    ⟨high.1,fun k hk z hz=>high.2 k hk z (into hz)⟩
  have denom:0<1+C:=by linarith only [high.1]
  have paid:(1+C)*((t:ℝ)/(w:ℝ))≤η:=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left t.property.le u.property uw) denom.le).trans fee
  have last:(t:ℝ)≤η*(w:ℝ)/(1+C):=by
    apply (le_div_iff₀ denom).2
    apply (div_le_iff₀ w.property).mp
    calc
      (t:ℝ)*(1+C)/(w:ℝ)=(1+C)*((t:ℝ)/(w:ℝ)):=by ring
      _≤η:=paid
  exact (normal_row_price_on_refined_ball field y J w (u:ℝ) u.property C fine
    (fun z hz=>(smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (into hz))).differentiableAt (by simp))
    A η base hη).2 t (le_min tu (le_min (tu.trans uw) last))

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
