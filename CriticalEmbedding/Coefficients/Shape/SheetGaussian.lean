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

theorem OriginalTerminalTemplates.Anchors.HaarMenu.coordinate_bound
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (z:Model) (hz:z∈P.window) : ∀ u,‖(P.menu z hz).coordinates.symm u‖≤2*‖u‖ :=
  normalized_mean_graph_coordinate_bound N y P.graph P.coordinates menu.coordinates_norm (P.inGraph hz)
    (menu.inclusion_bound z hz)


/-- The possible active subsets and their finite enumerations are fixed
by the purchased anchors, including the empty subset. -/
abbrev OriginalTerminalTemplates.Anchors.Layout :=
  Σ i:«ι»,Finset (anchors.Label i true)


/-- For this finite layout the angular labels, the number of physical
columns in each menu, and the nominated slot are already specified. -/
abbrev OriginalTerminalTemplates.Anchors.TemplateLabels (t:anchors.Layout) :=
  Fin (Fintype.card t.2)

def OriginalTerminalTemplates.Anchors.templateCount (t:anchors.Layout) (_:anchors.TemplateLabels t) : ℕ :=
  Fintype.card t.2

def OriginalTerminalTemplates.Anchors.templateDim (t:anchors.Layout) (_:anchors.TemplateLabels t) : ℕ := n

def OriginalTerminalTemplates.Anchors.templateSlot (t:anchors.Layout) (a:anchors.TemplateLabels t) :
    Fin (anchors.templateCount t a) := a

def OriginalTerminalTemplates.Anchors.layoutLabel (t:anchors.Layout)
    (j:Fin (Fintype.card t.2)) : anchors.Label t.1 true :=
  ((Fintype.equivFin t.2).symm j).val

theorem OriginalTerminalTemplates.Anchors.HaarMenu.layout_readings
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) :
    let t:anchors.Layout:=⟨i,menu.active⟩
    P.count=Fintype.card t.2 ∧
      ∃ slots:Fin P.count≃Fin (Fintype.card t.2),∀ j,
        anchors.layoutLabel t (slots j)=(menu.index j).val ∧
        P.sheet j=(anchors.frozen (anchors.layoutLabel t (slots j))).haarSheet (registry:=book) ∧
        P.arity j=(anchors.frozen (anchors.layoutLabel t (slots j))).haarArity (registry:=book) := by
  classical
  refine ⟨(Fintype.card_fin _).symm.trans (Fintype.card_congr menu.index),
    menu.index.trans (Fintype.equivFin menu.active),?_⟩
  intro j
  have same : anchors.layoutLabel ⟨i,menu.active⟩ ((Fintype.equivFin menu.active) (menu.index j))=
      (menu.index j).val := congrArg Subtype.val ((Fintype.equivFin menu.active).symm_apply_apply _)
  simpa only [Equiv.trans_apply,same] using
    (show (menu.index j).val=(menu.index j).val ∧
      P.sheet j=fixedSheet (menu.index j).val ∧ P.arity j=fixedArity (menu.index j).val from
      ⟨rfl,menu.sheet_eq j,menu.arity_eq j⟩)

/-- The norm of a frozen stem is bounded before the active subset of labels
is known. The empty family contributes zero to this sum. -/
def OriginalTerminalTemplates.Anchors.stemBudget : ℝ :=
  ∑ i:«ι»,∑ l:anchors.Label i true,‖((anchors.frozen l).mark,(anchors.frozen l).action)‖

theorem OriginalTerminalTemplates.Anchors.stem_le (l:anchors.Label i true) :
    ‖((anchors.frozen l).mark,(anchors.frozen l).action)‖≤anchors.stemBudget := by
  classical
  exact (Finset.single_le_sum (fun k _=>norm_nonneg ((anchors.frozen k).mark,(anchors.frozen k).action))
    (Finset.mem_univ l)).trans
    (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun k _=>norm_nonneg
      ((anchors.frozen (i:=i) (side:=true) k).mark,(anchors.frozen k).action))) (Finset.mem_univ i))


/-- A single bound on the angular coordinates of all fixed labels is
available before choosing the reached room or its active subset. -/
theorem OriginalTerminalTemplates.Anchors.angle_budget
    (compact:∀ i l k,IsCompact (bodies i l k)) :
    ∃ cap>0,∀ i,∀ l:anchors.Label i true,
      let a:=anchors.frozen l
      ∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖θ‖≤cap := by
  classical
  let I:=Σ i:«ι»,anchors.Label i true
  have each (j:I):∃ fee>0,∀ θ∈bodies j.1 ((anchors.frozen j.2).haarSheet (registry:=book))
      ((anchors.frozen j.2).haarArity (registry:=book)),‖θ‖≤fee:=by
    obtain ⟨fee,cap⟩:=(compact j.1 ((anchors.frozen j.2).haarSheet (registry:=book))
      ((anchors.frozen j.2).haarArity (registry:=book))).bddAbove_image continuous_norm.continuousOn
    refine ⟨max 1 fee,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    intro θ hθ
    exact (cap ⟨θ,hθ,rfl⟩).trans (le_max_right _ _)
  choose fee pos cap using each
  have nonneg:0≤∑ j:I,fee j:=Finset.sum_nonneg fun j _=>(pos j).le
  refine ⟨1+(∑ j:I,fee j),by linarith,?_⟩
  intro i l a θ member
  have small:=Finset.single_le_sum (fun j _=>(pos j).le) (Finset.mem_univ (⟨i,l⟩:I))
  exact (cap ⟨i,l⟩ θ member).trans (by linarith)

/-- This bijection is the outer label map for the actual Gaussian family.
The same bijection enumerates each copy of its unique physical menu. -/
def OriginalTerminalTemplates.Anchors.HaarMenu.slots
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) :
    anchors.TemplateLabels ⟨i,menu.active⟩≃Fin P.count :=
  (Fintype.equivFin menu.active).symm.trans menu.index.symm

theorem OriginalTerminalTemplates.Anchors.HaarMenu.slots_label
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:anchors.TemplateLabels ⟨i,menu.active⟩) :
    anchors.layoutLabel ⟨i,menu.active⟩ j=(menu.index (menu.slots anchors hx stamp kernel frames j)).val := by
  simp only [OriginalTerminalTemplates.Anchors.layoutLabel,OriginalTerminalTemplates.Anchors.HaarMenu.slots,
    Equiv.trans_apply,Equiv.apply_symm_apply]

def OriginalTerminalTemplates.Anchors.CoordinateMargin (physical γ:ℝ) : Prop :=
  ∀ i x,∀ mx:x∈originalCutoffBody atlas chart i,∀ hx:x∈(extChartAt IM (chart i)).source,
    ∀ (stamp:HeldChartMark Model (n/20)) (kernel:Set (Old x))
      (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u),
    ∀ {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
      (N:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (y:Model) (P:MaterialHaarRoom (laws i) (bodies i) N y),
      ∀ {angularScale:ℝ},anchors.HaarMenu hx stamp kernel frames P angularScale → N.metric y=met →
      (∀ v∈(N.row y).ker,stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v)
        ((originalChartTensorEquiv j₀ hx).symm v)=1 → ∃ j,physical≤(P.menu y P.atCenter).column j v) →
      ∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,γ≤ inner ℝ (P.vector y j) u

theorem OriginalTerminalTemplates.Anchors.coordinate_margin
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (physical:ℝ) (positive:0<physical) :
    ∃ γ>0,anchors.CoordinateMargin physical γ := by
  obtain ⟨γ,hγ,paid⟩ := original_cutoff_coordinate_margin_all (atlas:=atlas) basis₀ j₀ g chart charts
    met physical positive
  refine ⟨γ,hγ,?_⟩
  intro i x mx hx stamp kernel frames _ _ _ N y P angularScale menu metric floor u unit
  obtain ⟨j,hj⟩ := paid _ i x mx N y (P.inDomain P.atCenter) (P.menu y P.atCenter) metric
    (menu.coordinate_bound anchors hx stamp kernel frames y P.atCenter) floor u unit
  exact ⟨j,by simpa only [P.vector_eq y P.atCenter] using hj⟩

theorem OriginalTerminalTemplates.Anchors.HaarMenu.joint_column_at_scale
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (metric:N.metric z=met) :
    let fz := anchors.frozen (menu.index j).val
    (P.menu z hz).column j=(fz.jointColumnAtScale (registry:=book) angularScale)
      (((fz.mark,fz.action),(N.row z,fderiv ℝ N.row z)),N.frame z) := by
  rw [P.menu_column z hz,menu.column_eq j z]
  exact ((anchors.frozen (menu.index j).val).jointColumnAtScale_at (registry:=book) (N:=N) angularScale z stress metric).symm


theorem OriginalTerminalTemplates.Anchors.HaarMenu.joint_column
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (j:Fin P.count) (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (metric:N.metric z=met) :
    let fz := anchors.frozen (menu.index j).val
    (P.menu z hz).column j=(fz.jointColumn (registry:=book))
      (((fz.mark,fz.action),(N.row z,fderiv ℝ N.row z)),N.frame z) := by
  rw [P.menu_column z hz,menu.column_eq j z]
  exact ((anchors.frozen (menu.index j).val).jointColumn_at (registry:=book) (N:=N) z stress metric).symm


private def matchingAngularSpace {l k:ℕ} (equal:l=k) :
    NativeMarkSource 96 l ≃ₗᵢ[ℝ] NativeMarkSource 96 k := by
  cases equal
  exact LinearIsometryEquiv.refl ℝ _

private theorem matchingAngularSpace_heq {l k:ℕ} (equal:l=k) (θ:NativeMarkSource 96 l) :
    HEq θ (matchingAngularSpace equal θ) := by
  cases equal
  rfl

/-- The coordinate map for a selected sheet changes only the dependent
angular arity. It preserves the norm and introduces no new angle or measure. -/
def OriginalTerminalTemplates.Anchors.HaarMenu.sourceAngle
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) :
    NativeMarkSource 96 (P.arity j)≃ₗᵢ[ℝ]
      NativeMarkSource 96 ((anchors.frozen (menu.index j).val).haarArity (registry:=book)) :=
  matchingAngularSpace (menu.arity_eq j)

private theorem matchingAngularSpace_mem {H:Type*} (body:H→∀ k,Set (NativeMarkSource 96 k))
    {i₁ i₂:H} {k₁ k₂:ℕ} (sheet:i₁=i₂) (arity:k₁=k₂) {θ:NativeMarkSource 96 k₁}
    (member:θ∈body i₁ k₁) : matchingAngularSpace arity θ∈body i₂ k₂ := by
  cases sheet
  cases arity
  exact member

theorem OriginalTerminalTemplates.Anchors.HaarMenu.sourceAngle_maps
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) :
    let fz:=anchors.frozen (menu.index j).val
    MapsTo (menu.sourceAngle anchors hx stamp kernel frames j) (bodies i (P.sheet j) (P.arity j))
      (bodies i (fz.haarSheet (registry:=book)) (fz.haarArity (registry:=book))) :=
  fun _ member=>matchingAngularSpace_mem (bodies i) (menu.sheet_eq j) (menu.arity_eq j) member

open MeasureTheory Endpoint in
private theorem matchingRadialSheet {H:Type*}
    (body:H→∀k,Set (NativeMarkSource 96 k)) (law:H→∀k,Measure (NativeMarkSource 96 k))
    {i₁ i₂:H} {k₁ k₂:ℕ} (sheet:i₁=i₂) (arity:k₁=k₂) :
    ∃ read:nativeRadialBody (body i₁ k₁)≃ᵐnativeRadialBody (body i₂ k₂),
      MeasurePreserving read
        (compactMaterialHaar (nativeRadialBody (body i₁ k₁)) (nativeRadialLaw (law i₁ k₁)))
        (compactMaterialHaar (nativeRadialBody (body i₂ k₂)) (nativeRadialLaw (law i₂ k₂))) ∧
      ∀ t,(nativeRadialSourceSplit k₂ (read t).val)=
        (matchingAngularSpace arity (nativeRadialAngularKey _ t).val,(nativeRadialSourceSplit k₁ t.val).2) := by
  cases sheet
  cases arity
  exact ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,fun _=>rfl⟩

open MeasureTheory Endpoint in
/-- Both components of the original radial draw are preserved by the
coordinate identification between the material label and the early sheet. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.radial_source_angle
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) (j:Fin P.count) :
    let fz:=anchors.frozen (menu.index j).val
    let K:=bodies i (fz.haarSheet (registry:=book)) (fz.haarArity (registry:=book))
    let μ:=laws i (fz.haarSheet (registry:=book)) (fz.haarArity (registry:=book))
    ∃ read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐnativeRadialBody K,
      MeasurePreserving read
        (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
          (nativeRadialLaw (laws i (P.sheet j) (P.arity j))))
        (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
      ∀ t,(nativeRadialSourceSplit _ (read t).val)=
        (menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ t).val,
          (nativeRadialSourceSplit _ t.val).2) :=
  matchingRadialSheet (bodies i) (laws i) (menu.sheet_eq j) (menu.arity_eq j)

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.radial_source_angle

/-- The angular map of one label in the actual product source is a
coordinate projection followed by an isometry. Its norm is at most one
for every size of the active menu. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_angle_norm
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) :
    let proj:((h:Fin P.count)→NativeMarkSource 96 (P.arity h))→L[ℝ]NativeMarkSource 96 (P.arity j):=
      ContinuousLinearMap.proj j
    ‖(menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp proj‖≤1 := by
  intro proj
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro θ
  change ‖menu.sourceAngle anchors hx stamp kernel frames j (θ j)‖≤1*‖θ‖
  rw [LinearIsometryEquiv.norm_map,one_mul]
  exact norm_le_pi_norm θ j

/-- The early angular bound covers the entire common product body at once.
Only the fixed labels enter the bound, and the norm on the common product
is its finite supremum. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_body_bound
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (cap:ℝ) (nonneg:0≤cap)
    (paid:∀ l:anchors.Label i true,let a:=anchors.frozen l
      ∀ t∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖t‖≤cap)
    (θ:(j:Fin P.count)→NativeMarkSource 96 (P.arity j))
    (member:∀ j,θ j∈bodies i (P.sheet j) (P.arity j)) : ‖θ‖≤cap := by
  apply (pi_norm_le_iff_of_nonneg nonneg).mpr
  intro j
  have bound:=paid (menu.index j).val (menu.sourceAngle anchors hx stamp kernel frames j (θ j))
    (menu.sourceAngle_maps anchors hx stamp kernel frames j (member j))
  simpa only [LinearIsometryEquiv.norm_map] using bound

private theorem corresponding_angular_sample {H:Type*} (body:H→∀ k,Set (NativeMarkSource 96 k))
    {i₁ i₂:H} {k₁ k₂:ℕ} (sheet:i₁=i₂) (arity:k₁=k₂) (θ:body i₁ k₁) :
    ∃ t:body i₂ k₂,HEq θ.val t.val := by
  cases sheet
  cases arity
  exact ⟨θ,HEq.rfl⟩

private theorem read_corresponding_angle {B₀:Type*} {k₁ k₂:ℕ} (arity:k₁=k₂)
    {f₁:NativeMarkSource 96 k₁→B₀} {f₂:NativeMarkSource 96 k₂→B₀} (field:HEq f₁ f₂)
    {θ₁:NativeMarkSource 96 k₁} {θ₂:NativeMarkSource 96 k₂} (sample:HEq θ₁ θ₂) (a:ℝ) :
    f₁ (a • θ₁)=f₂ (a • θ₂) := by
  cases arity
  rw [eq_of_heq field,eq_of_heq sample]

/-- Equality holds at every angular increment, so angular derivatives at
a boundary point of the compact integration body use the same formula. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian_at_shift
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (metric:N.metric z=met) (scale:ℝ)
    (θ:NativeMarkSource 96 (P.arity j)) (d:ℝ) :
    let a:=anchors.frozen (menu.index j).val
    let mark:=P.sheetPolynomial j 1 (z,(P.original j).offset z+scale • θ) d
    (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))=
      a.gaussianRaw book (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,
        frozen_mean_host N (a.mark,a.action) z) := by
  intro a mark
  exact (P.sheetPolynomial_parameters j z (scale • θ) d).trans
    (read_corresponding_angle (menu.arity_eq j) (menu.gaussian_eq j z metric)
      (matchingAngularSpace_heq (menu.arity_eq j) θ) scale)

/-- At a point of the compact-center collar the actual Gaussian parameters
agree as germs in the original angular input, the width, and the center.
Every named copy of the ground coefficient uses the same two vectors. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_gaussian_germ
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (metric:N.metric=(fun _=>met)) (j:Fin P.count)
    {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    {count:ℕ} (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (θ:Θ) (d:ℝ) (z:Model)
    (same:coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • project p.1) p.2.1))
    (l:Fin count) :
    let a:=anchors.frozen (menu.index j).val
    let angle:Θ→L[ℝ]NativeMarkSource 96 (a.haarArity (registry:=book)):=
      (menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp project
    (fun p=>let mark:=coefficient p
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))) =ᶠ[𝓝 (θ,(d,z))]
      fun p=>a.gaussianRaw book (P.samplingRadius • angle p.1,
        frozen_mean_host N (a.mark,a.action) p.2.2) := by
  intro a angle
  filter_upwards [same] with p hp
  simp only [hp,repeatGroundCoefficient]
  exact menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j p.2.2 (congrFun metric p.2.2)
    P.samplingRadius (project p.1) p.2.1

theorem OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_gaussian_jet_eq
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (metric:N.metric=(fun _=>met)) (j:Fin P.count)
    {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    {count:ℕ} (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (θ:Θ) (d:ℝ) (z:Model)
    (same:coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • project p.1) p.2.1))
    (l:Fin count) (k:ℕ) :
    let a:=anchors.frozen (menu.index j).val
    let angle:Θ→L[ℝ]NativeMarkSource 96 (a.haarArity (registry:=book)):=
      (menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp project
    iteratedFDeriv ℝ k (fun p=>let mark:=coefficient p
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))) (θ,(d,z))=
      iteratedFDeriv ℝ k (fun p=>a.gaussianRaw book (P.samplingRadius • angle p.1,
        frozen_mean_host N (a.mark,a.action) p.2.2)) (θ,(d,z)) := by
  intro a angle
  exact ((menu.coefficient_gaussian_germ anchors hx stamp kernel frames metric j project coefficient
    θ d z same l).iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

/-- The actual polynomial in the room has the original addressed
frequency, two Hessians and both ground vectors for every displacement. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (hm:N.metric z=met) (θ:bodies i (P.sheet j) (P.arity j)) :
    let fz:=anchors.frozen (menu.index j).val
    ∃ u:bodies i (fz.haarSheet (registry:=book)) (fz.haarArity (registry:=book)),HEq θ.val u.val ∧
      ∀ scale d:ℝ,
        let point:=(z,(P.original j).offset z+scale • θ.val)
        let mark:=P.sheetPolynomial j 1 point d
        (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))=
          fz.gaussianRaw book (scale • u.val,frozen_mean_host N (fz.mark,fz.action) z) := by
  intro fz
  obtain ⟨u,matched⟩:=corresponding_angular_sample (bodies i) (menu.sheet_eq j) (menu.arity_eq j) θ
  refine ⟨u,matched,?_⟩
  intro scale d point mark
  exact (P.sheetPolynomial_parameters j z (scale • θ.val) d).trans
    (read_corresponding_angle (menu.arity_eq j) (menu.gaussian_eq j z hm) matched scale)

def OriginalTerminalTemplates.Anchors.HaarMenu.CommonPair
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) : Prop :=
  ∀ j:Fin P.count,let l:anchors.Label i true:=(menu.index j).val
    ∃ z:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,∃ member:z∈(anchors.family i true l.1).window l.2,
      (anchors.matched l z member).nominalJetPair book=nominal

open MeasureTheory Endpoint in
private theorem matchingAngularSpace_failure {H:Type*}
    (body:H→∀ k,Set (NativeMarkSource 96 k)) (law:H→∀k,Measure (NativeMarkSource 96 k))
    {i₁ i₂:H} {k₁ k₂:ℕ} (sheet:i₁=i₂) (arity:k₁=k₂)
    (f:NativeMarkSource 96 k₂→ℝ) (τ₀:ℝ) :
    compactMaterialHaar (body i₁ k₁) (law i₁ k₁)
      (spectralFailure (fun t:body i₁ k₁=>f (matchingAngularSpace arity t.val)) τ₀)=
    compactMaterialHaar (body i₂ k₂) (law i₂ k₂)
      (spectralFailure (fun t:body i₂ k₂=>f t.val) τ₀) := by
  cases sheet
  cases arity
  rfl

/-- All candidate sheets are finite before any spatial site or angular mark is selected. -/
def OriginalTerminalTemplates.Anchors.ordinaryRatioBudget : ℝ :=
  1+∑i:«ι»,∑l:anchors.Label i true,|((anchors.frozen l).ordinaryRatioFee book)|

theorem OriginalTerminalTemplates.Anchors.ordinaryRatioBudget_spec :
    1≤anchors.ordinaryRatioBudget ∧ ∀i,∀l:anchors.Label i true,
      (anchors.frozen l).ordinaryRatioFee book≤anchors.ordinaryRatioBudget := by
  classical
  let fee:=fun (i:«ι»)(l:anchors.Label i true)=>(anchors.frozen l).ordinaryRatioFee book
  have nonneg(i:«ι»):0≤∑l:anchors.Label i true,|fee i l|:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have total:0≤∑i:«ι»,∑l:anchors.Label i true,|fee i l|:=Finset.sum_nonneg fun i _=>nonneg i
  change 1≤1+_ ∧ _
  constructor
  · linarith
  intro i l
  have first:=Finset.single_le_sum (f:=fun l:anchors.Label i true=>|fee i l|)
    (fun _ _=>abs_nonneg _) (Finset.mem_univ l)
  have second:=Finset.single_le_sum (f:=fun i:«ι»=>∑l:anchors.Label i true,|fee i l|)
    (fun i _=>nonneg i) (Finset.mem_univ i)
  change fee i l≤1+∑i:«ι»,∑l:anchors.Label i true,|fee i l|
  linarith [le_abs_self (fee i l)]

/-- The rate on the actual sheet is calculated before cubature. Its source coordinate
is exactly the one used to evaluate the Gaussian at this site. -/
def OriginalTerminalTemplates.Anchors.HaarMenu.ordinaryRatio
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (θ:bodies i (P.sheet j) (P.arity j)) : ℝ :=
  let a:=anchors.frozen (menu.index j).val
  a.ordinaryRatio book N (a.mark,a.action) z P.samplingRadius
    (menu.sourceAngle anchors hx stamp kernel frames j θ.val)

theorem OriginalTerminalTemplates.Anchors.HaarMenu.fieldRatio_eq
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (metric:N.metric z=met) :
    P.fieldRatio j z=menu.ordinaryRatio anchors hx stamp kernel frames j z := by
  funext t
  exact read_corresponding_angle (menu.arity_eq j) (menu.ratio_eq j z metric)
    (matchingAngularSpace_heq (menu.arity_eq j) t.val) P.samplingRadius

open MeasureTheory Endpoint in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    {demand:Model→StrongDual ℝ Vg}
    (receipt:menu.WindowReceipt anchors hx stamp kernel frames demand)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (z:Model) (hz:z∈P.window)
    (j:Fin P.count) (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    P.sheetLaw j (spectralFailure (menu.ordinaryRatio anchors hx stamp kernel frames j z) ε₀)≤
      ENNReal.ofReal (anchors.ordinaryRatioBudget*ε₀/P.samplingRadius) := by
  let l:anchors.Label i true:=(menu.index j).val
  let a:=anchors.frozen l
  let stem:=(a.mark,a.action)
  have fit:=((receipt.contains_iff anchors hx stamp kernel frames P.window).mp Subset.rfl).2.2 j hz
  have works:=((receipt.box j).2.2 z fit).1
  have measured:=a.ordinary_ratio_failure_of_works book N stem z works P.samplingRadius
    P.radius_pos (menu.radius.le.trans menu.scale_le) isHaar compact ε₀ nonneg unit
  let fz:=a.ordinaryRatio book N stem z P.samplingRadius
  rw [show P.sheetLaw j (spectralFailure (menu.ordinaryRatio anchors hx stamp kernel frames j z) ε₀)=
      compactMaterialHaar (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)))
        (laws i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)))
        (spectralFailure (fun t=>fz t.val) ε₀) from
    matchingAngularSpace_failure (bodies i) (laws i) (menu.sheet_eq j) (menu.arity_eq j) fz ε₀]
  apply measured.2.trans (ENNReal.ofReal_le_ofReal _)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (anchors.ordinaryRatioBudget_spec.2 i l) nonneg) P.radius_pos.le

open MeasureTheory Endpoint in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.ordinary_ratio_sheet_failure
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (z:Model) (hz:z∈N.domain) (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (j:Fin P.count) (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    P.sheetLaw j (spectralFailure (menu.ordinaryRatio anchors hx stamp kernel frames j z) ε₀)≤
      ENNReal.ofReal (anchors.ordinaryRatioBudget*ε₀/P.samplingRadius) := by
  let l:anchors.Label i true:=(menu.index j).val
  let a:=anchors.frozen l
  obtain ⟨obs,member,pair⟩:=registered j
  let live:=anchors.matched l obs member
  let stem:=(a.mark,a.action)
  have move:_root_.Dist.dist stem (live.mark,live.action)<δ₁:=
    ((anchors.family i true l.1).stem_near l.2 obs member).trans_le (by linarith only [δpos])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)<δ₁:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact close
  have whole:_root_.Dist.dist (frozen_mean_jet N stem z) ((live.mark,live.action),live.nominalJetPair book)<r:=
    (max_lt_iff.mpr ⟨move,fits⟩).trans_le δsmall
  have measured:=live.ordinary_ratio_failure book N stem z hz whole P.samplingRadius
    P.radius_pos (menu.radius.le.trans menu.scale_le) isHaar compact ε₀ nonneg unit
  let fz:=a.ordinaryRatio book N stem z P.samplingRadius
  rw [show P.sheetLaw j (spectralFailure (menu.ordinaryRatio anchors hx stamp kernel frames j z) ε₀)=
      compactMaterialHaar (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)))
        (laws i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)))
        (spectralFailure (fun t=>fz t.val) ε₀) from
    matchingAngularSpace_failure (bodies i) (laws i) (menu.sheet_eq j) (menu.arity_eq j) fz ε₀]
  apply measured.2.trans (ENNReal.ofReal_le_ofReal _)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (anchors.ordinaryRatioBudget_spec.2 i l) nonneg) P.radius_pos.le

/-- The live stress and its output action select the guard. The source
and the angular coordinate are those of the matching fixed label. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.gaussian_jet_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (upper:ℝ) (J:ℕ) (price:ℝ) (paid:book.GaussianJets δ₁ upper J price)
    (z:Model) (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁)
    (frame:‖N.frame z‖≤upper) (j:Fin P.count) (scale:ℝ) (hs:scale∈Icc 0 r)
    (θ:NativeMarkSource 96 (P.arity j)) (member:θ∈bodies i (P.sheet j) (P.arity j)) :
    let a:=anchors.frozen (menu.index j).val
    ∀ k≤J,‖iteratedFDeriv ℝ k (a.gaussianRaw book)
      (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,frozen_mean_host N (a.mark,a.action) z)‖≤price := by
  intro a k hk
  let l:anchors.Label i true:=(menu.index j).val
  obtain ⟨t,ht,pair⟩:=registered j
  let live:=anchors.matched l t ht
  let stem:=(a.mark,a.action)
  have move:_root_.Dist.dist stem (live.mark,live.action)≤δ₁:=
    ((anchors.family i true l.1).stem_near l.2 t ht).le.trans (by linarith only [δpos])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤δ₁:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact close
  exact paid i true live stem move (N.row z) (fderiv ℝ N.row z) fits (N.frame z) frame scale hs
    (menu.sourceAngle anchors hx stamp kernel frames j θ)
    (menu.sourceAngle_maps anchors hx stamp kernel frames j member) k hk

/-- The complete addressed raw map is smooth at the actual translated
angle, using the open guard of the original cell and the norm tube of
the original live stress. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.gaussian_smooth_window
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ v:Vg,v≠0→0<met v v) (z:Model) (hz:z∈N.domain)
    (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (j:Fin P.count) :
    let a:=anchors.frozen (menu.index j).val
    ∃ U,IsOpen U ∧ ContDiffOn ℝ ∞ (a.gaussianRaw book) U ∧
      ∀ scale∈Icc (0:ℝ) r,∀ θ:NativeMarkSource 96 (P.arity j),θ∈bodies i (P.sheet j) (P.arity j) →
        (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,frozen_mean_host N (a.mark,a.action) z)∈U := by
  intro a
  let l:anchors.Label i true:=(menu.index j).val
  obtain ⟨t,ht,pair⟩:=registered j
  let live:=anchors.matched l t ht
  let T:=book.template i true live.room
  let cell:=T.cell live.center
  let src:=T.source live.center.val
  let stem:=(a.mark,a.action)
  let sig:=live.haarSheet (registry:=book)
  let L:=bodies i sig cell.d
  let μ:=laws i sig cell.d
  let O:=(fun w:((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
    ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))=>w.2.1) ⁻¹' {C | Surjective C} ∩
      Metric.ball ((live.mark,live.action),live.nominalJetPair book) r
  obtain ⟨opened,og,rg,works,marked⟩:=live.gaussian_guard_domain book
  have move:_root_.Dist.dist stem (live.mark,live.action)<δ₁:=
    ((anchors.family i true l.1).stem_near l.2 t ht).trans_le (by linarith only [δpos])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)<δ₁:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact close
  have inO:frozen_mean_jet N stem z∈O:=
    ⟨N.onto z hz,(max_lt_iff.mpr ⟨move,fits⟩).trans_le δsmall⟩
  obtain ⟨openU,smoothU⟩:=jointPhysicalGaussianRaw_smooth_domain j₀ met eb src cell
    positive L μ og rg O opened (fun w hw=>(works w hw).1) (fun w hw=>(works w hw).2)
  exact ⟨_,openU,smoothU,fun scale hs θ member=>
    ⟨inO,marked _ inO scale hs _ (menu.sourceAngle_maps anchors hx stamp kernel frames j member)⟩⟩

theorem OriginalTerminalTemplates.Anchors.HaarMenu.gaussian_smooth_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ v:Vg,v≠0→0<met v v) (z:Model) (hz:z∈N.domain)
    (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (j:Fin P.count) (scale:ℝ) (hs:scale∈Icc 0 r) (θ:NativeMarkSource 96 (P.arity j))
    (member:θ∈bodies i (P.sheet j) (P.arity j)) :
    let a:=anchors.frozen (menu.index j).val
    ContDiffAt ℝ ∞ (a.gaussianRaw book)
      (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,frozen_mean_host N (a.mark,a.action) z) := by
  intro a
  obtain ⟨U,openU,regular,admitted⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive z hz close j
  exact regular.contDiffAt (openU.mem_nhds (admitted scale hs θ member))



open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
/-- Fixed moments compare the actual coefficient germ and its original angular
integral. The material table is needed through order m; the additional
moment degree is paid entirely by the early Gaussian parameter table. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_coefficient_remainder
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (j:Fin P.count) (source:nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j))
    (z:Model) (hz:z∈N.domain) (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (upper:ℝ) (frame:‖N.frame z‖≤upper) (degree slots m:ℕ)
    (rule:NativeFixedMomentPacket P.arity degree slots)
    (price:ℝ) (nonneg:0≤price) (paid:book.GaussianJets δ₁ upper (degree+1+m) price)
    (coord:ℝ) (one:1≤coord) (forward:‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord)
    (v:{c:ℝ // 0<c}) (R R₁ S:ℝ)
    (row:WeightedJetBound m v {z} N.row R) (drow:WeightedJetBound m v {z} (fderiv ℝ N.row) R₁)
    (framesPaid:WeightedJetBound m v {z} N.frame S)
    (width:ℝ) {count:ℕ} (coefficient:NativeMomentSpace P.arity×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (germ:∀ θ:nativeMomentBody P.arity,coefficient=ᶠ[𝓝 (θ.val,(width,z))] fun p=>
      repeatGroundCoefficient count (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+
        P.samplingRadius • p.1 j) p.2.1)) (l:Fin count) :
    let a:=anchors.frozen (menu.index j).val
    let hostFee:=max 1 (max (max ‖(a.mark,a.action)‖ (max R R₁)) S)
    let jets:=fun θ:nativeMomentBody P.arity=>iteratedFDeriv ℝ m (fun u:Model=>
      let mark:=coefficient (θ.val,(width,u))
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))) z
    (v:ℝ)^m*‖rule.atoms.read jets-∫ θ,jets θ ∂(nativeMomentHaar P.arity)‖≤
      (nativeMomentHaar P.arity).real univ*
      ((2*(m.factorial:ℝ)*(price*coord^(degree+1+m))*hostFee^m*coord^(degree+1)/(degree.factorial:ℝ))*
        P.samplingRadius^(degree+1)) := by
  intro a hostFee jets
  let stem:=(a.mark,a.action)
  let host:=frozen_mean_host N stem
  let project:NativeMomentSpace P.arity→L[ℝ]NativeMarkSource 96 (P.arity j):=ContinuousLinearMap.proj j
  let change:=(menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap
  let read:=change.comp project
  have member (θ:nativeMomentBody P.arity):θ.val j∈bodies i (P.sheet j) (P.arity j):=
    source (θ.property j (mem_univ j))
  have contract:‖read‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    change ‖menu.sourceAngle anchors hx stamp kernel frames j (θ j)‖≤1*‖θ‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
    exact norm_le_pi_norm θ j
  have radiusPay:P.samplingRadius≤r:=menu.radius.le.trans menu.scale_le
  have scalePay {t:ℝ} (ht:t∈Icc (0:ℝ) 1):t*P.samplingRadius∈Icc (0:ℝ) r:=
    ⟨mul_nonneg ht.1 P.radius_pos.le,(mul_le_of_le_one_left P.radius_pos.le ht.2).trans radiusPay⟩
  obtain ⟨U,openU,smoothU,allowedAngle⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive z hz close j
  have path (θ:nativeMomentBody P.arity) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      (t • (P.samplingRadius • read θ.val),host z)∈U:=by
    rw [smul_smul]
    exact allowedAngle _ (scalePay ht) _ (member θ)
  have all (θ:nativeMomentBody P.arity) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (b:ℕ) (hb:b≤m):
      ‖iteratedFDeriv ℝ (degree+1+b) (a.gaussianRaw book) (t • (P.samplingRadius • read θ.val),host z)‖≤price:=by
    rw [smul_smul]
    exact menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper _ price paid
      z close.le frame j _ (scalePay ht) _ (member θ) _ (by omega)
  have inside:({z}:Set Model)⊆N.domain:=singleton_subset_iff.mpr hz
  have hf:=frozen_mean_host_weighted_of_jet N stem inside v m row drow framesPaid
  have hi (b:ℕ) (_:1≤b) (hb:b≤m):(v:ℝ)^b*‖iteratedFDeriv ℝ b host z‖≤hostFee:=
    (hf.2 b hb z (mem_singleton _)).trans (le_max_right 1 _)
  have actual (θ:nativeMomentBody P.arity):iteratedFDeriv ℝ m
      (fun u=>a.gaussianRaw book (P.samplingRadius • read θ.val,host u)) z=jets θ:=by
    have point:=menu.coefficient_gaussian_germ anchors hx stamp kernel frames metric j
      project coefficient θ.val width z (germ θ) l
    have toPoint:Tendsto (fun u:Model=>(θ.val,(width,u))) (𝓝 z) (𝓝 (θ.val,(width,z))):=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact ((point.comp_tendsto toPoint).iteratedFDeriv (𝕜:=ℝ) m).self_of_nhds.symm
  have result:=rule.material_remainder (a.gaussianRaw book) read host z m (v:ℝ) P.samplingRadius price hostFee
    v.property P.radius_pos.le nonneg (le_max_left 1 _) openU smoothU path N.openDomain hz
    (frozen_mean_host_smooth N stem) all hi
  dsimp only at result
  simp only [actual] at result
  apply result.trans
  gcongr
  · exact native_moment_transform_bound _ read contract one backward
  · exact forward

open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
/-- At a fixed grid center the width, density, tuple and angular nodes stay
fixed while the observation offset varies. The integrated field is the
response of the actual marked coefficient on each original Haar sheet. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_frozen_response
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (j:Fin P.count) (source:nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j))
    (c:Model) (hc:c∈N.domain) (close:_root_.Dist.dist (N.row c,fderiv ℝ N.row c) nominal<δ₁)
    (upper:ℝ) (frame:‖N.frame c‖≤upper) (degree slots m:ℕ)
    (rule:NativeFixedMomentPacket P.arity degree slots)
    (price:ℝ) (paid:book.GaussianJets δ₁ upper (degree+1+m) price)
    (coord:ℝ) (one:1≤coord) (forward:‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord)
    (width:ℝ) {count:ℕ} (coefficient:NativeMomentSpace P.arity×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (germ:∀θ:nativeMomentBody P.arity,coefficient=ᶠ[𝓝 (θ.val,(width,c))] fun p=>
      repeatGroundCoefficient count (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+
        P.samplingRadius • p.1 j) p.2.1)) (l:Fin count)
    {Out:Type*} [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (response:((StrongDual ℝ Model × ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
      ((Model→L[ℝ]Model→L[ℝ]ℝ) × (Target × Target))))×Model)→Out)
    (smoothResponse:ContDiff ℝ ∞ response) (Y:Model) (profileFee:ℝ) (posFee:0≤profileFee)
    (responsePrice:∀θ:nativeMomentBody P.arity,∀a∈Icc (0:ℝ) P.samplingRadius,∀b≤degree+1+m,
      let mark:=P.sheetPolynomial j 1 (c,(P.original j).offset c+a • θ.val j) width
      ‖iteratedFDeriv ℝ b response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)‖≤profileFee) :
    let J:=degree+1+m
    let jets:=fun θ:nativeMomentBody P.arity=>
      let mark:=coefficient (θ.val,(width,c))
      iteratedFDeriv ℝ m (fun u:Model=>response ((mark.frequency,(mark.damping,
        (mark.chirp,(mark.realCoeff l,mark.imagCoeff l)))),u)) Y
    ‖rule.atoms.read jets-∫θ,jets θ ∂(nativeMomentHaar P.arity)‖≤
      (nativeMomentHaar P.arity).real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profileFee*(max 1 price)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*P.samplingRadius^(degree+1) := by
  intro J jets
  let a:=anchors.frozen (menu.index j).val
  let H:=frozen_mean_host N (a.mark,a.action) c
  let project:NativeMomentSpace P.arity→L[ℝ]NativeMarkSource 96 (P.arity j):=ContinuousLinearMap.proj j
  let change:=(menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap
  let read:=change.comp project
  have member(θ:nativeMomentBody P.arity):θ.val j∈bodies i (P.sheet j) (P.arity j):=
    source (θ.property j (mem_univ j))
  have contract:‖read‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    change ‖menu.sourceAngle anchors hx stamp kernel frames j (θ j)‖≤1*‖θ‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
    exact norm_le_pi_norm θ j
  have mulIn {t:ℝ} (ht:t∈Icc (0:ℝ) 1):t*P.samplingRadius∈Icc (0:ℝ) P.samplingRadius:=
    ⟨mul_nonneg ht.1 P.radius_pos.le,mul_le_of_le_one_left P.radius_pos.le ht.2⟩
  have small {t:ℝ} (ht:t∈Icc (0:ℝ) 1):t*P.samplingRadius∈Icc (0:ℝ) r:=
    ⟨(mulIn ht).1,(mulIn ht).2.trans (menu.radius.le.trans menu.scale_le)⟩
  obtain ⟨U,op,sU,valid⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive c hc close j
  have path(θ:nativeMomentBody P.arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      (t • (P.samplingRadius • read θ.val),H)∈U:=by
    rw [smul_smul]
    exact valid _ (small ht) _ (member θ)
  have paidRaw(θ:nativeMomentBody P.arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(b:ℕ)(hb:b≤J):
      ‖iteratedFDeriv ℝ b (a.gaussianRaw book) (t • (P.samplingRadius • read θ.val),H)‖≤price:=by
    rw [smul_smul]
    exact menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J price paid
      c close.le frame j _ (small ht) _ (member θ) b hb
  have paidProfile(θ:nativeMomentBody P.arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(b:ℕ)(hb:b≤J):
      ‖iteratedFDeriv ℝ b response (a.gaussianRaw book (t • (P.samplingRadius • read θ.val),H),Y)‖≤profileFee:=by
    have original:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j c (congrFun metric c)
      (t*P.samplingRadius) (θ.val j) width
    rw [smul_smul,←original]
    exact responsePrice θ _ (mulIn ht) b hb
  have same(θ:nativeMomentBody P.arity):iteratedFDeriv ℝ m
      (fun u:Model=>response (a.gaussianRaw book (P.samplingRadius • read θ.val,H),u)) Y=jets θ:=by
    have original:=(menu.coefficient_gaussian_germ anchors hx stamp kernel frames metric j project
      coefficient θ.val width c (germ θ) l).eq_of_nhds
    dsimp only [jets]
    rw [original]
  have result:=rule.frozen_response (a.gaussianRaw book) H read contract response smoothResponse
    Y m P.samplingRadius price profileFee coord P.radius_pos.le posFee one forward backward
    op sU path paidRaw paidProfile
  dsimp only at result
  simpa only [same] using result

/-- An actual observation room for the finite early layout. The raw
bound and support radius are supplied before this spatial set. Its
row and frame remain in the common tube at every point. -/
structure OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper rawCost γ:ℝ) where
  domain : Set Model
  opened : IsOpen domain
  center : y∈domain
  subset : domain⊆P.window
  row_near : ∀ z∈domain,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁
  frame_bound : ∀ z∈domain,‖N.frame z‖≤upper
  regular : ContDiffOn ℝ ∞ (P.templateRaw (menu.slots anchors hx stamp kernel frames)) domain
  cost : ∀ z∈domain,‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖≤rawCost
  margin : ∀ z∈domain,∀ a:anchors.TemplateLabels ⟨i,menu.active⟩,∀ u:CriticalEmbedding.E n,‖u‖=1 →
    let raw:=P.templateRaw (menu.slots anchors hx stamp kernel frames) z a
    ∃ j,γ≤ inner ℝ (raw.2.1 (raw.1 j)) u
  «hull» : ∀ z∈domain,Metric.closedBall (0:CriticalEmbedding.E n) γ⊆convexHull ℝ (range (P.vector z))
  accept : ∀ z∈P.window,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁ →
    ‖N.frame z‖<upper → ‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖<rawCost →
    (∀ j,‖P.vector z j-P.vector y j‖<γ) → z∈domain


/-- Each frozen sheet has a fixed live address whose full nominal
pair controls the material row on the entire purchased window. -/
def OriginalTerminalTemplates.Anchors.HaarMenu.RegisteredRawWindow
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) : Prop :=
  ∀ j:Fin P.count,let l:anchors.Label i true:=(menu.index j).val
    let frozen:=anchors.frozen l
    ∃ observer:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ member:observer∈(anchors.family i true l.1).window l.2,
        let live:=anchors.matched l observer member
        ∀ z∈P.window,_root_.Dist.dist (frozen_mean_jet N (frozen.mark,frozen.action) z)
            ((live.mark,live.action),live.nominalJetPair book)<r

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.registered_raw_window
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost margin:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (common:menu.CommonPair anchors hx stamp kernel frames nominal) :
    menu.RegisteredRawWindow anchors hx stamp kernel frames := by
  intro j l frozen
  obtain ⟨observer,member,pair⟩:=common j
  refine ⟨observer,member,?_⟩
  intro live z hz
  have move:_root_.Dist.dist (frozen.mark,frozen.action) (live.mark,live.action)<δ₁:=
    ((anchors.family i true l.1).stem_near l.2 observer member).trans_le
      (by linarith only [δpos])
  have price:=W.row_near z (whole.symm ▸ hz)
  rw [←pair] at price
  exact (max_lt_iff.mpr ⟨move,price⟩).trans_le δsmall

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.registered_raw_window

/-- At each fixed material center the full Gaussian parameter tuple is
smooth on one neighborhood of all booked angular segments. The derivative
order here is purely angular; it does not increase the order of the
material row or frame. -/
def MaterialHaarRoom.FrozenAngularJets {H₀:Type*}
    {law:H₀→∀k,Measure (NativeMarkSource 96 k)} {body:H₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} (P:MaterialHaarRoom law body N₀ y)
    (J:ℕ) (price:ℝ) : Prop :=
  ∀j:Fin P.count,∀c∈P.window,∃U:Set (NativeMarkSource 96 (P.arity j)),IsOpen U ∧
    ContDiffOn ℝ ∞ ((P.original j).gaussianParameters c) U ∧
    ∀θ:body (P.sheet j) (P.arity j),∀a∈Icc (0:ℝ) P.samplingRadius,
      a • θ.val∈U ∧ ∀k≤J,‖iteratedFDeriv ℝ k ((P.original j).gaussianParameters c) (a • θ.val)‖≤price

open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
/-- The extra radial variable is differentiated on the unscaled source, with
the material center still fixed. The only differentiated coefficient other
than the original field is the explicit positive radial dilation. -/
theorem MaterialHaarRoom.RadialGaussianReadings.frozen_angular_jets
    {H₀:Type*} {law:H₀→∀k,Measure (NativeMarkSource 96 k)} {body:H₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {P:MaterialHaarRoom law body N₀ y}
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws law) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels)
    (window:P'.window=P.window) (radii:P'.samplingRadius=P.samplingRadius)
    (J:ℕ) {radius cost outer:ℝ} (cap:P.samplingRadius≤radius) (cn:0≤cost)
    (old:P.FrozenAngularJets J cost)
    (price:∀α∈Icc 1 (1+radius),∀q:RadialGaussianTuple n,‖q‖≤cost→∀k≤J,
      ‖iteratedFDeriv ℝ k (fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2)
        (α,q)‖≤outer) :
    P'.FrozenAngularJets J ((J.factorial:ℝ)*outer*(1+((J:ℝ)+1)*max (1+radius) cost)^J) := by
  intro j' c hc
  obtain ⟨j,rfl⟩:=labels.surjective j'
  obtain ⟨eqv,fit,formula⟩:=same.gaussian j
  obtain ⟨U,opened,oldSmooth,oldPrice⟩:=old j c (by rwa [←window])
  let X:=NativeMarkSource 96 (P'.arity (labels j))
  let split: X→L[ℝ](NativeMarkSource 96 (P.arity j)×ℝ):=
    (nativeRadialSourceSplit (P.arity j)).toContinuousLinearMap.comp eqv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L: X→L[ℝ]NativeMarkSource 96 (P.arity j):=(ContinuousLinearMap.fst ℝ _ _).comp split
  let rad:X→L[ℝ]ℝ:=(ContinuousLinearMap.snd ℝ _ _).comp split
  let α:=fun t:X=>1+P.samplingRadius/2+rad t
  let raw:=(P.original j).gaussianParameters c
  let f:=fun t:X=>(α t,raw (L t))
  let out:=fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2
  let Ω:=(L ⁻¹' U)∩(α ⁻¹' Ioi (0:ℝ))
  have oα:ContDiff ℝ ∞ α:=contDiff_const.add rad.contDiff
  have openΩ:IsOpen Ω:=(opened.preimage L.continuous).inter (isOpen_Ioi.preimage oα.continuous)
  have sc:ContDiffOn ℝ ∞ (raw ∘ L) Ω:=oldSmooth.comp L.contDiff.contDiffOn (fun _ m=>m.1)
  have sf:ContDiffOn ℝ ∞ f Ω:=oα.contDiffOn.prodMk sc
  have eqn:EqOn ((P'.original (labels j)).gaussianParameters c) (out ∘ f) Ω:=
    fun x hx=>formula c x hx.2
  have fresh:ContDiffOn ℝ ∞ ((P'.original (labels j)).gaussianParameters c) Ω:=
    ((radialGaussianParameters_smooth n).comp sf (fun _ h=>⟨h.2,mem_univ _⟩)).congr eqn
  refine ⟨Ω,openΩ,fresh,?_⟩
  intro θ a ha
  have reached:=fit θ
  let dir:body (P.sheet j) (P.arity j):=⟨L θ.val,reached.1⟩
  have ab:a∈Icc (0:ℝ) P.samplingRadius:=by rwa [←radii]
  let x:X:=a • θ.val
  have point:L x=a • dir.val:=L.map_smul _ _
  have atOld:=oldPrice dir a ab
  have bounded:α x∈Icc 1 (1+radius) := by
    have lo:=mul_le_mul_of_nonneg_left reached.2.1 ab.1
    have hi:=mul_le_mul_of_nonneg_left reached.2.2 ab.1
    change 1≤1+P.samplingRadius/2+rad (a • θ.val) ∧ 1+P.samplingRadius/2+rad (a • θ.val)≤1+radius
    simp only [map_smul,smul_eq_mul]
    change _ ∧ 1+P.samplingRadius/2+a*(split θ.val).2≤1+radius
    change a*(-(1/2:ℝ))≤a*(split θ.val).2 at lo
    change a*(split θ.val).2≤a*(1/2:ℝ) at hi
    constructor <;> linarith [ab.2]
  have ap:=zero_lt_one.trans_le bounded.1
  have here:x∈Ω:=⟨by rw [point]; exact atOld.1,ap⟩
  refine ⟨here,?_⟩
  have ns(t:X):‖split t‖≤‖t‖:=by
    simpa [split] using nativeRadialSourceSplit_contracts (P.arity j) (eqv.symm t)
  have Lc:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun t=>by simpa only [one_mul] using (le_max_left _ _).trans (ns t))
  have rc:‖rad‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun t=>by simpa only [one_mul] using (le_max_right _ _).trans (ns t))
  let v:{t:ℝ//0<t}:=⟨1,one_pos⟩
  have left:WeightedJetBound J v {x} α (1+radius):=by
    apply radial_affine_price rad {x} v le_rfl J
    · exact rc.trans (le_add_of_nonneg_right (P.radius_pos.le.trans cap))
    · intro u hu
      obtain rfl:=mem_singleton_iff.mp hu
      simpa only [Real.norm_eq_abs,abs_of_pos ap] using bounded.2
    · linarith only [cap,P.radius_pos]
  have right:WeightedJetBound J v {x} (raw ∘ L) cost := by
    refine ⟨cn,?_⟩
    intro k hk u hu
    obtain rfl:=mem_singleton_iff.mp hu
    have hL:=native_shifted_pullback_jet L Lc 0 raw opened oldSmooth x
      (by simpa [point] using atOld.1) k
    simpa only [v,one_pow,one_mul,zero_add,point] using
      (show ‖iteratedFDeriv ℝ k (fun t=>raw (0+L t)) x‖≤cost from hL.trans
        (by simpa [point] using atOld.2 k hk))
  have pair:=weighted_jet_pair α (raw ∘ L) openΩ oα.contDiffOn sc
    (singleton_subset_iff.mpr here) v J left right
  have value:‖raw (L x)‖≤cost:=by simpa [point] using atOld.2 0 (Nat.zero_le _)
  intro k hk
  have bill:=weighted_spatial_operator_comp_price f out openΩ (isOpen_Ioi.prod isOpen_univ)
    sf (radialGaussianParameters_smooth n) x here (mem_singleton x) ⟨ap,mem_univ _⟩ v J _ outer
    pair (price _ bounded _ value) k hk
  rw [((eqn.eventuallyEq_of_mem (openΩ.mem_nhds here)).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
  simpa only [v,one_pow,one_mul] using bill

/-- The actual angular vector read by one successor sheet, with only the
equality of its arities used to identify the two coordinate spaces. -/
def radialMomentSheetProjection {k:ℕ} {arity:Fin k→ℕ} (j:Fin k) {actual:ℕ}
    (same:actual=arity j+1) : radialMomentAmbient arity→L[ℝ]NativeMarkSource 96 actual :=
  (matchingAngularSpace same.symm).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj j)

theorem radialMomentSheet_apply {k:ℕ} {arity:Fin k→ℕ} (j:Fin k) (θ:radialMomentAmbient arity) :
    radialMomentSheetProjection j (rfl:arity j+1=arity j+1) θ=θ j := rfl

theorem radialMomentSheet_cast {k:ℕ} {arity:Fin k→ℕ} (j:Fin k) {actual:ℕ}
    (same:actual=arity j+1) (θ:radialMomentAmbient arity) :
    radialMomentSheetProjection j same θ=cast (congrArg (NativeMarkSource 96) same.symm) (θ j) := by
  subst actual
  rfl

private theorem radialMomentSheet_body {k:ℕ} {arity:Fin k→ℕ} (j:Fin k)
    {actual:ℕ} (same:actual=arity j+1) {H₀:Type*}
    (body:H₀→∀t,Set (NativeMarkSource 96 t)) (i₀:H₀)
    (fits:nativeSamplingUnitBall (arity j)⊆body i₀ (arity j)) (θ:radialMomentBody arity) :
    radialMomentSheetProjection j same θ.val∈nativeRadialBodies body i₀ actual := by
  subst actual
  have h:=θ.property j (mem_univ _)
  exact ⟨fits h.1,h.2⟩

open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
/-- Each corrected node and its reference integral evaluate exactly the
same nonlinear response of the actual radial sheet. The center, width,
selected nodes and corrected weights stay fixed in all offset derivatives. -/
theorem MaterialHaarRoom.FrozenAngularJets.radial_moment_response
    {H₀:Type*} {law:H₀→∀k,Measure (NativeMarkSource 96 k)} {body:H₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P:MaterialHaarRoom (nativeRadialLaws law) (nativeRadialBodies body) N₀ y}
    {arity:Fin P.count→ℕ} {degree m slots:ℕ} {cost:ℝ}
    (paid:P.FrozenAngularJets (degree+1+m) cost) (rule:RadialFixedMomentPacket arity degree slots)
    (j:Fin P.count) (same:P.arity j=arity j+1)
    (bodyFit:nativeSamplingUnitBall (arity j)⊆body (P.sheet j) (arity j))
    (c:Model) (hc:c∈P.window) (width:ℝ)
    (coord:ℝ) (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)
    {Out:Type*} [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (response:RadialGaussianTuple n×Model→Out) (smooth:ContDiff ℝ ∞ response)
    (Y:Model) (fee:ℝ) (nonneg:0≤fee)
    (profile:∀θ:radialMomentBody arity,∀a∈Icc (0:ℝ) P.samplingRadius,∀j₀≤degree+1+m,
      let g:=P.sheetPolynomial j 1 (c,(P.original j).offset c+a • radialMomentSheetProjection j same θ.val) width
      ‖iteratedFDeriv ℝ j₀ response ((g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0)))),Y)‖≤fee) :
    let J:=degree+1+m
    let jets:=fun θ:radialMomentBody arity=>
      let g:=P.sheetPolynomial j 1 (c,(P.original j).offset c+P.samplingRadius • radialMomentSheetProjection j same θ.val) width
      iteratedFDeriv ℝ m (fun u:Model=>response ((g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0)))),u)) Y
    ‖rule.atoms.read jets-∫θ,jets θ ∂(radialMomentHaar arity)‖≤
      (radialMomentHaar arity).real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*fee*(max 1 cost)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*P.samplingRadius^(degree+1) := by
  intro J jets
  let read:=radialMomentSheetProjection j same
  let X:=NativeMarkSource 96 (P.arity j)
  let raw:=(P.original j).gaussianParameters c
  let proj:=ContinuousLinearMap.fst ℝ X ℝ
  have rc:‖read‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t=>by
    simpa only [read,radialMomentSheetProjection,ContinuousLinearMap.comp_apply,LinearIsometryEquiv.norm_map,one_mul]
      using norm_le_pi_norm t j)
  have projBound:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    simpa only [one_mul] using (le_max_left ‖p.1‖ ‖p.2‖))
  obtain ⟨U,opened,regular,values⟩:=paid j c hc
  let dir:=fun θ:radialMomentBody arity=>
    (⟨read θ.val,radialMomentSheet_body j same body (P.sheet j) bodyFit θ⟩ :
      nativeRadialBodies body (P.sheet j) (P.arity j))
  have mult (t:ℝ) (ht:t∈Icc (0:ℝ) 1):t*P.samplingRadius∈Icc (0:ℝ) P.samplingRadius:=
    ⟨mul_nonneg ht.1 P.radius_pos.le,mul_le_of_le_one_left P.radius_pos.le ht.2⟩
  have path (θ:radialMomentBody arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      (t • (P.samplingRadius • read θ.val),(0:ℝ))∈proj ⁻¹' U:=by
    simpa only [proj,ContinuousLinearMap.fst_apply,smul_smul,Set.mem_preimage] using
      (values (dir θ) _ (mult t ht)).1
  have pr (θ:radialMomentBody arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(k:ℕ)(hk:k≤J):
      ‖iteratedFDeriv ℝ k (raw ∘ proj) (t • (P.samplingRadius • read θ.val),(0:ℝ))‖≤cost:=by
    let x:=(t • (P.samplingRadius • read θ.val),(0:ℝ))
    have bound:=native_shifted_pullback_jet proj projBound 0 raw opened regular x
      (by simpa only [zero_add] using path θ t ht) k
    exact (by simpa only [zero_add] using bound :
      ‖iteratedFDeriv ℝ k (raw ∘ proj) x‖≤‖iteratedFDeriv ℝ k raw (proj x)‖).trans
      (by simpa only [proj,x,ContinuousLinearMap.fst_apply,smul_smul] using
        (values (dir θ) _ (mult t ht)).2 k hk)
  have prof (θ:radialMomentBody arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(k:ℕ)(hk:k≤J):
      ‖iteratedFDeriv ℝ k response ((raw ∘ proj) (t • (P.samplingRadius • read θ.val),(0:ℝ)),Y)‖≤fee:=by
    have q:=profile θ _ (mult t ht) k hk
    dsimp only at q
    rw [P.sheetPolynomial_parameters] at q
    simpa only [Function.comp_apply,proj,ContinuousLinearMap.fst_apply,smul_smul] using q
  have total:=rule.frozen_response (raw ∘ proj) (0:ℝ) read rc response smooth Y m P.samplingRadius cost
    fee coord P.radius_pos.le nonneg one forward backward (opened.preimage proj.continuous)
    (regular.comp proj.contDiff.contDiffOn fun _ h=>h) path pr prof
  have actual (θ:radialMomentBody arity):
      iteratedFDeriv ℝ m (fun u:Model=>response ((raw ∘ proj) (P.samplingRadius • read θ.val,(0:ℝ)),u)) Y=jets θ := by
    dsimp only [jets]
    rw [P.sheetPolynomial_parameters] <;> rfl
  simpa only [actual] using total

open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.frozen_angular_jets
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)}
    {upper rawCost margin:ℝ} (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (J:ℕ) (price:ℝ) (paid:book.GaussianJets δ₁ upper J price) :
    P.FrozenAngularJets J price := by
  intro j c hc
  let a:=anchors.frozen (menu.index j).val
  let H:=frozen_mean_host N (a.mark,a.action) c
  let e:=menu.sourceAngle anchors hx stamp kernel frames j
  let key:=fun t:NativeMarkSource 96 (P.arity j)=>(e t,H)
  let Host:=(((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
    ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)))×(ObsOut→L[ℝ]Target)
  let op:=e.toContinuousLinearEquiv.toContinuousLinearMap.prod (0 : NativeMarkSource 96 (P.arity j)→L[ℝ]Host)
  have contract:‖op‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t=>by
    change max ‖e t‖ ‖(0:Host)‖≤1*‖t‖
    simp)
  have atW:c∈W.domain:=whole.symm ▸ hc
  obtain ⟨U,opened,smooth,inside⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive c (P.inDomain hc) (W.row_near c atW) j
  have actual:(P.original j).gaussianParameters c=(a.gaussianRaw book) ∘ key := by
    funext t
    have eqn:=read_corresponding_angle (menu.arity_eq j) (menu.gaussian_eq j c (congrFun metric c))
      (matchingAngularSpace_heq (menu.arity_eq j) t) (1:ℝ)
    simpa [key,e,H,a] using eqn
  have sk:ContDiff ℝ ∞ key:=e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.prodMk contDiff_const
  refine ⟨key ⁻¹' U,opened.preimage sk.continuous,by rw [actual]; exact smooth.comp sk.contDiffOn (fun _ h=>h),?_⟩
  intro θ a₀ ha
  have fit:a₀∈Icc (0:ℝ) r:=⟨ha.1,ha.2.trans (menu.radius.le.trans menu.scale_le)⟩
  have mem:key (a₀ • θ.val)∈U:=by simpa [key,e] using inside a₀ fit θ.val θ.property
  refine ⟨mem,?_⟩
  intro k hk
  have eqKey:key=fun t=>(0,H)+op t:=by funext t;simp [key,op,e]
  rw [actual,eqKey]
  apply (native_shifted_pullback_jet op contract (0,H) (a.gaussianRaw book) opened smooth _
    (by rw [←congrFun eqKey (a₀ • θ.val)];exact mem) k).trans
  simpa [op,e,H,a] using menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J
    price paid c (W.row_near c atW).le (W.frame_bound c atW) j a₀ fit θ.val θ.property k hk

open MeasureTheory Endpoint in
/-- The nonlinear angular comparison on this same room and on the full
original Haar body, for arbitrary fixed-cardinality exact moment nodes. -/
def MaterialHaarRoom.FrozenMomentResponses {P₀:Type*}
    {law:P₀→∀k,Measure (NativeMarkSource 96 k)} {body:P₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} (P:MaterialHaarRoom law body N₀ y)
    (degree m:ℕ) (price coord:ℝ) : Prop :=
  ∀ (j:Fin P.count) (c:Model),c∈P.window→∀(d:ℝ)(slots:ℕ)
    (rule:NativeFixedMomentPacket P.arity degree slots)
    (response:((StrongDual ℝ Model × ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
      ((Model→L[ℝ]Model→L[ℝ]ℝ) × (Target × Target))))×Model)→ℝ),
    ContDiff ℝ ∞ response→∀ (Y:Model)(profileFee:ℝ),0≤profileFee→
    (∀θ:nativeMomentBody P.arity,∀t∈Icc (0:ℝ) P.samplingRadius,∀k≤degree+1+m,
      let mark:=P.sheetPolynomial j 1 (c,(P.original j).offset c+t • θ.val j) d
      ‖iteratedFDeriv ℝ k response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)‖≤profileFee) →
    let J:=degree+1+m
    let jets:=fun θ:nativeMomentBody P.arity=>
      let mark:=P.sheetPolynomial j 1 (c,(P.original j).offset c+P.samplingRadius • θ.val j) d
      iteratedFDeriv ℝ m (fun u:Model=>response ((mark.frequency,(mark.damping,
        (mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0)))),u)) Y
    ‖rule.atoms.read jets-∫θ,jets θ ∂(nativeMomentHaar P.arity)‖≤
      (nativeMomentHaar P.arity).real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profileFee*(max 1 price)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*P.samplingRadius^(degree+1)

open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.frozen_moment_responses
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)}
    {upper rawCost margin:ℝ} (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (source:∀ j:Fin P.count,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j))
    (degree m:ℕ) (price:ℝ) (paid:book.GaussianJets δ₁ upper (degree+1+m) price)
    (coord:ℝ) (one:1≤coord) (forward:‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord) :
    P.FrozenMomentResponses degree m price coord := by
  intro j c hc d slots rule response reg Y fee hfee read
  let coefficient:=fun p:NativeMomentSpace P.arity×(ℝ×Model)=>repeatGroundCoefficient 1
    (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • p.1 j) p.2.1)
  have member:c∈W.domain:=whole.symm ▸ hc
  exact menu.fixed_moment_frozen_response anchors hx stamp kernel frames nominal registered
    positive metric j (source j) c (P.inDomain hc) (W.row_near c member) upper (W.frame_bound c member)
    degree slots m rule price paid coord one forward backward d coefficient (fun _=>Filter.EventuallyEq.rfl)
    0 response reg Y fee hfee read

/-- The complete Taylor coefficients of the polynomial chosen on the
compact-center collar have one joint angular, width and center price.
The source-to-sheet projection is a contraction for the physical product
menu. The width coordinate remains part of the derivative. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_joint_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ w:Vg,w≠0→0<met w w) (metric:N.metric=(fun _=>met))
    {Z:Set Model} (inside:Z⊆N.domain)
    (close:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (upper:ℝ) (boundedFrame:∀ z∈Z,‖N.frame z‖≤upper)
    (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (paid:book.GaussianJets δ₁ upper J price)
    (rows:WeightedJetBound J v Z N.row R) (jets:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framesPaid:WeightedJetBound J v Z N.frame S)
    (j:Fin P.count) {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j)) (contract:‖project‖≤1)
    (Kθ:Set Θ) (cap:ℝ) (hcap:0≤cap) (angleBound:∀ θ∈Kθ,‖θ‖≤cap)
    (projects:MapsTo project Kθ (bodies i (P.sheet j) (P.arity j)))
    {count:ℕ} (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (same:∀ θ∈Kθ,∀ z∈Z,∀ d:ℝ,coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • project p.1) p.2.1))
    (l:Fin count) :
    WeightedJetBound J v {p:Θ×(ℝ×Model)|p.1∈Kθ ∧ p.2.2∈Z}
      (fun p=>let mark:=coefficient p
        (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l)))))
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J) := by
  let slot:anchors.Label i true:=(menu.index j).val
  let fixed:=anchors.frozen slot
  let stem:=(fixed.mark,fixed.action)
  obtain ⟨live,zmem,pair⟩:=registered j
  let addr:=anchors.matched slot live zmem
  let T:=book.template i true addr.room
  let cell:=T.cell addr.center
  let src:=T.source addr.center.val
  let key:=addr.haarSheet (registry:=book)
  let L:=bodies i key cell.d
  let μ:=laws i key cell.d
  let angle:Θ→L[ℝ]NativeMarkSource 96 cell.d:=
    (menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp project
  let O:=(fun w:((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
    ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))=>w.2.1) ⁻¹' {C | Surjective C} ∩
      Metric.ball ((addr.mark,addr.action),addr.nominalJetPair book) r
  obtain ⟨opened,og,regular,works,guard⟩:=addr.gaussian_guard_domain book
  have raw (z:Model) (hz:z∈Z):frozen_mean_jet N stem z∈O:=by
    have move:_root_.Dist.dist stem (addr.mark,addr.action)<δ₁:=
      ((anchors.family i true slot.1).stem_near slot.2 live zmem).trans_le (by linarith only [δpos])
    have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (addr.nominalJetPair book)<δ₁:=by
      rw [show addr.nominalJetPair book=nominal from pair]
      exact close z hz
    exact ⟨N.onto z (inside hz),(max_lt_iff.mpr ⟨move,fits⟩).trans_le δsmall⟩
  have scaled:P.samplingRadius∈Icc 0 r:=⟨P.radius_pos.le,menu.radius.le.trans menu.scale_le⟩
  have jetsPaid:=jointPhysicalGaussianRaw_from_joint_jet j₀ met eb src cell positive L μ og regular O
    opened (fun w hw=>(works w hw).1) (fun w hw=>(works w hw).2) N stem angle r P.samplingRadius cap scaled
    hcap Kθ angleBound inside v small J hp rows jets framesPaid raw
    (fun θ hθ z hz=>guard _ (raw z hz) _ scaled _ (menu.sourceAngle_maps anchors hx stamp kernel frames j
      (projects hθ)))
    (fun θ hθ z hz=>menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J price paid
      z (close z hz).le (boundedFrame z hz) j P.samplingRadius scaled (project θ) (projects hθ))
  have angleLe:‖angle‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    change ‖menu.sourceAngle anchors hx stamp kernel frames j (project θ)‖≤1*‖θ‖
    rw [LinearIsometryEquiv.norm_map]
    exact (project.le_opNorm θ).trans (mul_le_mul_of_nonneg_right contract (norm_nonneg _))
  have hr:0≤r:=δpos.le.trans δsmall
  have hangle:r*‖angle‖*max cap 1≤r*max cap 1:=by
    calc
      _ ≤ r*1*max cap 1:=by gcongr
      _ = _:=by rw [mul_one]
  have host:max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S)≤
      max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S):=
    max_le_max hangle (max_le_max (max_le_max (anchors.stem_le slot) le_rfl) le_rfl)
  have hostNonneg:0≤max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S):=
    (mul_nonneg (mul_nonneg hr (norm_nonneg _)) ((show (0:ℝ)≤1 from zero_le_one).trans (le_max_right _ _))).trans
      (le_max_left _ _)
  have enlarge:(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*
        max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S))^J≤
      (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*
        max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J:=by
    gcongr
  refine ⟨jetsPaid.1.trans enlarge,?_⟩
  intro k hk p hp₀
  obtain ⟨θ,d,z⟩:=p
  have eqn:=menu.coefficient_gaussian_jet_eq anchors hx stamp kernel frames metric j
    project coefficient θ d z (same θ hp₀.1 z hp₀.2 d) l k
  rw [eqn]
  exact (jetsPaid.2 k hk (θ,(d,z)) hp₀).trans enlarge

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
