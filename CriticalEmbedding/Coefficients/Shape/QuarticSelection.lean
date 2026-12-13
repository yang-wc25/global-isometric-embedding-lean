import CriticalEmbedding.Coefficients.Shape.PurchasedStages
import CriticalEmbedding.Coefficients.Shape.StageWindows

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

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations_with_row_prices
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local)
    (signed:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol)
    (columns:∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center))
    (flight:ℕ→ℝ) (flightPos:∀ stage,0<flight stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll) (bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+flight 0) Λ entry₀ H maxμ)
    (curvature:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<αt) (μcap:αt≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀) :
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol + quote.Kfast + quote.η) ∧ inverseCost 0 = quote.K ∧
      ∀ keepRows : Bool, quote.QuarticStagesSelectingWithRowPrices
      (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun _ _=>MaterialAngularScales sampleAll r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout requestCaps guard gpos starts L α₀ flight := by
  classical
  obtain ⟨angularCap,_,η,_,_,_,Kfast,_,buy⟩:=
    quote.material_stage_windows_with_rows (keepRows:=true) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass cash allStages ht within
  let order:=fun j=>quarticFeedbackBase (grades.grade j (blocks.block (j+1)).grade) (nativeGridFeedbackDepth n j)
    (0:Fin 2).castSucc+3
  choose K hK stagePrice using fun j:ℕ=>buy j (blocks.block (j+1)).grade
  choose P hP colPrice Gcost hgCost fieldPrice evaluation using
    fun j:ℕ=>stagePrice j (flight j) (flightPos j)
  let R:=max 1 (tol+Kfast+η)
  let host:=max (max anchors.stemBudget (max R R)) 2
  let slow:=fun j=>max (((order j).factorial:ℝ)*P j*(1+((order j:ℝ)+1)*host)^(order j))
    (max (‖met.symm.toContinuousLinearMap‖*(((order j).factorial:ℝ)*K j*
       (1+((order j:ℝ)+1)*R)^(order j))) 1)
  let jointCost:=fun j=>((order j).factorial:ℝ)*Gcost j*
    (1+((order j:ℝ)+1)*max (r*max angularCap 1) host)^(order j)
  let unit:=fun j=>(evaluation j).2.choose
  let entry:=fun j=>(evaluation j).2.choose_spec.choose
  have entryPos:∀ j,0<entry j:=fun j=>(evaluation j).2.choose_spec.choose_spec.1
  obtain ⟨slot,member,windows⟩:=OriginalRoomQuarticIteration.with_successor_entries (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
    j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol signed entry entryPos
  let rowCost := fun j : ℕ => if j=0 then max 1 (tol + quote.Kfast + quote.η) else R
  let inverseCost := fun j : ℕ => if j=0 then quote.K else K j
  refine ⟨rowCost, inverseCost, by simp [rowCost], by simp [inverseCost], ?_⟩
  intro keepRows J₀ R₀ host₀ slow₀ joint₀ valueBound
  let scales:=fun j:ℕ=>if j=0 then slow₀ else slow j
  let joints:=fun j:ℕ=>if j=0 then joint₀ else jointCost j
  let units:=fun j:ℕ=>if j=0 then quote.unit else unit j
  refine ⟨scales,joints,units,by simp [scales],by simp [joints],by simp [units],?_,slot,member,?_⟩
  · intro j
    by_cases h:j=0
    · simp only [scales,if_pos h]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · simpa only [scales,if_neg h] using (evaluation j).1
  intro centers
  obtain ⟨small,budget,paid,zero,amplitude,table,atMaterial⟩:=windows centers
  refine ⟨small,budget,paid,zero,amplitude,table,?_⟩
  intro xm
  obtain ⟨y,coord,inner,hx,atState⟩:=atMaterial xm
  let a:=slot xm
  let i:=rooms.chart a
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard h₀ tail low
  obtain ⟨capped,source,ranked,«near»⟩:=atState stage state standard h₀ tail low
  have atPreferred:(extChartAt IM (chart i)) xm=atlas.chart i xm:=by
    change (extChartAt IM (chart i)) xm=(atlas.chart i).toPartialEquiv xm
    rw [charts i]
  have xy:centers i+(terminalWidth:ℝ) • y=(extChartAt IM (chart i)) xm:=coord.trans atPreferred.symm
  have target:centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target:=by
    rw [xy]
    exact (extChartAt IM (chart i)).map_source hx
  have inverse:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm:=by
    rw [xy,(extChartAt IM (chart i)).left_inv hx]
  have receipts:=columns a (member xm).1 (centers i)
  refine ⟨source,ranked,«near»,?_⟩
  by_cases initial:stage=0
  · subst stage
    have many:= (grades.orders 0 (blocks.block 1).grade).2
    have enough:max 1 (J₀+513)+1≤quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0):=by
      change J₀+514≤_ at many
      omega
    intro par band loss bandOK lossPos lossBound
    apply MaterialAngularScales.prove (δpos.trans_le δsmall)
    intro angularScale fitsAngle fixed
    obtain ⟨_,floorPay,valuePay,onePay,topPay,_⟩:=allStages.prices (anchors:=anchors) cash
    have supply:=anchors.first_material_at_angular_scale_with_rows (keepRows:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass quote (fun _=>angularScale)
      (fun _ _ _=>⟨fitsAngle,floorPay.take angularScale fitsAngle fixed,valuePay.take angularScale fitsAngle fixed,
        onePay.take angularScale fitsAngle fixed,topPay.take angularScale fitsAngle fixed⟩) (blocks.block 0).grade (flight 0) bill guard Λ entry₀ H maxμ (flightPos 0)
      entryOne bufferAt firstBand curvature μpos μcap rfl a (member xm).1 centers (starts i (centers i))
      small state guard (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0))
      standard source low enough (ordinary.prices 0).2.1 (h₀.trans entryPaid) receipts.1
      y inner xm hx target inverse ranked.2 «near»
    let exponent:=band-2*par.β-2*loss
    have fitBand:sampledFeedbackBand true par exponent:=materialWindowLoss.band par bandOK lossBound
    have coarse:exponent≤blockExponent 0:=by
      rcases bandOK with h | h <;> dsimp only [exponent] <;> rw [h] <;> linarith only [lossPos,par.beta_pos]
    obtain ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,⟨rawFee,rowBounds⟩,polynomial,coefficient,mean⟩:=supply par exponent fitBand coarse
    have common:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (U:=U) (terminalWidth:=terminalWidth)
      anchors hx a charts (centers i) target inverse solve hs rangeχ marked imm rad geom rot hd hsf hds hw
    refine ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,?_,polynomial,?_,?_,?_⟩
    · apply MaterialEstimateWithRows.of_pair
      · simpa only [scales,if_pos rfl] using rawFee
      · refine ⟨?_,W.registered_raw_window anchors hx _ _ _ domain common⟩
        simpa only [rowCost,inverseCost,if_pos rfl] using rowBounds
    · simpa only [joints,if_pos rfl] using coefficient
    · intro degree m price coord cost hcoord forward backward body
      exact ⟨W.frozen_moment_responses anchors hx _ _ _ domain common positive metric body
        degree m price cost coord hcoord forward backward,
        W.frozen_angular_jets anchors hx _ _ _ domain common positive metric (degree+1+m) price cost⟩
    intro win slopePos slopeOne fine finePos fineBound phase wave
    simpa only [units,if_pos rfl] using mean win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices 0).1
  · have below:state.amplitude≤entry stage:=by simpa only [if_neg initial] using capped
    have supply:=(evaluation stage).2.choose_spec.choose_spec.2 a (member xm).1 centers
      (starts i (centers i)) small state guard standard source (ordinary.prices stage).2.1 below
      receipts.2 receipts.1 y inner xm hx target inverse ranked.2 «near»
    intro par band loss bandOK lossPos lossBound
    apply MaterialAngularScales.prove (δpos.trans_le δsmall)
    intro angularScale fitsAngle fixed
    obtain ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,⟨rawFee,rowBounds⟩,polynomial,coefficient,mean⟩:=MaterialAngularScales.take (supply par band loss bandOK lossPos lossBound) angularScale fitsAngle fixed
    have common:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (U:=U) (terminalWidth:=terminalWidth)
      anchors hx a charts (centers i) target inverse solve hs rangeχ marked imm rad geom rot hd hsf hds hw
    refine ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,?_,polynomial,?_,?_,?_⟩
    · apply MaterialEstimateWithRows.of_pair
      · simpa only [scales,if_neg initial] using rawFee
      · refine ⟨?_,W.registered_raw_window anchors hx _ _ _ domain common⟩
        simpa only [rowCost,inverseCost,if_neg initial] using rowBounds
    · simpa only [joints,if_neg initial] using coefficient
    · intro degree m price coord cost hcoord forward backward body
      exact ⟨W.frozen_moment_responses anchors hx _ _ _ domain common positive metric body
        degree m price cost coord hcoord forward backward,
        W.frozen_angular_jets anchors hx _ _ _ domain common positive metric (degree+1+m) price cost⟩
    intro win slopePos slopeOne fine finePos fineBound phase wave
    simpa only [units,if_neg initial] using mean win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices stage).1

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticStagesSelectingWithJointPrices
    (keepRows : Bool) (rowCost inverseCost : ℕ → ℝ)
    (useAngle:ℕ→ℝ→(ℝ→Prop)→Prop) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ) : Prop :=
    let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let R₀:=max 1 (tol+quote.Kfast+quote.η)
    let host₀:=max (max anchors.stemBudget (max R₀ R₀)) 2
    let slow₀:=max ((J₀.factorial:ℝ)*quote.pJ*(1+((J₀:ℝ)+1)*host₀)^J₀)
      (max (‖met.symm.toContinuousLinearMap‖*((J₀.factorial:ℝ)*quote.K*(1+((J₀:ℝ)+1)*R₀)^J₀)) 1)
    let joint₀:=(J₀.factorial:ℝ)*quote.jointFee*
      (1+((J₀:ℝ)+1)*max (r*max quote.angularCap 1) host₀)^J₀
    let valueBound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
    ∃ slow jointCost:ℕ→ℝ,∃ unit:ℕ→ℝ≥0,
      slow 0=slow₀ ∧ jointCost 0=joint₀ ∧ unit 0=quote.unit ∧
      (∀ j,1≤slow j) ∧
      ∃ slot:M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
      ∀ centers:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,∃ budget:ℕ→ℝ,
        (∀ j,0<budget j ∧ budget j≤requestCaps j) ∧ budget 0=requestCaps 0 ∧
        installedQuarticAmplitude atlas blocks budget guard gpos=
          installedQuarticAmplitude atlas blocks requestCaps guard gpos ∧
        EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard gpos ∧
        ∀ xm:M,∃ y:Model,let a:=slot xm
        let i:=rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i xm ∧
        ∃ hx:xm∈(extChartAt IM (chart i)).source,∀ stage (state:State),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard gpos →
        state.amplitude≤finiteExitCap atlas blocks budget guard gpos stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        let J:=quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
          (0:Fin 2).castSucc+3
        let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
        let e := native.chart i
        let β := state.width*state.amplitude^(blocks.block stage).ε
        let σ := (terminalWidth:ℝ)*αt
        let Fn := installedPosition Fout state.position σ
        let Din := originalTransferDemand g Fn σ state.amplitude
        let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
          native.cutoff state.position Din
        let Fbar := installedPosition Fout pair.1 σ
        let w₀ := funded i (centers i) (starts i (centers i))
        let V := w₀.point ⁻¹' roomBase a
        let w := workingShapeWindow w₀ V V
        let frame := actualFrame a i (w.point)
        let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
        let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
        let base := terminalCarrierFrame w frame
        let strength₁ := terminalHeldStrength frame w.C
        let moved := carrierTransportedFrame f₀ f₁ base
        let actual := fun z => (moved z).comp (strength₁ z)
        let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
          (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers (starts i (centers i)) small stage state
        let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
          (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (terminalWidth:=terminalWidth) j₀ i a (centers i) y
        let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
          (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
        (Surjective (field y) ∧ OriginalTrueKernelNodes
          (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
          (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
          (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx
          (field y) (fderiv ℝ field y)) ∧
        _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol ∧
        ∀ (par:PhysicalFeedbackParameters n stage) (band loss:ℝ),
          (band=blockExponent stage ∨ band=blockExponent stage+2*par.β) → 0≤loss → materialWindowLoss interpolation par band loss →
          useAngle stage state.amplitude fun angularScale =>
          let exponent:=band-2*par.β-2*loss
          let t:=(1+flight stage)*Real.sqrt (state.amplitude^exponent)
          let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
          ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
            AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
            N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
            ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
              EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
              ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
                (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P angularScale,
                Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
                ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                  valueBound (γ/2),
                  Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                  W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                  MaterialEstimateWithRows keepRows (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                    WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) (slow stage))
                    (PurchasedNormalRowBounds N met J W.domain t (rowCost stage) (inverseCost stage) ∧
                      menu.RegisteredRawWindow anchors hx _ _ _ ∧
                      N.frame y=actual y ∧ ‖N.frame y‖≤1 ∧
                      y∈V ∧ menu.CommonPair anchors hx _ _ _ (old,fast) ∧
                      ∀ (d : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d price →
                      0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                        ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                        ‖θ‖ ≤ cap₀) →
                      ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
                      ∀ Z ⊆ P.window, ∀ R R₁ S : ℝ,
                      WeightedJetBound d v Z N.row R →
                      WeightedJetBound d v Z (fderiv ℝ N.row) R₁ →
                      WeightedJetBound d v Z N.frame S →
                      P.JointCoefficientPrice d v Z ((d.factorial:ℝ)*price*
                        (1+((d:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max R R₁)) S))^d)) ∧
                  P.PolynomialGaussianBounds P.samplingRadius quote.«λ» quote.gaussianValue ∧
                  (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                    P.JointCoefficientPrice J bslow Z (jointCost stage)) ∧
                  (∀ (degree m:ℕ) (price coord:ℝ),book.GaussianJets δ₁ 3 (degree+1+m) price →
                    1≤coord → ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord →
                    ‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord →
                    (∀ j:Fin P.count,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j)) →
                    P.FrozenMomentResponses degree m price coord ∧ P.FrozenAngularJets (degree+1+m) price) ∧
                  ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                    (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent stage/4096)
                    (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),

                    let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block stage) g Fout
                      smoothFout αt slopePos slopeOne stage fine finePos smallFine state phase wave
                    let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                      Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                    P.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J v scalar (unit stage:ℝ) true

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.joint_prices_at_angular_radius
    (rowCost inverseCost : ℕ → ℝ)
    (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ)
    (paid:quote.QuarticStagesSelectingWithJointPrices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun _ _=>MaterialAngularScales true r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight)
    (angularAt:ℕ→ℝ→ℝ) (within:∀ j:ℕ,∀ h:ℝ,0<h →
      h≤ installedQuarticAmplitude atlas blocks requestCaps guard gpos → angularAt j h∈Ioc 0 r) :
    quote.QuarticStagesSelectingWithJointPrices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight := by
  obtain ⟨slow,joint,unit,zeroS,zeroJ,zeroU,slowOne,slot,member,centers⟩:=paid
  refine ⟨slow,joint,unit,zeroS,zeroJ,zeroU,slowOne,slot,member,?_⟩
  intro center
  obtain ⟨small,budget,positive,first,same,table,points⟩:=centers center
  refine ⟨small,budget,positive,first,same,table,?_⟩
  intro x
  obtain ⟨y,coord,hx,stateAt⟩:=points x
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amplitude cap low
  obtain ⟨order,rank,error,takeRoom⟩:=stateAt stage state standard amplitude cap low
  refine ⟨order,rank,error,?_⟩
  intro par band loss hb hl window
  exact takeRoom par band loss hb hl window (angularAt stage state.amplitude)
    (within stage state.amplitude state.positive amplitude)

set_option maxHeartbeats 50000000 in
open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations_with_joint_prices
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local)
    (signed:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol)
    (columns:∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center))
    (flight:ℕ→ℝ) (flightPos:∀ stage,0<flight stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll) (bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+flight 0) Λ entry₀ H maxμ)
    (curvature:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<αt) (μcap:αt≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀) :
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol + quote.Kfast + quote.η) ∧ inverseCost 0 = quote.K ∧
      ∀ keepRows : Bool, quote.QuarticStagesSelectingWithJointPrices
      (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun _ _=>MaterialAngularScales sampleAll r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout requestCaps guard gpos starts L α₀ flight := by
  classical
  obtain ⟨angularCap,_,η,_,_,_,Kfast,_,buy⟩:=
    quote.material_stage_windows_with_rows (keepRows:=true) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass cash allStages ht within
  let order:=fun j=>quarticFeedbackBase (grades.grade j (blocks.block (j+1)).grade) (nativeGridFeedbackDepth n j)
    (0:Fin 2).castSucc+3
  choose K hK stagePrice using fun j:ℕ=>buy j (blocks.block (j+1)).grade
  choose P hP colPrice Gcost hgCost fieldPrice evaluation using
    fun j:ℕ=>stagePrice j (flight j) (flightPos j)
  let R:=max 1 (tol+Kfast+η)
  let host:=max (max anchors.stemBudget (max R R)) 2
  let slow:=fun j=>max (((order j).factorial:ℝ)*P j*(1+((order j:ℝ)+1)*host)^(order j))
    (max (‖met.symm.toContinuousLinearMap‖*(((order j).factorial:ℝ)*K j*
       (1+((order j:ℝ)+1)*R)^(order j))) 1)
  let jointCost:=fun j=>((order j).factorial:ℝ)*Gcost j*
    (1+((order j:ℝ)+1)*max (r*max angularCap 1) host)^(order j)
  let unit:=fun j=>(evaluation j).2.choose
  let entry:=fun j=>(evaluation j).2.choose_spec.choose
  have entryPos:∀ j,0<entry j:=fun j=>(evaluation j).2.choose_spec.choose_spec.1
  obtain ⟨slot,member,windows⟩:=OriginalRoomQuarticIteration.with_successor_entries (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
    j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol signed entry entryPos
  let rowCost := fun j : ℕ => if j=0 then max 1 (tol + quote.Kfast + quote.η) else R
  let inverseCost := fun j : ℕ => if j=0 then quote.K else K j
  refine ⟨rowCost, inverseCost, by simp [rowCost], by simp [inverseCost], ?_⟩
  intro keepRows J₀ R₀ host₀ slow₀ joint₀ valueBound
  let scales:=fun j:ℕ=>if j=0 then slow₀ else slow j
  let joints:=fun j:ℕ=>if j=0 then joint₀ else jointCost j
  let units:=fun j:ℕ=>if j=0 then quote.unit else unit j
  refine ⟨scales,joints,units,by simp [scales],by simp [joints],by simp [units],?_,slot,member,?_⟩
  · intro j
    by_cases h:j=0
    · simp only [scales,if_pos h]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · simpa only [scales,if_neg h] using (evaluation j).1
  intro centers
  obtain ⟨small,budget,paid,zero,amplitude,table,atMaterial⟩:=windows centers
  refine ⟨small,budget,paid,zero,amplitude,table,?_⟩
  intro xm
  obtain ⟨y,coord,inner,hx,atState⟩:=atMaterial xm
  let a:=slot xm
  let i:=rooms.chart a
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard h₀ tail low
  obtain ⟨capped,source,ranked,«near»⟩:=atState stage state standard h₀ tail low
  have atPreferred:(extChartAt IM (chart i)) xm=atlas.chart i xm:=by
    change (extChartAt IM (chart i)) xm=(atlas.chart i).toPartialEquiv xm
    rw [charts i]
  have xy:centers i+(terminalWidth:ℝ) • y=(extChartAt IM (chart i)) xm:=coord.trans atPreferred.symm
  have target:centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target:=by
    rw [xy]
    exact (extChartAt IM (chart i)).map_source hx
  have inverse:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm:=by
    rw [xy,(extChartAt IM (chart i)).left_inv hx]
  have receipts:=columns a (member xm).1 (centers i)
  refine ⟨source,ranked,«near»,?_⟩
  by_cases initial:stage=0
  · subst stage
    have many:= (grades.orders 0 (blocks.block 1).grade).2
    have enough:max 1 (J₀+513)+1≤quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0):=by
      change J₀+514≤_ at many
      omega
    intro par band loss bandOK lossPos lossBound
    apply MaterialAngularScales.prove (δpos.trans_le δsmall)
    intro angularScale fitsAngle fixed
    obtain ⟨_,floorPay,valuePay,onePay,topPay,_⟩:=allStages.prices (anchors:=anchors) cash
    have supply:=anchors.first_material_at_angular_scale_with_rows (keepRows:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass quote (fun _=>angularScale)
      (fun _ _ _=>⟨fitsAngle,floorPay.take angularScale fitsAngle fixed,valuePay.take angularScale fitsAngle fixed,
        onePay.take angularScale fitsAngle fixed,topPay.take angularScale fitsAngle fixed⟩) (blocks.block 0).grade (flight 0) bill guard Λ entry₀ H maxμ (flightPos 0)
      entryOne bufferAt firstBand curvature μpos μcap rfl a (member xm).1 centers (starts i (centers i))
      small state guard (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0))
      standard source low enough (ordinary.prices 0).2.1 (h₀.trans entryPaid) receipts.1
      y inner xm hx target inverse ranked.2 «near»
    let exponent:=band-2*par.β-2*loss
    have fitBand:sampledFeedbackBand true par exponent:=materialWindowLoss.band par bandOK lossBound
    have coarse:exponent≤blockExponent 0:=by
      rcases bandOK with h | h <;> dsimp only [exponent] <;> rw [h] <;> linarith only [lossPos,par.beta_pos]
    obtain ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,⟨rawFee,rowBounds⟩,polynomial,coefficient,mean⟩:=supply par exponent fitBand coarse
    have common:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (U:=U) (terminalWidth:=terminalWidth)
      anchors hx a charts (centers i) target inverse solve hs rangeχ marked imm rad geom rot hd hsf hds hw
    refine ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,?_,polynomial,?_,?_,?_⟩
    · apply MaterialEstimateWithRows.of_pair
      · simpa only [scales,if_pos rfl] using rawFee
      · have physical := source.native_source small
        have present : y ∈ N.domain := (buffer (Metric.mem_closedBall_self (by linarith only [ht]))).2
        obtain ⟨frameEq,frameUpper,_⟩ := reached_polar_normal_frame_two_sided
          (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
          (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
          (terminalWidth:=terminalWidth) (tensor:=j₀) a centers (starts i (centers i))
          _ physical.1 physical.2.1 small y receipts.1 inner _ N present frame
        refine ⟨?_,W.registered_raw_window anchors hx _ _ _ domain common,frameEq,frameUpper,
          inner,common,fun d₁ price cap₀ hp priced hc angles v short Z inside R R₁ S rows jets frames =>
            menu.common_coefficient_price anchors hx _ _ _ _ common positive metric
              (inside.trans P.inDomain) (fun z hz => W.row_near z (by rw [domain]; exact inside hz)) 3
              (fun z hz => W.frame_bound z (by rw [domain]; exact inside hz)) v short d₁ R R₁ S price hp priced
              rows jets frames cap₀ hc angles⟩
        simpa only [rowCost,inverseCost,if_pos rfl] using rowBounds
    · simpa only [joints,if_pos rfl] using coefficient
    · intro degree m price coord cost hcoord forward backward body
      exact ⟨W.frozen_moment_responses anchors hx _ _ _ domain common positive metric body
        degree m price cost coord hcoord forward backward,
        W.frozen_angular_jets anchors hx _ _ _ domain common positive metric (degree+1+m) price cost⟩
    intro win slopePos slopeOne fine finePos fineBound phase wave
    simpa only [units,if_pos rfl] using mean win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices 0).1
  · have below:state.amplitude≤entry stage:=by simpa only [if_neg initial] using capped
    have supply:=(evaluation stage).2.choose_spec.choose_spec.2 a (member xm).1 centers
      (starts i (centers i)) small state guard standard source (ordinary.prices stage).2.1 below
      receipts.2 receipts.1 y inner xm hx target inverse ranked.2 «near»
    intro par band loss bandOK lossPos lossBound
    apply MaterialAngularScales.prove (δpos.trans_le δsmall)
    intro angularScale fitsAngle fixed
    obtain ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,⟨rawFee,rowBounds⟩,polynomial,coefficient,mean⟩:=MaterialAngularScales.take (supply par band loss bandOK lossPos lossBound) angularScale fitsAngle fixed
    have common:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (U:=U) (terminalWidth:=terminalWidth)
      anchors hx a charts (centers i) target inverse solve hs rangeχ marked imm rad geom rot hd hsf hds hw
    refine ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,?_,polynomial,?_,?_,?_⟩
    · apply MaterialEstimateWithRows.of_pair
      · simpa only [scales,if_neg initial] using rawFee
      · have physical := source.native_source small
        have present : y ∈ N.domain := (buffer (Metric.mem_closedBall_self (by linarith only [ht]))).2
        obtain ⟨frameEq,frameUpper,_⟩ := reached_polar_normal_frame_two_sided
          (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
          (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
          (terminalWidth:=terminalWidth) (tensor:=j₀) a centers (starts i (centers i))
          _ physical.1 physical.2.1 small y receipts.1 inner _ N present frame
        refine ⟨?_,W.registered_raw_window anchors hx _ _ _ domain common,frameEq,frameUpper,
          inner,common,fun d₁ price cap₀ hp priced hc angles v short Z inside R R₁ S rows jets frames =>
            menu.common_coefficient_price anchors hx _ _ _ _ common positive metric
              (inside.trans P.inDomain) (fun z hz => W.row_near z (by rw [domain]; exact inside hz)) 3
              (fun z hz => W.frame_bound z (by rw [domain]; exact inside hz)) v short d₁ R R₁ S price hp priced
              rows jets frames cap₀ hc angles⟩
        simpa only [rowCost,inverseCost,if_neg initial] using rowBounds
    · simpa only [joints,if_neg initial] using coefficient
    · intro degree m price coord cost hcoord forward backward body
      exact ⟨W.frozen_moment_responses anchors hx _ _ _ domain common positive metric body
        degree m price cost coord hcoord forward backward,
        W.frozen_angular_jets anchors hx _ _ _ domain common positive metric (degree+1+m) price cost⟩
    intro win slopePos slopeOne fine finePos fineBound phase wave
    simpa only [units,if_neg initial] using mean win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices stage).1

#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations_with_joint_prices

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations_with_orders
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local)
    (signed:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol)
    (columns:∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center))
    (flight:ℕ→ℝ) (flightPos:∀ stage,0<flight stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll) (bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+flight 0) Λ entry₀ H maxμ)
    (curvature:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<αt) (μcap:αt≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀) :
    quote.QuarticStagesWithOrders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout requestCaps guard gpos starts L α₀ flight := by
  obtain ⟨_, _, _, _, paid⟩ := quote.quartic_iterations_with_row_prices (anchors:=anchors)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks)
    (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (charts:=charts) (solve:=solve)
    (hs:=hs) (rangeχ:=rangeχ) (marked:=marked) (imm:=imm) (rad:=rad) (geom:=geom) (rot:=rot) (hd:=hd)
    (hsf:=hsf) (hds:=hds) (hw:=hw) (L:=L) (α₀:=α₀) (hα:=hα) (smoothFout:=smoothFout) (positive:=positive)
    (isHaar:=isHaar) (compact:=compact) (mass:=mass) (cash:=cash) (tol:=tol) (ht:=ht) (within:=within)
    (requestCaps:=requestCaps) (guard:=guard) (gpos:=gpos) (starts:=starts) (signed:=signed)
    (columns:=columns) (flight:=flight) (flightPos:=flightPos) (comparison:=comparison)
    (velocity:=velocity) (ordinary:=ordinary) (physical:=physical) (γ:=γ) (scalar:=scalar)
    (allStages:=allStages) (bill:=bill) (Λ:=Λ) (entry₀:=entry₀) (H:=H) (maxμ:=maxμ) (entryOne:=entryOne)
    (bufferAt:=bufferAt) (firstBand:=firstBand) (curvature:=curvature) (μpos:=μpos) (μcap:=μcap)
    (entryPaid:=entryPaid)
  exact paid false

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local)
    (signed:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol)
    (columns:∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center))
    (flight:ℕ→ℝ) (flightPos:∀ stage,0<flight stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (allStages:anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1)
      (γ/2) scalar) (bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+flight 0) Λ entry₀ H maxμ)
    (curvature:let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<αt) (μcap:αt≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀) :
    quote.QuarticStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout requestCaps guard gpos starts L α₀ flight := by
  classical
  intro J₀ R₀ host₀ slow₀ joint₀ valueBound
  obtain ⟨angularCap,_,η,_,_,_,Kfast,_,buy⟩:=
    quote.material_stage_windows (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass cash allStages ht within
  let order:=fun j=>quarticFeedbackBase (blocks.block (j+1)).grade (nativeGridFeedbackDepth n j)
    (0:Fin 2).castSucc+3
  choose K hK stagePrice using fun j:ℕ=>buy j (blocks.block (j+1)).grade
  choose P hP colPrice Gcost hgCost fieldPrice evaluation using
    fun j:ℕ=>stagePrice j (flight j) (flightPos j)
  let R:=max 1 (tol+Kfast+η)
  let host:=max (max anchors.stemBudget (max R R)) 2
  let slow:=fun j=>max (((order j).factorial:ℝ)*P j*(1+((order j:ℝ)+1)*host)^(order j))
    (max (‖met.symm.toContinuousLinearMap‖*(((order j).factorial:ℝ)*K j*
       (1+((order j:ℝ)+1)*R)^(order j))) 1)
  let jointCost:=fun j=>((order j).factorial:ℝ)*Gcost j*
    (1+((order j:ℝ)+1)*max (r*max angularCap 1) host)^(order j)
  let unit:=fun j=>(evaluation j).2.choose
  let entry:=fun j=>(evaluation j).2.choose_spec.choose
  have entryPos:∀ j,0<entry j:=fun j=>(evaluation j).2.choose_spec.choose_spec.1
  obtain ⟨slot,member,windows⟩:=OriginalRoomQuarticIteration.with_successor_entries (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
    j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol signed entry entryPos
  let scales:=fun j:ℕ=>if j=0 then slow₀ else slow j
  let joints:=fun j:ℕ=>if j=0 then joint₀ else jointCost j
  let units:=fun j:ℕ=>if j=0 then quote.unit else unit j
  refine ⟨scales,joints,units,by simp [scales],by simp [joints],by simp [units],?_,slot,member,?_⟩
  · intro j
    by_cases h:j=0
    · simp only [scales,if_pos h]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · simpa only [scales,if_neg h] using (evaluation j).1
  intro centers
  obtain ⟨small,budget,paid,zero,amplitude,table,atMaterial⟩:=windows centers
  refine ⟨small,budget,paid,zero,amplitude,table,?_⟩
  intro xm
  obtain ⟨y,coord,inner,hx,atState⟩:=atMaterial xm
  let a:=slot xm
  let i:=rooms.chart a
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard h₀ tail low
  obtain ⟨capped,source,ranked,«near»⟩:=atState stage state standard h₀ tail low
  have atPreferred:(extChartAt IM (chart i)) xm=atlas.chart i xm:=by
    change (extChartAt IM (chart i)) xm=(atlas.chart i).toPartialEquiv xm
    rw [charts i]
  have xy:centers i+(terminalWidth:ℝ) • y=(extChartAt IM (chart i)) xm:=coord.trans atPreferred.symm
  have target:centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target:=by
    rw [xy]
    exact (extChartAt IM (chart i)).map_source hx
  have inverse:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm:=by
    rw [xy,(extChartAt IM (chart i)).left_inv hx]
  have receipts:=columns a (member xm).1 (centers i)
  refine ⟨source,ranked,«near»,?_⟩
  by_cases initial:stage=0
  · subst stage
    have many:= (native_quartic_moment_orders n 0 (blocks.block 1).grade).2
    have enough:max 1 (J₀+513)+1≤quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0):=by
      change J₀+514≤_ at many
      omega
    have supply:=anchors.first_weak_material_window_at_initial_entry
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass quote (blocks.block 0).grade (flight 0) bill guard Λ entry₀ H maxμ (flightPos 0)
      entryOne bufferAt firstBand curvature μpos μcap rfl a (member xm).1 centers (starts i (centers i))
      small state guard (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0))
      standard source low enough (ordinary.prices 0).2.1 (h₀.trans entryPaid) receipts.1
      y inner xm hx target inverse ranked.2 «near»
    intro par band loss bandOK lossPos lossBound
    obtain ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,rawFee,polynomial,coefficient,mean⟩:=supply par band loss bandOK lossPos lossBound
    refine ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,?_,polynomial,?_,?_⟩
    · simpa only [scales,if_pos rfl] using rawFee
    · simpa only [joints,if_pos rfl] using coefficient
    intro win slopePos slopeOne fine finePos fineBound phase wave
    simpa only [units,if_pos rfl] using mean win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices 0).1
  · have below:state.amplitude≤entry stage:=by simpa only [if_neg initial] using capped
    have supply:=(evaluation stage).2.choose_spec.choose_spec.2 a (member xm).1 centers
      (starts i (centers i)) small state guard standard source (ordinary.prices stage).2.1 below
      receipts.2 receipts.1 y inner xm hx target inverse ranked.2 «near»
    intro par band loss bandOK lossPos lossBound
    obtain ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,rawFee,polynomial,coefficient,mean⟩:=supply par band loss bandOK lossPos lossBound
    refine ⟨ht,N,frame,stress,metric,value,jet,P,window,force,graph,menu,receipt,W,buffer,
      domain,sign,?_,polynomial,?_,?_⟩
    · simpa only [scales,if_neg initial] using rawFee
    · simpa only [joints,if_neg initial] using coefficient
    intro win slopePos slopeOne fine finePos fineBound phase wave
    simpa only [units,if_neg initial] using mean win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices stage).1

section QuarticStageWindows

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09
open scoped NNReal

local notation:max "runOrd" t:arg => (fun k : Fin bCount => prefixRatio t k.castSucc)
local notation:max "runPulse" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "runDebit" t:arg => Hdebit ε (runOrd t) (runPulse t) (totalRatio τ t) strength

variable (schedule : Fin («D».beforePulse+1)→ℝ)
  (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
    ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
      (fun (_ : OldLine n) (_ : M) => (1 : ℝ))
      (fun k : Fin «D».beforePulse => prefixRatio schedule k.castSucc)
      (prefixRatio schedule (Fin.last «D».beforePulse)) (totalRatio τ schedule) strength).family
      (n := n) A) A price η u)
  (chosenSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names)
local notation "runColumns" => actualGraphColumns innerData f u physicalHeight s pl.immersive pl.door weak member₄
local notation "runTrajectory" => realize (n:=n) innerData runColumns initialGraphₚ width
  (fun k => A*prefixRatio schedule k.castSucc) pulseWidth (A*(runPulse schedule))
local notation "runLocal" => Window (Register n) (physicalTerminalLabels (runDebit schedule))
  (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)

/-- Retain the original entrance, height, first table and all window receipts.
Every positive stage has its paid Gaussian material rooms on the signed tail. -/
def OriginalTerminalTemplates.Anchors.QuarticMaterialRun
    (tol:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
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
        ∀ flight:ℕ→ℝ,(∀ j,0<flight j) →
          anchors.QuarticMaterialStages (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names)
          (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray)
          (q:=q) (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
            installedHeight.1 requestCaps guard positive starts L α₀ tol flight

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.material_run_of_full_rank
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (gpos:0<guard)
    (shapeOrder paidGrade:ℕ) (fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) (comparison velocity:ℕ→ℝ≥0)
    (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      j₀ basis₀ met eb chart laws bodies r tol requestCaps initialCaps guard gpos
      L α₀ shapeOrder paidGrade fixedCost history componentCaps) :
    anchors.QuarticMaterialRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      tol requestCaps initialCaps guard gpos L α₀ shapeOrder paidGrade fixedCost history componentCaps := by
  obtain ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,signed⟩:=run
  refine ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,?_⟩
  intro flight flightPos
  exact anchors.quartic_material_iterations (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names)
          (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray)
          (q:=q) (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (fund:=fund) (cap:=paidCap) (τ:=τ) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα heightOk.1
    positive isHaar compact mass cash tol ht within requestCaps guard gpos starts signed
    columns flight flightPos comparison velocity ordinary


def OriginalTerminalTemplates.Anchors.QuarticMaterialWindows
    (tol:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          anchors.QuarticMaterialRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            tol requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.material_windows_of_full_rank
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (gpos:0<guard)
    (axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ) (upper lower stageCost columnCost fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (source:FullRankQuarticWindows (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      j₀ basis₀ met eb chart laws bodies r tol requestCaps initialCaps guard gpos L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps) :
    anchors.QuarticMaterialWindows (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      tol requestCaps initialCaps guard gpos L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps := by
  obtain ⟨seeds₁,last,lastPos,buy⟩:=source
  refine ⟨seeds₁,last,lastPos,?_⟩
  intro requested requestedPos
  obtain ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,run,signed⟩:=
    buy requested requestedPos
  refine ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,run,?_⟩
  exact anchors.material_run_of_full_rank (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    (chosenSeeds:=seeds₁) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα positive isHaar
    compact mass cash tol ht within requestCaps initialCaps guard gpos shapeOrder paidGrade
    fixedCost history componentCaps comparison velocity ordinary signed


/-- Keep the chosen first-band radius while allowing later stages to use their requested radii. -/

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticRunWithRowPrices (keepRows : Bool)
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (firstFlight:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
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
        ∀ flight:ℕ→ℝ,(∀ j,0<flight j) → flight 0=firstFlight →
          if keepRows then
            ∃ rowCost inverseCost : ℕ→ℝ,
              rowCost 0=max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0=quote.K ∧
              quote.QuarticStagesSelectingWithRowPrices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
                (useAngle:=fun _ _=>MaterialAngularScales sampleAll r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
                (terminalWidth:=terminalWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl)
                (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q) (seeds:=chosenSeeds)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
                (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
                installedHeight.1 requestCaps guard positive starts L α₀ flight
          else
            quote.QuarticStagesWithOrders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
              (terminalWidth:=terminalWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl)
              (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q) (seeds:=chosenSeeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
              installedHeight.1 requestCaps guard positive starts L α₀ flight

end QuarticStageWindows
end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
