import CriticalEmbedding.Coefficients.Shape.OrderedQuartics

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
/-- Choose the sampling radius and tolerance from the original material rooms.
All later finite reader orders use that same radius. The Gaussian table,
its spatial domain and its prices are selected together at the reached point. -/
theorem OriginalTerminalTemplates.first_gaussian_material_program
    (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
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
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      ∃ physical>0,book.WholeHaarFloor δ₁ strength 3 physical ∧
      ∃ γ>0,A.CoordinateMargin physical γ ∧
      ∃ M₀>0,book.WholeHaarPrice δ₁ 3 0 M₀ ∧
      ∃ K₀>0,∃ K₁>0,∃ price>0,book.WholeHaarPrice δ₁ 3 1 price ∧
      ∃ «λ»>0,∃ gaussianValue>0,book.GaussianBounds δ₁ 3 «λ» gaussianValue ∧
      ∃ scalar>0,∃ angularCap>0,
      let tol:=δ₁/8
      ∃ η>0,η+tol≤δ₁/2 ∧
        (‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2 ∧
      ∃ Kfast>0,∀ stage m₁:ℕ,
      let returns:=nativeGridFeedbackDepth n stage
      let J:=quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      ∃ K>0,∀ b:ℝ,0<b →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let R:=max 1 (tol+Kfast+η)
      let host:=max (max A.stemBudget (max R R)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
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
      let w₀ := funded i (centers i) start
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
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (band loss:ℝ),
        (band=blockExponent stage ∨ band=blockExponent stage+2*par.β) → 0≤loss → loss≤2*par.η →
        let exponent:=band-2*par.β-2*loss
        let t:=(1+b)*Real.sqrt (state.amplitude^exponent)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
            EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:A.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt A hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow A hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                  WeightedJetBound J bslow Z (P.templateRaw (menu.slots A hx _ _ _)) slow) ∧
                P.PolynomialGaussianBounds P.samplingRadius «λ» gaussianValue ∧
                (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  P.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
                    (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max A.stemBudget (max R R)) 2))^J)) ∧
                ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                  (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent stage/4096)
                  (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
                  (blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
                  let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block stage) g Fout
                    smoothFout αt slopePos slopeOne stage fine finePos smallFine state phase wave
                  let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                  P.PhysicalMeanPrice (menu.slots A hx _ _ _) site i J v scalar (unit:ℝ) := by
  classical
  obtain ⟨δ₁,hδ,small,A,physical,hphys,floor,γ,hγ,coord,readers,M₀,hM,value,haar,
    «λ»,«hλ»,gaussianValue,hg,gauss,gaussJets⟩ :=
    book.original_anchored_gaussian_stage_prices hr charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom hw rawSmooth hd hsf hds solve.2.1
      positive isHaar compact mass strength 3 (lt_of_lt_of_le zero_lt_one hs)
  obtain ⟨K₀,hK₀,R₀⟩:=readers 0
  obtain ⟨K₁,hK₁,R₁⟩:=readers 1
  obtain ⟨price,hp,first⟩:=haar 1
  obtain ⟨scalar,hscalar,angularCap,hcap,osc,hOsc,margin,Kfast,hfast,buy⟩:=
    A.first_gaussian_material_and_coefficient_prices (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass physical γ M₀ K₀ K₁ price δ₁ hγ hM.le hK₁.le hp.le floor value first
      coord (R₀ δ₁ le_rfl) (R₁ δ₁ le_rfl) haar «λ» gaussianValue gauss gaussJets
  refine ⟨δ₁,hδ,small,A,physical,hphys,floor,γ,hγ,coord,M₀,hM,value,K₀,hK₀,K₁,hK₁,
    price,hp,first,«λ»,«hλ»,gaussianValue,hg,gauss,scalar,hscalar,angularCap,hcap,?_⟩
  intro tol
  let η:=min osc tol
  have ht:0<tol:=div_pos hδ (by norm_num)
  have hη:0<η:=lt_min hOsc ht
  have fit:η+tol≤δ₁/2:=by
    calc
      η+tol≤tol+tol:=add_le_add (min_le_right _ _) le_rfl
      _≤δ₁/2:=by dsimp only [tol]; linarith only [hδ]
  have coeffPos:0≤(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀):=
    mul_nonneg (mul_nonneg (norm_nonneg _) hK₁.le) (add_nonneg hp.le hM.le)
  refine ⟨η,hη,fit,(mul_le_mul_of_nonneg_left (min_le_left _ _) coeffPos).trans_lt margin,
    Kfast,hfast,?_⟩
  intro stage m₁ returns J
  have inside:δ₁/2≤δ₁:=half_le_self hδ.le
  obtain ⟨K,hK,pay⟩:=readers (J+513)
  exact ⟨K,hK,fun b hb=>buy stage m₁ K (δ₁/2) tol η b hη (min_le_left _ _) hb fit
    le_rfl inside (pay (δ₁/2) inside)⟩

include hh rawSmooth in
/-- A single first purchase of a reached chart produces the actual menu,
its exact labels, and a spatial neighborhood with the prepaid support
ball. The two-sided frame estimate is obtained from the initial normal
columns of this very start. -/
theorem OriginalTerminalTemplates.Anchors.reached_polar_support_room
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (physical γ M₀ K:ℝ) (hγ:0<γ)
    (first:book.WholeHaarFloor δ₁ strength 1 physical) (all:book.WholeHaarPrice δ₁ 1 0 M₀)
    (coordinate:anchors.CoordinateMargin physical γ)
    (bought:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K)
    (metricPos:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (centers:«ι»→Model) (start:Local) (Fbar:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar)
    (hi:∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x)) (small:(terminalWidth:ℝ)≤1)
    (y:Model) :
    let i:=rooms.chart a
    let center:=centers i
    let x:=(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)
    let w₀:=funded i center start
    let V:=w₀.point ⁻¹' roomBase a
    let w:=workingShapeWindow w₀ V V
    let frame:=actualFrame a i (w.point)
    let f₀:=nativePosition (Fout ∘ (pull i)) center terminalWidth
    let f₁:=nativePosition (Fbar ∘ (pull i)) center terminalWidth
    let actual:=fun z=>(carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) z).comp
      (terminalHeldStrength frame w.C z)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
      (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center start →
    ∀ innerY:y∈V,∀ hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target,
    let hx: x∈(extChartAt IM (chart i)).source := (extChartAt IM (chart i)).map_target hy
    ∀ (σ:ℝ) (N:NormalMeanChart Vg qFrame Fbar (native.chart i) σ), y∈N.domain →
    AffineMeasuredShapeChart j₀ Fbar (native.chart i) σ y actual N →
    N.stress=j₀ → N.metric y=met → ∀ demand:Model→StrongDual ℝ Vg,N.forcing=ᶠ[𝓝 y] demand →
    OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y →
    _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δ₁ →
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P,
      P.count≤∑ l:«ι»,Fintype.card (anchors.Label l true) ∧
      ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆P.window ∧
        ∀ z∈W,(∀ j,‖P.vector z j‖≤‖met.symm.toContinuousLinearMap‖*K*M₀+γ/2) ∧
          (∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,γ/2≤ inner ℝ (P.vector z j) u) ∧
          Metric.closedBall (0:CriticalEmbedding.E n) (γ/2)⊆convexHull ℝ (range (P.vector z)) := by
  intro i center x w₀ V w frame f₀ f₁ actual native paid innerY hy hx σ N yN affine stress metric
    demand force hits «near»
  obtain ⟨_,frameBound,frameFloor⟩ := reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=j₀) a centers start Fbar hf hi small y paid innerY σ N yN affine
  obtain ⟨P,same,signed,⟨menu⟩⟩ := anchors.reached_material_haar_room
    (N:=N) (i:=i) (y:=y) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx a charts center hy rfl solve hs rangeχ
    marked imm rad geom rot hd hflag hsite smooth metricPos stress (haar i) (compact i) (mass i)
    yN demand force hits («near».trans_le δsmall)
  refine ⟨P,same,signed,menu,menu.count_uniform anchors hx _ _ _,?_⟩
  exact menu.reached_support_window (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy rfl solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    rfl innerY strength 1 physical γ M₀ K hγ first all coordinate bought stress metric frameBound
    (fun t=>(frameFloor t).1) «near».le


include hh rawSmooth in
/-- First purchase of the complete finite-template raw window at the
reached physical slot. The margin between the actual frame norm and two
leaves an open perturbation tube for every later derivative order. -/
theorem OriginalTerminalTemplates.Anchors.reached_polar_template_room
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (physical γ M₀ K:ℝ) (hγ:0<γ)
    (first:book.WholeHaarFloor δ₁ strength 2 physical) (all:book.WholeHaarPrice δ₁ 2 0 M₀)
    (coordinate:anchors.CoordinateMargin physical γ)
    (bought:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K)
    (metricPos:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (centers:«ι»→Model) (start:Local) (Fbar:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar)
    (hi:∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x)) (small:(terminalWidth:ℝ)≤1)
    (y:Model) :
    let i:=rooms.chart a
    let center:=centers i
    let x:=(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)
    let w₀:=funded i center start
    let V:=w₀.point ⁻¹' roomBase a
    let w:=workingShapeWindow w₀ V V
    let frame:=actualFrame a i (w.point)
    let f₀:=nativePosition (Fout ∘ (pull i)) center terminalWidth
    let f₁:=nativePosition (Fbar ∘ (pull i)) center terminalWidth
    let actual:=fun z=>(carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) z).comp
      (terminalHeldStrength frame w.C z)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
      (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center start →
    ∀ innerY:y∈V,∀ hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target,
    let hx: x∈(extChartAt IM (chart i)).source := (extChartAt IM (chart i)).map_target hy
    ∀ (σ:ℝ) (N:NormalMeanChart Vg qFrame Fbar (native.chart i) σ), y∈N.domain →
    AffineMeasuredShapeChart j₀ Fbar (native.chart i) σ y actual N →
    N.stress=j₀ → N.metric y=met → ∀ demand:Model→StrongDual ℝ Vg,N.forcing=ᶠ[𝓝 y] demand →
    OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y →
    _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δ₁ →
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P,
      Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) ∧
      P.count≤∑ l:«ι»,Fintype.card (anchors.Label l true) ∧
      let nominal:=(originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
      menu.CommonPair anchors hx _ _ _ nominal ∧
        Nonempty (menu.TemplateWindow anchors hx _ _ _ nominal 2
          (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1)+1) (γ/2)) := by
  intro i center x w₀ V w frame f₀ f₁ actual native paid innerY hy hx σ N yN affine stress metric
    demand force hits «near»
  obtain ⟨_,frameBound,frameFloor⟩ := reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=j₀) a centers start Fbar hf hi small y paid innerY σ N yN affine
  obtain ⟨P,same,signed,menu,receipt⟩ := anchors.reached_material_haar_room_with_window
    (N:=N) (i:=i) (y:=y) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx a charts center hy rfl solve hs rangeχ
    marked imm rad geom rot hd hflag hsite smooth metricPos stress (haar i) (compact i) (mass i)
    yN demand force hits («near».trans_le δsmall)
  refine ⟨P,same,signed,menu,receipt,menu.count_uniform anchors hx _ _ _,?_,?_⟩
  · exact menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      anchors hx a charts center hy rfl solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  · exact menu.reached_template_window (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      anchors hx a charts center hy rfl solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      rfl innerY strength 2 physical γ M₀ K hγ first all coordinate bought stress metric
      (frameBound.trans_lt (by norm_num)) (fun t=>(frameFloor t).1) «near»

end FirstAnchoredMenu

/-- Fix the positive half of the two signed menus already paid at this
material point. Reindex its actual finite set, restrict its original
Haar laws, and put all columns in one graph of the reached full row. -/
theorem FullNormalMeanPaymentAt.material_haar_room_at_radius
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (d₀ : ℝ) (hd₀ : 0<d₀) (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand d₀) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.samplingRadius=r ∧ P.window⊆Metric.ball y d₀ ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  classical
  let S := {v : Vg | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) j₀ g (point y,v)=1}
  obtain ⟨inside,same,_,signs⟩ := paid
  obtain ⟨indices,size,boxes,covered⟩ := signs true
  have center : y∈Metric.closedBall y d₀ := Metric.mem_closedBall_self hd₀.le
  have atN := inside center
  obtain ⟨nullity,v,member,unit⟩ := actual_full_row_unit_stress basis₀ «D» j₀ g x hx names (N.row y) (N.onto y atN)
  have readUnit (w : Vg) : nominalChartEnergy basis₀ (chart i) j₀ g (point y,w)=
      stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm w) ((originalChartTensorEquiv j₀ hx).symm w) := by
    rw [atPoint,nominalChartEnergy_original basis₀ (chart i) j₀ g x hx]
  obtain ⟨v₀,inSet,_,_⟩ := covered y center v member ((readUnit v).trans unit)
  let J := {u : S // u∈indices}
  letI : Fintype J := Fintype.ofFinset indices (fun _ => Iff.rfl)
  letI : Nonempty J := ⟨⟨v₀,inSet⟩⟩
  let count := Fintype.card J
  let index : Fin count ≃ J := (Fintype.equivFin J).symm
  have positiveCount : 0<count := Fintype.card_pos
  let rad := fun j : Fin count => size (index j).val
  have each (j : Fin count) :
      0<rad j ∧ ∃ l : pencilShell,∃ k : ℕ,∃ mark : Model→bodies i l k→MeanAngularMark n,
        let ν := compactMaterialHaar (bodies i l k) (laws i l k)
        0<ν univ ∧ Nonempty (MaterialHaarField N eb k (bodies i l k) (Metric.ball y (rad j)) r mark) ∧ ContDiffOn ℝ ∞ (fun z => N.primaryColumn z ν (mark z)) (Metric.ball y (rad j)) ∧
        ∀ z∈Metric.ball y (rad j),
          Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
          ∀ w∈Metric.ball (index j).val.val (rad j),
            (∀ t,0<(1:ℝ)*N.primaryIntegrand z (mark z t) w) ∧ 0<(1:ℝ)*N.primaryColumn z ν (mark z) w := by
    exact ActualNormalBox.haar_column_with_field (names:=names) (atlas:=atlas) (g:=g) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart i (laws i) (bodies i) N metricPos stressEq isHaar
      compact mass r 1 y (index j).val.val (rad j) (boxes (index j).val (index j).property)
  have hp (j : Fin count) := (each j).1
  choose sheet arity mark col using fun j => (each j).2
  let field := fun j => (col j).2.1.some
  have posR : 0<r := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,posR,_⟩ := boxes v₀ inSet
    exact posR
  obtain ⟨graph,graphInside⟩ := PrimaryGaussianTransport.exists_native_kernel_graph N y atN
  let coords : (N.row y).ker≃L[ℝ]CriticalEmbedding.E n := by
    let e := (stdOrthonormalBasis ℝ (N.row y).ker).repr.toContinuousLinearEquiv
    exact (congrArg (fun k => (N.row y).ker≃L[ℝ]CriticalEmbedding.E k) nullity).mp e
  let W := (Metric.ball y d₀ ∩ graph.domain) ∩ ⋂ j : Fin count,Metric.ball y (rad j)
  have openW : IsOpen W :=
    (Metric.isOpen_ball.inter graph.isOpen_domain).inter (isOpen_iInter_of_finite fun _ => Metric.isOpen_ball)
  have yc : y∈W := ⟨⟨Metric.mem_ball_self hd₀,graph.center_mem⟩,mem_iInter.mpr fun j => Metric.mem_ball_self (hp j)⟩
  have into (j : Fin count) : W⊆Metric.ball y (rad j) := fun _ hz => mem_iInter.mp hz.2 j
  let P : MaterialHaarRoom (laws i) (bodies i) N y :=
    { count:=count, positiveCount:=positiveCount, sheet:=sheet, arity:=arity, mark:=mark,
      graph:=graph, coordinates:=coords, window:=W, openWindow:=openW, atCenter:=yc,
      basis:=eb, samplingRadius:=r, radius_pos:=posR,
      original:=fun j => {
        anchor:=(field j).anchor, frequency:=(field j).frequency,
        angular:=(field j).angular, offset:=(field j).offset,
        offsetSmooth:=(field j).offsetSmooth.mono (into j),
        inside:=fun z hz t => (field j).inside z (into j hz) t,
        realizes:=fun z hz t => (field j).realizes z (into j hz) t },
      inGraph:=fun _ h => h.1.2, inDomain:=fun _ h => graphInside h.1.2, mass:=fun j => (col j).1,
      integrable:=fun z hz j => ((col j).2.2.2 z (into j hz)).1, regular:=fun j => (col j).2.2.1.mono (into j) }
  refine ⟨P,rfl,fun _ hz => hz.1.1,fun z hz => same (Metric.ball_subset_closedBall hz.1.1),?_⟩
  apply physical_menu_signed_of_unit_stresses (P.menu y P.atCenter) j₀ g x hx
  intro w ker uw
  obtain ⟨u,iu,yu,wu⟩ := covered y center w ker ((readUnit w).trans uw)
  let j := index.symm ⟨u,iu⟩
  have found : (index j).val=u := congrArg Subtype.val (index.apply_symm_apply ⟨u,iu⟩)
  have «near» : w∈Metric.ball (index j).val.val (rad j) := by simpa only [rad,found] using wu
  have sign := (((col j).2.2.2 y (into j yc)).2 w «near»).2
  refine ⟨j,?_⟩
  rw [P.menu_column y P.atCenter]
  simpa only [one_mul] using sign

theorem FullNormalMeanPaymentAt.material_haar_room
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (d₀ : ℝ) (hd₀ : 0<d₀) (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand d₀) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.window⊆Metric.ball y d₀ ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨P,_,sub,same,signed⟩ := FullNormalMeanPaymentAt.material_haar_room_at_radius
    (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand d₀ hd₀ x hx atPoint paid
  exact ⟨P,sub,same,signed⟩

/-- The unreduced local payment chooses its radius here; the point, kernel,
charged cells and Haar supports coincide with those in the one-radius case. -/
theorem FullNormalMeanLocalPayment.material_haar_room_at_radius
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (x : M) (hx : x∈(extChartAt IM (chart i)).source) (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.samplingRadius=r ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨d₀,pos,localPay⟩ := paid
  obtain ⟨P,rad,_,same,sign⟩ := FullNormalMeanPaymentAt.material_haar_room_at_radius (names:=names)
    (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand d₀ pos x hx atPoint localPay
  exact ⟨P,rad,same,sign⟩

theorem FullNormalMeanLocalPayment.material_haar_room
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (x : M) (hx : x∈(extChartAt IM (chart i)).source) (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨P,_,same,signed⟩ := FullNormalMeanLocalPayment.material_haar_room_at_radius
    (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand x hx atPoint paid
  exact ⟨P,same,signed⟩

end FundedMeanColumns

end MeasuredNormalMean

end OriginalReferenceSampling

#print axioms originalTerminalOrbitBook.templates
#print axioms OriginalTerminalTemplates.address_at
#print axioms OriginalTerminalTemplates.reached_box
#print axioms OriginalTerminalTemplates.Address.haar_field
#print axioms OriginalTerminalTemplates.reached_box_with_frame
#print axioms OriginalTerminalTemplates.Address.actualNormalBox
#print axioms projected_frame_relative_floor
#print axioms AffineMeasuredShapeChart.relative_frame_floor
#print axioms relative_frame_gain_on_ball
#print axioms FundedPolarChartCover.initial_gaussian_flight_threshold
#print axioms FundedPolarChartCover.initial_affine_flight_purchase
#print axioms OriginalTerminalTemplates.tested_haar_floor_of_gaussian
#print axioms OriginalTerminalTemplates.Address.ordinary_ratio_failure
#print axioms FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.ordinary_ratio_sheet_failure
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_prices
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_template_window
#print axioms first_flight_spatial_fields
#print axioms InitialAffineFlightPrices.on_first_band
#print axioms OriginalTerminalTemplates.Anchors.first_room_at_initial_entry
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_tested_feedback_window
#print axioms OriginalTerminalTemplates.Anchors.first_weak_window_at_initial_entry
#print axioms original_cutoff_stress_dual_price
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.integral_of_riesz_floor
#print axioms OriginalTerminalTemplates.Anchors.original_window_stress_margins
#print axioms PaidMaterialGrades.fixedFlight
#print axioms PaidMaterialGrades.blockGrades
#print axioms reached_mtj_frame_on_sampled_band_with_orders
#print axioms reached_mtj_forcing_plateau_on_sampled_band_with_orders
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_room_with_orders
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_window_of_source_with_orders
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_raw_with_rows_of_source_with_orders
#print axioms OriginalTerminalTemplates.Anchors.material_stages_with_purchased_scalar_with_orders
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.material_stage_windows_with_orders
#print axioms PurchasedNormalRowBounds.section_at
#print axioms PurchasedNormalRowBounds.unweighted_first
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_raw_with_metric_rows
#print axioms OriginalTerminalTemplates.Anchors.first_material_at_angular_scale_with_rows
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.run_of_full_rank_with_row_prices
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_priced_history_with_row_prices
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations_with_row_prices
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.row_prices_at_angular_radius
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations_with_orders
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.run_of_full_rank_with_orders
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_priced_history_with_orders
#print axioms OriginalTerminalTemplates.Anchors.first_weak_material_at_sampled_exponent
#print axioms OriginalTerminalTemplates.Anchors.first_weak_material_window_at_initial_entry
#print axioms OriginalWeakGaussianSamplingAt.with_material_quotes
#print axioms PreferredMeasuredGaussianProgram.first_quoted_gaussian_purchase
#print axioms OriginalTerminalTemplates.Anchors.initial_weak_material_quotes_all_stages
#print axioms OriginalWeakGaussianSamplingAt.with_all_stage_material_quotes
#print axioms PreferredMeasuredGaussianProgram.first_fixed_moment_gaussian_purchase
#print axioms PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_window_of_source
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_raw_with_rows_of_source
#print axioms OriginalTerminalTemplates.Anchors.material_stages_with_purchased_scalar
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.material_stage_windows
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.run_of_full_rank
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_full_rank
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_priced_history
#print axioms OriginalTerminalTemplates.Anchors.installed_first_weak_material_windows
#print axioms OriginalTerminalTemplates.Anchors.initial_weak_material_quotes
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initial_entries
#print axioms OriginalTerminalTemplates.Address.reference_onto
#print axioms OriginalTerminalTemplates.Address.action_eq_registered
#print axioms OriginalTerminalTemplates.Address.weak_read_at_registered
#print axioms FiniteGaussianChartRooms.original_preferred_weak_templates
#print axioms FiniteGaussianChartRooms.original_weak_gaussian_sampling_entrance
#print axioms FiniteGaussianChartRooms.original_weak_quartic_gaussian_purchase
#print axioms FiniteGaussianChartRooms.original_weak_rank_recovery_and_sampling
#print axioms OriginalTerminalTemplates.orbitBook
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_pair
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_physical_ground_pair
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.live_action
#print axioms AffineMeasuredShapeChart.frame_bound_at
#print axioms reached_polar_normal_frame_two_sided
#print axioms reached_nonordinary_frame_read
#print axioms reached_polar_normal_frame_bound
#print axioms OriginalTerminalTemplates.original_joint_haar_bounds
#print axioms OriginalTerminalTemplates.coordinate_haar_floor
#print axioms OriginalTerminalTemplates.HaarTrace.unit_floor
#print axioms OriginalTerminalTemplates.HaarTrace.reached_prices
#print axioms OriginalTerminalTemplates.has_anchors
#print axioms OriginalTerminalTemplates.Anchors.frozen_open_box
#print axioms OriginalTerminalTemplates.Anchors.frozen_box_on_ball
#print axioms OriginalTerminalTemplates.Anchors.material_haar_room_on_ball
#print axioms OriginalTerminalTemplates.Anchors.reached_material_haar_room_on_ball
#print axioms OriginalTerminalTemplates.Anchors.exists_physical_template_prices
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.raw_bound_at
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.closedBall_of_spatial_price
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.closedBall_of_row_frame
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.center_stress_test
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.relative_coordinate_margin
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.relative_template_window
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.relative_reader_threshold
#print axioms original_relative_reader_price
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.raw_spatial_price
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.count_le
#print axioms OriginalTerminalTemplates.Anchors.reached_material_haar_room
#print axioms OriginalTerminalTemplates.original_whole_haar_bounds
#print axioms OriginalTerminalTemplates.Address.jointColumnAtScale_at
#print axioms OriginalTerminalTemplates.whole_haar_bounds_before_scale
#print axioms OriginalTerminalTemplates.original_anchored_prices_before_scale
#print axioms MaterialHaarRoom.templateRaw_columns
#print axioms MaterialHaarRoom.templateRaw_weighted
#print axioms OriginalTerminalTemplates.Address.spatial_column_price
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.spatial_prices
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_common_pair
#print axioms OriginalTerminalTemplates.original_anchored_prices
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.layout_readings
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_support_window
#print axioms OriginalTerminalTemplates.Anchors.reached_polar_support_room
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.contains_iff
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.contains
#print axioms OriginalTerminalTemplates.Anchors.reached_polar_template_room
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.count_uniform
#print axioms OriginalTerminalTemplates.positive_column_ratio_of_gaussian
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_relative_window
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_prices
#print axioms OriginalTerminalTemplates.original_joint_haar_prices
#print axioms OriginalTerminalTemplates.HaarTrace.priced_column
#print axioms OriginalTerminalTemplates.HaarTrace.reached_nominal_pair
#print axioms OriginalTerminalTemplates.material_haar_room_of_addresses
#print axioms OriginalTerminalTemplates.reached_material_haar_room
#print axioms finite_refined_physical_mask_jets
#print axioms spatial_grid_part_zero_velocity
#print axioms placed_grid_part_material_table
#print axioms material_grid_part_forcing_price
#print axioms spatial_uncut_zero_on_subset
#print axioms compact_material_observer_error_price
#print axioms finite_material_weighted_observer_lattice_window
#print axioms finite_material_observer_lattice_window
#print axioms finite_material_lattice_window
#print axioms finite_placed_material_table_zero
#print axioms placed_material_table_zero
#print axioms MaterialHaarRoom.selected_table_zero_price
#print axioms spatial_table_placed_zero
#print axioms MaterialHaarRoom.selectedField_smooth
#print axioms ActualNormalBox.haar_column
#print axioms FullNormalMeanPaymentAt.material_haar_room
#print axioms FullNormalMeanLocalPayment.material_haar_room
#print axioms MaterialHaarRoom.signed_cover
#print axioms finite_mean_strain_observer
#print axioms finite_placed_mean_residual
#print axioms finite_reached_mean_residual
#print axioms selected_physical_mean_residual
#print axioms finite_placed_mean_demand
#print axioms measured_row_projection
#print axioms finite_reached_normal_mean_cover
#print axioms reached_finite_normal_mean_prices_all
#print axioms reached_priced_normal_mean_buffer
#print axioms reached_finite_normal_mean_prices
#print axioms finite_signed_normal_mean_prices
#print axioms finite_normal_mean_kernel_cells
#print axioms reached_signed_normal_mean_rooms
#print axioms normal_mean_room_open_patch
#print axioms normal_mean_room_open_box
#print axioms original_complete_first_pair_price_at
#print axioms original_complete_first_pair_price
#print axioms reached_normal_row_with_original_fast_price
#print axioms reached_spatial_row_pair_at_length
#print axioms reached_normal_row_first_jet_from_state
#print axioms reached_normal_row_on_purchased_subball
#print axioms reached_normal_forcing_price_on_subball
#print axioms finite_material_part_weight_scale
#print axioms original_mean_reader_at_reached_row
#print axioms reached_partitioned_mean_forcing_price
#print axioms reached_affine_normal_row_price
#print axioms reached_mtj_frame_on_feedback_lengths
#print axioms reached_frame_on_feedback_lengths
#print axioms firstMaterialProjectionPrice_pos
#print axioms initial_elected_affine_row_frame_prices
#print axioms reached_normal_projection_price
#print axioms firstRelativeFrameEntry_spec
#print axioms reached_relative_frame_on_flight
#print axioms reached_unscaled_affine_frame_price
#print axioms reached_affine_mtj_row_on_feedback_lengths
#print axioms reached_mtj_forcing_plateau
#print axioms OriginalTerminalTemplates.Anchors.reached_first_room_of_plateau
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.vector_oscillation
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.physical_margin
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.signed_at
#print axioms MaterialHaarRoom.unit_spatial_coefficients_with_support_prices
#print axioms MaterialHaarRoom.unit_spatial_coefficients_with_prices
#print axioms OriginalTerminalTemplates.Address.haar_gaussian_field
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian_at_shift
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_gaussian_germ
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_gaussian_jet_eq
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_joint_price
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.product_angle_norm
#print axioms OriginalTerminalTemplates.Anchors.angle_budget
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.gaussian_jet_at
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian_bounds
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_gaussian_bounds
#print axioms OriginalTerminalTemplates.whole_gaussian_prices_before_scale
#print axioms OriginalTerminalTemplates.whole_haar_bounds_before_strength
#print axioms OriginalTerminalTemplates.original_anchored_gaussian_prices_before_strength
#print axioms OriginalTerminalTemplates.original_anchored_gaussian_prices_all
#print axioms OriginalTerminalTemplates.original_prepaid_gaussian_bounds
#print axioms FiniteGaussianChartRooms.original_gaussian_sampling_entrance
#print axioms OriginalTerminalTemplates.original_anchored_gaussian_stage_prices
#print axioms OriginalTerminalTemplates.original_anchored_gaussian_prices
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_raw_with_rows
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_material_and_coefficient_prices
#print axioms FiniteGaussianChartRooms.original_quartic_gaussian_purchase
#print axioms PreferredMeasuredGaussianProgram.first_quartic_gaussian_purchase
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_material_from_prepaid_bounds
#print axioms OriginalRoomQuarticIteration.with_successor_entries
#print axioms PricedQuarticTerminalHistory.full_rank_quartic_windows
#print axioms OriginalRoomSignedIteration.at_feedback_order
#print axioms MeasuredQuarticTerminalRun.full_rank_quartic_iteration
#print axioms OriginalTerminalTemplates.Anchors.quartic_material_iterations
#print axioms OriginalQuarticShapePurchase.full_rank_gaussian_windows
#print axioms PreferredMeasuredGaussianProgram.quartic_gaussian_installation
#print axioms OriginalTerminalTemplates.Anchors.material_run_of_full_rank
#print axioms OriginalTerminalTemplates.Anchors.material_windows_of_full_rank
#print axioms OriginalTerminalTemplates.Anchors.quartic_material_installation
#print axioms PreferredMeasuredGaussianProgram.signed_material_installation
#print axioms OriginalTerminalTemplates.first_gaussian_material_program
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_material_price
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_raw
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_window
#print axioms OriginalTerminalTemplates.Anchors.first_feedback_window
#print axioms OriginalTerminalTemplates.Anchors.first_gaussian_flight_room
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.fieldRatio_eq
#print axioms MaterialHaarRoom.RadialGaussianReadings.joint_price
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.frozen_angular_jets
#print axioms MaterialHaarRoom.RadialGaussianReadings.frozen_angular_jets
#print axioms RadialFixedMomentPacket.frozen_response
#print axioms MaterialHaarRoom.FrozenAngularJets.radial_moment_response
#print axioms OriginalTerminalTemplates.Address.haar_gaussian_field_at_scale
#print axioms OriginalTerminalTemplates.tested_angular_haar_floor_of_gaussian
#print axioms OriginalTerminalTemplates.Anchors.material_haar_room_on_ball_at_scale
#print axioms OriginalTerminalTemplates.Anchors.reached_material_haar_room_on_ball_at_scale
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_pair_at_scales
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_physical_ground_pair_at_scales
#print axioms OriginalTerminalTemplates.whole_uniform_angular_haar_jets
#print axioms OriginalTerminalTemplates.original_anchored_gaussian_prices_uniform_scales
#print axioms OriginalTerminalTemplates.original_prepaid_gaussian_bounds_uniform
#print axioms OriginalTerminalTemplates.Anchors.initial_fixed_moment_quotes
#print axioms FiniteGaussianChartRooms.original_fixed_moment_quote_entrance
#print axioms finite_native_moment_layouts
#print axioms OriginalTerminalTemplates.Anchors.initial_fixed_moment_layouts
#print axioms OriginalTerminalTemplates.Anchors.initial_fixed_moment_packets
#print axioms finite_native_moment_rejection
#print axioms NativeFixedMomentPacket.material_remainder
#print axioms NativeFixedMomentPacket.frozen_response
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_frozen_response
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.frozen_moment_responses
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_coefficient_remainder
#print axioms NativeMomentStrata.select
#print axioms NativeFixedMomentPacket.physical_velocity
#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_strata
#print axioms OriginalTerminalTemplates.Anchors.first_fixed_moment_material_at_sampled_exponent
#print axioms OriginalTerminalTemplates.Anchors.first_weak_window_at_initial_entry_at_scale
#print axioms angular_sampling_scale_mem
#print axioms OriginalTerminalTemplates.Anchors.first_feedback_room
#print axioms reached_affine_row_on_feedback_lengths
#print axioms AffineMeasuredShapeChart.normalized_weighted_frame
#print axioms AffineMeasuredShapeChart.normalized_weighted_row
#print axioms NormalMeanChart.forcingPlateau_rank_ball
#print axioms reached_forcing_plateau_on_feedback_lengths
#print axioms reached_normal_mean_chart_rank_domain
#print axioms reached_normal_mean_chart
#print axioms FiniteGaussianChartRooms.original_signed_sampling_radius
#print axioms FiniteGaussianChartRooms.original_preferred_orbit_book
#print axioms FiniteGaussianChartRooms.original_rank_recovery_and_sampling
#print axioms MeasuredTerminalRunFor.full_rank_signed_iteration_with_initial_normals
#print axioms MeasuredTerminalRun.full_rank_signed_iteration_with_columns
#print axioms MeasuredTerminalRun.full_rank_signed_iteration
#print axioms OriginalTrueKernelNodes.on_original_cone
#print axioms MeasuredTerminalRun.signed_iteration
#print axioms funded_smoothed_signed_nodes
#print axioms original_smoothed_orbit_cells
#print axioms FiniteGaussianChartRooms.original_recovery_and_sampling

end OriginalFrozenTarget

#print axioms FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling_with_outer_shell
#print axioms FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance_with_outer_shell
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_priced_history_with_joint_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
