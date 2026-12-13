import CriticalEmbedding.Coefficients.Shape.AnchoredMenu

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

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence in
/-- Apply the interpolation and affine prices on the original observed collar.
The first derivative is paid on the same displaced ball as both vector fields. -/
theorem first_flight_spatial_fields
    {X Y Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (row:Model→X→L[ℝ]Y) (frame:Model→Y→L[ℝ]Z) (y:Model) (J:ℕ) (order:1≤J)
    (w u t:Installation.FiniteInstallationFamily.Scale) (tu:(t:ℝ)≤u) (uw:(u:ℝ)≤w)
    (moments:∀k:ℕ,((u:ℝ)/(w:ℝ))^(512+k)≤w)
    (r₁ r₂ f₂ A B η frameMotion:ℝ) (hη:0<η) (hFrame:0<frameMotion)
    (sr:ContDiffOn ℝ ∞ row (Metric.ball y (4*(u:ℝ))))
    (sf:ContDiffOn ℝ ∞ frame (Metric.ball y (4*(u:ℝ))))
    (low:WeightedJetBound 1 ⟨1,zero_lt_one⟩ (Metric.ball y (4*(u:ℝ))) row r₁)
    (high:WeightedJetBound (J+513) w (Metric.ball y (4*(u:ℝ))) row r₂)
    (frameHigh:WeightedJetBound (max 1 J) w (Metric.ball y (4*(u:ℝ))) frame f₂)
    (atRow:‖row y‖≤A) (atFirst:‖fderiv ℝ row y‖≤B) (atFrame:‖frame y‖≤1) :
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let R:=r₁*kernelGainConstant volume κ J+r₂*kernelTailConstant volume κ 512
    (1+|R| + |r₂|)*((t:ℝ)/(u:ℝ))≤η → (1+f₂)*((t:ℝ)/(u:ℝ))≤frameMotion →
    (∀z∈Metric.closedBall y (t:ℝ),‖row z-row y‖≤η) ∧
    (∀z∈Metric.closedBall y (t:ℝ),‖fderiv ℝ row z-fderiv ℝ row y‖≤η) ∧
    (∀z∈Metric.closedBall y (t:ℝ),‖frame z-frame y‖≤frameMotion) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) row (A+η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ row) (B+η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) frame (1+frameMotion) := by
  intro κ R fee frameFee
  have ratio:0≤(t:ℝ)/(u:ℝ):=div_nonneg t.property.le u.property.le
  have valueFee:1+r₂≤1+|R| + |r₂|:=by linarith only [abs_nonneg R,le_abs_self r₂]
  have firstFee:1+R≤1+|R| + |r₂|:=by linarith only [le_abs_self R,abs_nonneg r₂]
  have value:=first_flight_field_slice row y J w u t tu uw r₂ A η sr
    ⟨high.1,fun k hk=>high.2 k (by omega)⟩ atRow hη ((mul_le_mul_of_nonneg_right valueFee ratio).trans fee)
  have deriv:=normal_derivative_on_feedback_ball row y J order w u t tu moments r₁ B r₂ η hη sr
    (fun z hz=>by simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using low.2 1 le_rfl z hz)
    low.1 atFirst high ((mul_le_mul_of_nonneg_right firstFee ratio).trans fee)
  have columns:=first_flight_field_slice frame y J w u t tu uw f₂ 1 frameMotion sf frameHigh atFrame hFrame frameFee
  exact ⟨value.1,deriv.1,columns.1,value.2,deriv.2,columns.2⟩


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The fixed-cap spatial receipt quantifies over every subsequent position and
terminal scale. It can be retained when the first block and initial map are selected. -/
def FundedPolarChartCover.FirstSpatialBand
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ A B K limit η b Λ entry H maxμ:ℝ) : Prop :=
  ∀ (blocks:PhysicalTransferBlocks atlas) (order:ℕ),
    (blocks.block 0).grade=m₀ → max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ),0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width blocks.block g F μ L₀ a₀ lowCheck 0 order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) 0 state →
    (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let u:=β*state.amplitude^(blockExponent 0/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      (∀ z∈atlas.observationSet centers width i,
        ∀ k≤max 1 (J+513),‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
      ∀ (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Vg qFrame Fbar e σ),
      ‖actual y‖≤U₀ → ‖N.frame y‖≤1 → AffineMeasuredShapeChart j₀ Fbar e σ y actual N →
      ∀ metric:Vg≃L[ℝ]StrongDual ℝ Vg,FullMetricRowJetPrice metric 1 K (N.row y) →
      ‖N.row y‖≤A → ‖fderiv ℝ N.row y‖≤B →
      ∀ (par:PhysicalFeedbackParameters n 0) (z₀:ℝ),sampledFeedbackBand true par z₀ →
      let d:=2*(b*Real.sqrt (state.amplitude^z₀))
      let E:=Metric.closedBall y d
      let motion:=min η (min limit ((1/8)/(1+|K|)))
      let G₁:=Fbar ∘ (e.symm:Model→M)
      let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
      let row:=physicalMaterialShapeRow j₀ σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ hd:0<d,d≤limit ∧ E⊆atlas.observationSet centers width i∩e.target ∧
      (∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖l‖≤Λ ∧
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint)) ∧
      (∀z∈E,‖N.row z-N.row y‖≤motion) ∧
      (∀z∈E,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤motion) ∧
      (∀z∈E,‖N.frame z-N.frame y‖≤min 1 η) ∧
      WeightedJetBound J ⟨d,hd⟩ E N.row (A+motion) ∧
      WeightedJetBound J ⟨d,hd⟩ E (fderiv ℝ N.row) (B+motion) ∧
      WeightedJetBound J ⟨d,hd⟩ E N.frame (1+min 1 η)

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Evaluate the first purchase at the installed state. The two spatial fields,
the derivative, the slope and the entire interpolation collar all refer to the
same chart and the same affine correction. -/
theorem InitialAffineFlightPrices.on_first_band
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low U₀ A B K limit η b:ℝ)
    (rowLow rowHigh frameLow frameHigh Λ entry:ℝ)
    (prices:InitialAffineFlightPrices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      m₀ (J+513) L₀ a₀ bill low U₀ A B K rowLow rowHigh frameLow frameHigh Λ)
    (flight:rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit η b entry)
    (limitPos:0<limit) (etaPos:0<η) :
    ∀ H:ℝ,0≤H → ∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L₀ a₀ bill low U₀ A B K limit η b Λ entry H maxμ := by
  intro H nonneg
  obtain ⟨maxμ,posμ,pay⟩:=prices H nonneg
  refine ⟨maxμ,posμ,?_⟩
  intro blocks order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point f₀
    y inner curvature actual N actualUpper frameUpper affine metric inverse atRow atFirst par z₀ band
    d E motion G₁ ref row
  obtain ⟨βpos,βone,upos,uβ,_,_,_,_,moments,_⟩:=
    native_flight_interpolation_window standard exponent par z₀ band.floor
  obtain ⟨_,four,betaAtlas,test⟩:=flight blocks centers width small F μ state standard exponent used
  obtain ⟨tpos,du,_,rowCost,_,frameCost,charts⟩:=test par z₀ band
  have hd:0<d:=mul_pos (by norm_num : 0<(2:ℝ)) tpos
  obtain ⟨collar,obs⟩:=charts a ha y inner
  let O:=Metric.ball y (4*u)
  have target:O⊆atlas.observationSet centers width i∩e.target:=Metric.ball_subset_closedBall.trans obs
  have atO:y∈O:=Metric.mem_ball_self (by linarith only [upos])
  have fit:O⊆Metric.closedBall y β:=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  obtain ⟨l,lowFee,highFee,_,frameFee⟩:=pay blocks.block 0 order grade enough centers width small μ hpμ cap
    g F smoothF state lowCheck source lowPaid βpos βone betaAtlas i O O Metric.isOpen_ball Subset.rfl
    (convex_ball y (4*u)) target
    (fun z hz=>curvature z (target hz).1) y atO fit actual actualUpper N
    affine metric inverse atRow atFirst
  obtain ⟨smooth,imm⟩:=physical_chart_immersion Fbar (source.native_source small).1
    (source.native_source small).2.1 e (native.maximal i)
  have rowSmooth:ContDiffOn ℝ ∞ N.row O:=
    (AffineMeasuredShapeChart.row_smooth_of_immersion j₀ Fbar e σ y actual N affine smooth imm).mono
      (fun z hz=>(target hz).2)
  have frameSmooth:ContDiffOn ℝ ∞ N.frame O:=
    (AffineMeasuredShapeChart.frame_smooth_of_immersion j₀ Fbar e σ y actual N affine smooth imm).mono
      (fun z hz=>(target hz).2)
  have positiveMotion:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have subset:E⊆atlas.observationSet centers width i∩e.target:=
    (Metric.closedBall_subset_closedBall (du.trans (by linarith only [upos] : u≤4*u))).trans obs
  have first:1≤1+|rowLow*kernelGainConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) J+
      rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512| + |rowHigh|:= by
    linarith only [abs_nonneg (rowLow*kernelGainConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) J+
        rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512),abs_nonneg rowHigh]
  have unit:u≤1:=uβ.trans βone
  have dsmall:d≤limit:=calc
    d=(d/u)*u:=by field_simp [upos.ne']
    _≤d/u:=mul_le_of_le_one_right (div_nonneg hd.le upos.le) unit
    _≤_:=le_mul_of_one_le_left (div_nonneg hd.le upos.le) first
    _≤motion:=rowCost
    _≤limit:=(min_le_right _ _).trans (min_le_left _ _)
  refine ⟨hd,dsmall,subset,l,?_⟩
  exact first_flight_spatial_fields N.row N.frame y J ord ⟨β,βpos⟩ ⟨u,upos⟩ ⟨d,hd⟩
    du uβ moments rowLow rowHigh frameHigh A B motion (min 1 η) positiveMotion (lt_min zero_lt_one etaPos)
    rowSmooth frameSmooth lowFee ⟨highFee.1,fun k hk=>highFee.2 k (by omega)⟩
    ⟨frameFee.1,fun k hk=>frameFee.2 k (by omega)⟩ atRow atFirst frameUpper rowCost frameCost

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Only the observation costs change. The represented smoothing pair
and the grade and exponent of every block are unchanged. -/
def materialObservationBlocks (blocks aux : ℕ → TransferBlock) (k : ℕ) : TransferBlock :=
  { (blocks k) with
    overlap := (aux k).overlap, partitionPrice := (aux k).partitionPrice,
    transitionPrice := (aux k).transitionPrice }

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
def FundedPolarChartCover.IntegralSpatialBand
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ A B K limit η b Λ entry H maxμ:ℝ) : Prop :=
  ∀ (blocks:PhysicalTransferBlocks atlas) (aux:ℕ→TransferBlock) (order:ℕ),
    (blocks.block 0).grade=m₀ → max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ),0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck 0 order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) 0 state →
    (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let u:=β*state.amplitude^(blockExponent 0/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      (∀ z∈atlas.observationSet centers width i,
        ∀ k≤max 1 (J+513),‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
      ∀ (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Vg qFrame Fbar e σ),
      ‖actual y‖≤U₀ → ‖N.frame y‖≤1 → AffineMeasuredShapeChart j₀ Fbar e σ y actual N →
      ∀ metric:Vg≃L[ℝ]StrongDual ℝ Vg,FullMetricRowJetPrice metric 1 K (N.row y) →
      ‖N.row y‖≤A → ‖fderiv ℝ N.row y‖≤B →
      ∀ (par:PhysicalFeedbackParameters n 0) (z₀:ℝ),sampledFeedbackBand true par z₀ →
      let d:=2*(b*Real.sqrt (state.amplitude^z₀))
      let E:=Metric.closedBall y d
      let motion:=min η (min limit ((1/8)/(1+|K|)))
      let G₁:=Fbar ∘ (e.symm:Model→M)
      let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
      let row:=physicalMaterialShapeRow j₀ σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ hd:0<d,d≤limit ∧ E⊆atlas.observationSet centers width i∩e.target ∧
      (∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖l‖≤Λ ∧
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint)) ∧
      (∀z∈E,‖N.row z-N.row y‖≤motion) ∧
      (∀z∈E,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤motion) ∧
      (∀z∈E,‖N.frame z-N.frame y‖≤min 1 η) ∧
      WeightedJetBound J ⟨d,hd⟩ E N.row (A+motion) ∧
      WeightedJetBound J ⟨d,hd⟩ E (fderiv ℝ N.row) (B+motion) ∧
      WeightedJetBound J ⟨d,hd⟩ E N.frame (1+min 1 η)

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
theorem InitialAffineFlightPrices.on_integral_band
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low U₀ A B K limit η b:ℝ)
    (rowLow rowHigh frameLow frameHigh Λ entry:ℝ)
    (prices:InitialAffineFlightPrices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      m₀ (J+513) L₀ a₀ bill low U₀ A B K rowLow rowHigh frameLow frameHigh Λ)
    (flight:rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit η b entry)
    (limitPos:0<limit) (etaPos:0<η) :
    ∀ H:ℝ,0≤H → ∃ maxμ>0,rooms.IntegralSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L₀ a₀ bill low U₀ A B K limit η b Λ entry H maxμ := by
  intro H nonneg
  obtain ⟨maxμ,posμ,pay⟩:=prices H nonneg
  refine ⟨maxμ,posμ,?_⟩
  intro blocks aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point f₀
    y inner curvature actual N actualUpper frameUpper affine metric inverse atRow atFirst par z₀ band
    d E motion G₁ ref row
  obtain ⟨βpos,βone,upos,uβ,_,_,_,_,moments,_⟩:=
    native_flight_interpolation_window standard exponent par z₀ band.floor
  obtain ⟨_,four,betaAtlas,test⟩:=flight blocks centers width small F μ state standard exponent used
  obtain ⟨tpos,du,_,rowCost,_,frameCost,charts⟩:=test par z₀ band
  have hd:0<d:=mul_pos (by norm_num : 0<(2:ℝ)) tpos
  obtain ⟨collar,obs⟩:=charts a ha y inner
  let O:=Metric.ball y (4*u)
  have target:O⊆atlas.observationSet centers width i∩e.target:=Metric.ball_subset_closedBall.trans obs
  have atO:y∈O:=Metric.mem_ball_self (by linarith only [upos])
  have fit:O⊆Metric.closedBall y β:=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  obtain ⟨l,lowFee,highFee,_,frameFee⟩:=pay (materialObservationBlocks blocks.block aux) 0 order grade enough centers width small μ hpμ cap
    g F smoothF state lowCheck source lowPaid βpos βone betaAtlas i O O Metric.isOpen_ball Subset.rfl
    (convex_ball y (4*u)) target
    (fun z hz=>curvature z (target hz).1) y atO fit actual actualUpper N
    affine metric inverse atRow atFirst
  obtain ⟨smooth,imm⟩:=physical_chart_immersion Fbar (source.native_source small).1
    (source.native_source small).2.1 e (native.maximal i)
  have rowSmooth:ContDiffOn ℝ ∞ N.row O:=
    (AffineMeasuredShapeChart.row_smooth_of_immersion j₀ Fbar e σ y actual N affine smooth imm).mono
      (fun z hz=>(target hz).2)
  have frameSmooth:ContDiffOn ℝ ∞ N.frame O:=
    (AffineMeasuredShapeChart.frame_smooth_of_immersion j₀ Fbar e σ y actual N affine smooth imm).mono
      (fun z hz=>(target hz).2)
  have positiveMotion:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have subset:E⊆atlas.observationSet centers width i∩e.target:=
    (Metric.closedBall_subset_closedBall (du.trans (by linarith only [upos] : u≤4*u))).trans obs
  have first:1≤1+|rowLow*kernelGainConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) J+
      rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512| + |rowHigh|:= by
    linarith only [abs_nonneg (rowLow*kernelGainConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) J+
        rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512),abs_nonneg rowHigh]
  have unit:u≤1:=uβ.trans βone
  have dsmall:d≤limit:=calc
    d=(d/u)*u:=by field_simp [upos.ne']
    _≤d/u:=mul_le_of_le_one_right (div_nonneg hd.le upos.le) unit
    _≤_:=le_mul_of_one_le_left (div_nonneg hd.le upos.le) first
    _≤motion:=rowCost
    _≤limit:=(min_le_right _ _).trans (min_le_left _ _)
  refine ⟨hd,dsmall,subset,l,?_⟩
  exact first_flight_spatial_fields N.row N.frame y J ord ⟨β,βpos⟩ ⟨u,upos⟩ ⟨d,hd⟩
    du uβ moments rowLow rowHigh frameHigh A B motion (min 1 η) positiveMotion (lt_min zero_lt_one etaPos)
    rowSmooth frameSmooth lowFee ⟨highFee.1,fun k hk=>highFee.2 k (by omega)⟩
    ⟨frameFee.1,fun k hk=>frameFee.2 k (by omega)⟩ atRow atFirst frameUpper rowCost frameCost

#print axioms InitialAffineFlightPrices.on_integral_band

private theorem firstRoom_norm_le_shift {X:Type*} [NormedAddCommGroup X] (x y:X) :
    ‖x‖≤‖x-y‖+‖y‖ := by
  calc ‖x‖=‖x-y+y‖:=by rw [sub_add_cancel]
       _≤‖x-y‖+‖y‖:=norm_add_le _ _

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
/-- Spend the first spatial-band receipt on the actual installed chart. The entry in
the receipt also governs the rank domain, forcing plateau, kernel graph and finite
Haar menu. The center retains its full held-gain identity. -/
theorem OriginalTerminalTemplates.Anchors.first_room_at_initial_entry_at_scale (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∀ Kfast:ℝ,
      (∀ (trm:Installation.FiniteInstallationFamily.Scale) (i:«ι») (x:M),x∈originalCutoffBody atlas chart i →
        ∀ (t:ℝ) (frame:CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
          let w:=((extChartAt IM (chart i)) x,angleMark trm x,t)
          let T:=completeObservationMap names (Nrm x) frame
          let op:=nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          let first:=nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          ‖T.comp (op w)‖≤Kfast ∧ ‖((ContinuousLinearMap.compL ℝ Vg _ ObsOut) T).comp (first w)‖≤Kfast) →
      ∀ (m₀ J:ℕ) (K δread tol η b bill lowBound Λ entry H maxμ:ℝ),
      0<η → η+tol≤δread → δread≤r →
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) m₀ J L α₀ bill lowBound 1
        (tol+Kfast) (tol+Kfast) K r η b Λ entry H maxμ →
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
      0<αt → αt≤maxμ → (blocks.block 0).grade=m₀ →
      ∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) 0 state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low 0 order state →
      ‖state.low atlas centers terminalWidth‖≤lowBound → max 1 (J+513)+1≤order →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block 0).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart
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
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small 0 state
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
      ∀ (par:PhysicalFeedbackParameters n 0) (x:ℝ),
        sampledFeedbackBand true par x →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤r ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δread ∧
            FullMetricRowJetPrice met (J+513) K (N.row z) ∧ FullMeanReaderJetPrice met (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤2 ∧
            ∀ v:CriticalEmbedding.E qFrame,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
          N.frame y=actual y ∧ (∀v:ObsOut,‖N.frame y v‖=‖strength₁ y v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P angularScale,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) := by
  intro Kfast fastBill m₀ J K δread tol η b bill lowBound Λ entry H maxμ hη enough readCap bought
    fieldsPaid curve μpos μcap grade a ha centers start small state low order standard highOrder lowPaid
    enoughOrder exponent used i native e β σ Fn Din pair Fbar w₀ V w frame f₀ f₁ base strength₁
    moved actual field normals y hy xm hx atChart atPoint nodes old fast «near» par angle band t source
  let motionCap:=min η (min r ((1/8)/(1+|K|)))
  have capη:motionCap≤η:=min_le_left _ _
  have den:0<1+|K|:=add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have allowed:(1+|K|)*motionCap<(1:ℝ)/4:=by
    have le:motionCap≤(1/8)/(1+|K|):=(min_le_right _ _).trans (min_le_right _ _)
    have hit:motionCap*(1+|K|)≤1/8:=(le_div_iff₀ den).mp le
    rw [mul_comm]
    linarith only [hit]
  have centerData:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw met (J+513) δread K bought
    terminalWidth a (centers i) y hy
  have centerMove:_root_.Dist.dist (field y) old<tol:=
    (le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans_lt «near»
  have atCenter:=centerData (field y) (by
    rw [←dist_eq_norm]
    exact centerMove.le.trans (by linarith only [hη,enough]))
  obtain ⟨v,kv,uv⟩ := (actual_full_row_unit_stress basis₀ «D» j₀ g xm hx names (field y) atCenter.1.1).2
  obtain ⟨_,_,_,_,both⟩:=nodes v kv uv
  obtain ⟨_,_,_,_,_,node,_⟩:=both 1 (Or.inl rfl)
  have hyTarget:y∈e.target:=by
    obtain ⟨gap,positiveGap,collars⟩:=rooms.native_interpolation_collars
    obtain ⟨_,_,inTarget,around⟩:=collars a ha centers terminalWidth small
    exact (inTarget (around 0 positiveGap.le y hy (Metric.mem_closedBall_self le_rfl))).2
  obtain ⟨N₀,domain,smoothSource,affine,atY,_,stress,metAt,val,deriv,_⟩ :=
    reached_normal_mean_chart_rank_domain_at_source_order (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=j₀) (blocks:=blocks)
      met positive eb a centers start small 0 state L α₀ low smoothFout order highOrder
      y hyTarget atCenter.1.1 v 1 r node
  have physical:=highOrder.native_source small
  obtain ⟨frameEq,frameUpper,frameGain⟩:=reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=j₀) a centers start Fbar physical.1 physical.2.1 small y normals hy σ N₀ atY affine
  have complete:=original_complete_first_pair_price_at (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw Kfast fastBill
    terminalWidth a (centers i) y hy
  have vBound:‖N₀.row y‖≤tol+Kfast:=by
    rw [val]
    exact (firstRoom_norm_le_shift _ old).trans (add_le_add (measuredOperatorDistance.mp centerMove.le) complete.1)
  have dBound:‖fderiv ℝ N₀.row y‖≤tol+Kfast:=by
    rw [deriv]
    have dClose:= (le_max_right (_root_.Dist.dist (field y) old) (_root_.Dist.dist (fderiv ℝ field y) fast)).trans_lt «near»
    exact (firstRoom_norm_le_shift _ fast).trans (add_le_add (measuredOperatorDistance.mp dClose.le) complete.2)
  have atOne:FullMetricRowJetPrice met 1 K (N₀.row y):=by
    rw [val]
    exact ⟨atCenter.1.1,atCenter.1.2.1,atCenter.1.2.2.1,fun k hk=>atCenter.1.2.2.2 k (by omega)⟩
  obtain ⟨h₂,lim,body,_,move,moveJet,frameMove,rowFee,jetFee,frameFee⟩:=
    fieldsPaid blocks order grade enoughOrder centers terminalWidth small αt μpos μcap Fout smoothFout
      state low highOrder lowPaid standard exponent used a ha y hy
      (fun z hz=>curve i (centers i) z hz) actual N₀ (frameEq ▸ frameUpper) frameUpper affine
      met atOne vBound dBound par angle band
  have ht:0<t:=by linarith only [show 0<2*t from h₂]
  have nearAll (z:Model) (hz:z∈Metric.closedBall y (2*t)) :
      _root_.Dist.dist (N₀.row z,fderiv ℝ N₀.row z) (old,fast)<δread := by
    have step:_root_.Dist.dist (N₀.row z,fderiv ℝ N₀.row z) (N₀.row y,fderiv ℝ N₀.row y)≤η:=
      (measuredPairDistance _ _).mpr ⟨(move z hz).trans capη,(moveJet z hz).trans capη⟩
    have mid:_root_.Dist.dist (N₀.row y,fderiv ℝ N₀.row y) (old,fast)<tol:=by
      simpa only [val,deriv] using «near»
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt step mid).trans_le enough)
  have atRow (z:Model) (hz:z∈Metric.closedBall y (2*t)) :=
    centerData (N₀.row z) (by
      rw [←dist_eq_norm]
      exact (le_max_left _ (_root_.Dist.dist (fderiv ℝ N₀.row z) fast)).trans (nearAll z hz).le)
  obtain ⟨N,domain',stress',met',row',frame',fit,agrees⟩ := N₀.forcingPlateau_rank_ball domain
    source smoothSource y t ht (fun z hz=>(body hz).2) (fun z hz=>(atRow z hz).1.1)
  have atN:y∈N.domain:=fit (Metric.mem_closedBall_self (by positivity))
  have ready:FullMetricRowJetPrice met (J+513) K (N.row y):=by simpa only [row',val] using atCenter.1
  obtain ⟨graph,graphDomain,projected,included,_⟩:=exists_normalized_mean_kernel_graph_quantitative N y atN
  have price:=normalized_mean_kernel_cost_of_metric_price N y atN met ready
  have fitGraph:Metric.closedBall y (2*t)⊆graph.domain:=by
    intro z hz
    rw [graphDomain]
    refine ⟨fit hz,?_⟩
    have motion:‖N.row z-N.row y‖≤motionCap:=by simpa only [row'] using move z hz
    have fee:nativeKernelRowCost (N.row y) (N.onto y atN)≤1+|K|:=price.trans (add_le_add le_rfl (le_abs_self K))
    exact (mul_le_mul fee motion (norm_nonneg _) den.le).trans_lt allowed
  have rv:N.row y=field y:=by simpa only [row'] using val
  have rd:fderiv ℝ N.row y=fderiv ℝ field y:=by simpa only [row'] using deriv
  obtain ⟨P,sameGraph,sameWindow,forceP,signed,menu,receipt⟩:=
    anchors.reached_first_room_of_plateau_at_scale (N:=N)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx angularScale hscale a charts (centers i) atChart atPoint
      solve hs rangeχ marked imm rad geom rot hd hsf hds hw positive (stress'.trans stress)
      (isHaar i) (compact i) (mass i) field (congrFun (met'.trans metAt) y) rv rd nodes source t
      δread ht lim readCap agrees graph fitGraph (by rw [graphDomain];exact inter_subset_left)
      projected included (fun z hz=>by simpa only [row'] using nearAll z hz)
  have budget:tol+Kfast+motionCap≤tol+Kfast+η:=add_le_add le_rfl capη
  have oneCap:1+min 1 η≤2:=by linarith only [min_le_left (1:ℝ) η]
  refine ⟨ht,N,?_,stress'.trans stress,met'.trans metAt,rv,rd,?_,lim,
    fun z hz=>⟨(body hz).1,fit hz⟩,agrees,?_,?_,?_,?_,?_,?_,?_,?_,P,sameWindow,forceP,signed,
    by simpa only [sameGraph] using fitGraph,menu,receipt⟩
  · obtain ⟨l,rows,frames⟩:=affine
    exact ⟨l,row'.trans rows,frame'.trans frames⟩
  · simpa only [domain',row'] using domain
  · intro z hz
    simpa only [row'] using And.intro (nearAll z hz) (atRow z hz)
  · rw [row']
    exact ⟨rowFee.1.trans budget,fun k hk z hz=>(rowFee.2 k hk z hz).trans budget⟩
  · rw [row']
    exact ⟨jetFee.1.trans budget,fun k hk z hz=>(jetFee.2 k hk z hz).trans budget⟩
  · intro z hz
    rw [row']
    exact ⟨(move z hz).trans capη,(moveJet z hz).trans capη⟩
  · intro z hz
    rw [frame']
    have change:=frameMove z hz
    refine ⟨change.trans (min_le_right _ _),(firstRoom_norm_le_shift _ (N₀.frame y)).trans
      ((add_le_add (change.trans (min_le_left _ _)) frameUpper).trans (by norm_num)),?_⟩
    intro v
    have diff:= (N₀.frame z-N₀.frame y).le_opNorm v
    have loss:=mul_le_mul_of_nonneg_right (change.trans (min_le_right _ _)) (norm_nonneg v)
    have step:=norm_sub_rev (N₀.frame z v) (N₀.frame y v)
    have tri:=firstRoom_norm_le_shift (N₀.frame y v) (N₀.frame z v)
    change ‖N₀.frame z v-N₀.frame y v‖≤_ at diff
    rw [sub_mul]
    linarith only [tri,step,diff,loss,(frameGain v).1]
  · simpa only [frame'] using frameEq
  · intro v
    simpa only [frame'] using (frameGain v).2
  · rw [frame']
    exact ⟨frameFee.1.trans oneCap,fun k hk z hz=>(frameFee.2 k hk z hz).trans oneCap⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_room_at_initial_entry (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∀ Kfast:ℝ,
      (∀ (trm:Installation.FiniteInstallationFamily.Scale) (i:«ι») (x:M),x∈originalCutoffBody atlas chart i →
        ∀ (t:ℝ) (frame:CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
          let w:=((extChartAt IM (chart i)) x,angleMark trm x,t)
          let T:=completeObservationMap names (Nrm x) frame
          let op:=nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          let first:=nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          ‖T.comp (op w)‖≤Kfast ∧ ‖((ContinuousLinearMap.compL ℝ Vg _ ObsOut) T).comp (first w)‖≤Kfast) →
      ∀ (m₀ J:ℕ) (K δread tol η b bill lowBound Λ entry H maxμ:ℝ),
      0<η → η+tol≤δread → δread≤r →
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) m₀ J L α₀ bill lowBound 1
        (tol+Kfast) (tol+Kfast) K r η b Λ entry H maxμ →
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
      0<αt → αt≤maxμ → (blocks.block 0).grade=m₀ →
      ∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) 0 state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low 0 order state →
      ‖state.low atlas centers terminalWidth‖≤lowBound → max 1 (J+513)+1≤order →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block 0).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart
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
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small 0 state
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
      ∀ (par:PhysicalFeedbackParameters n 0) (x:ℝ),
        sampledFeedbackBand true par x →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤r ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δread ∧
            FullMetricRowJetPrice met (J+513) K (N.row z) ∧ FullMeanReaderJetPrice met (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤2 ∧
            ∀ v:CriticalEmbedding.E qFrame,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
          N.frame y=actual y ∧ (∀v:ObsOut,‖N.frame y v‖=‖strength₁ y v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) :=
  anchors.first_room_at_initial_entry_at_scale
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (blocks:=blocks)
    r ⟨δpos.trans_le δsmall,le_rfl⟩ charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- Buy the row, frame, forcing, and first Haar menu at one feedback scale of the reached state. -/
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_room_with_orders (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (flight : Bool := true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → 0<b → η+tol≤δread → δread≤r →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase (grades.grade stage m₁) returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        MaterialAngularScales sampleAll r fun angularScale =>
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤r ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δread ∧
            FullMetricRowJetPrice met (J+513) K (N.row z) ∧ FullMeanReaderJetPrice met (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤2 ∧
            ∀ v:CriticalEmbedding.E qFrame,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P angularScale,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) := by
  obtain ⟨Kfast,kp,rowBuy⟩ := reached_mtj_forcing_plateau_on_sampled_band_with_orders (grades:=grades) (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=j₀) (blocks:=blocks) basis₀ chart charts solve hs
    rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout met positive eb
  obtain ⟨_,_,frameBuy⟩ := reached_mtj_frame_on_sampled_band_with_orders (grades:=grades) (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=j₀) (blocks:=blocks) basis₀ chart charts solve hs
    rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,kp,?_⟩
  intro stage m₁ K δread tol η b hη hb enough readCap returns J bought
  obtain ⟨entry,entryPos,rowPaid⟩ := rowBuy stage m₁ K δread tol η b r hη hb
    (δpos.trans_le δsmall) enough bought
  obtain ⟨_,_,_,_,framePrice⟩:=frameBuy K tol
  obtain ⟨entryF,entryFPos,framePaid⟩:=framePrice stage m₁ (2*b) η (by positivity) hη
  refine ⟨min entry entryF,lt_min entryPos entryFPos,?_⟩
  intro a ha centers start small state low standard highOrder exp budget i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast «near» par angle band
  apply MaterialAngularScales.prove (δpos.trans_le δsmall)
  intro angularScale fitsAngle fixed
  intro t source
  have centerData:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw met (J+513) δread K bought
    terminalWidth a (centers i) y hy
  have centerMove:_root_.Dist.dist (field y) old<tol:=
    (le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans_lt «near»
  have atCenter:=centerData (field y) (by
    rw [←dist_eq_norm]
    exact centerMove.le.trans (by linarith only [hη,enough]))
  obtain ⟨v,kv,uv⟩ := (actual_full_row_unit_stress basis₀ «D» j₀ g xm hx names (field y) atCenter.1.1).2
  obtain ⟨_,_,_,_,both⟩:=nodes v kv uv
  obtain ⟨_,_,_,_,_,node,_⟩:=both 1 (Or.inl rfl)
  obtain ⟨ht,N,aff,stress,metN,val,der,dom,lim,domain,forces,prices,rowCost,jetCost,motion,
    graph,fit,sub,proj,inclusion⟩:=
    rowPaid a ha centers start small state low standard highOrder exp (budget.trans (min_le_left _ _))
      columns y hy v 1 r node «near» par angle band
  have atN:y∈N.domain:=sub (fit (Metric.mem_closedBall_self (by positivity)))
  have lowPrice:FullMetricRowJetPrice met 1 K (field y):=
    ⟨atCenter.1.1,atCenter.1.2.1,atCenter.1.2.2.1,fun k hk=>atCenter.1.2.2.2 k (by omega)⟩
  obtain ⟨_,_,_,_,_,frameField⟩:=framePaid a ha centers start small state low standard highOrder exp
    (budget.trans (min_le_right _ _)) columns normals y hy N atN aff val der met lowPrice «near»
  obtain ⟨hframe,_,frameMove,_,frameCost⟩:=frameField par angle band
  have timeEq:(2*b)*Real.sqrt (state.amplitude^angle)=2*t:=by dsimp only [t];ring
  obtain ⟨P,sameGraph,sameWindow,forceP,signed,menu,receipt⟩:=
    anchors.reached_first_room_of_plateau_at_scale (N:=N)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx angularScale fitsAngle a charts (centers i) atChart atPoint
      solve hs rangeχ marked imm rad geom rot hd hsf hds hw positive stress (isHaar i) (compact i)
      (mass i) field (congrFun metN y) val der nodes source t δread ht lim readCap forces graph
      fit sub proj inclusion (fun z hz=>(prices z hz).1)
  refine ⟨ht,N,aff,stress,metN,val,der,dom,lim,domain,forces,prices,rowCost,jetCost,motion,?_,?_,
    P,sameWindow,forceP,signed,?_,menu,receipt⟩
  · simpa only [timeEq] using frameMove
  · simpa only [timeEq] using frameCost
  · simpa only [sameGraph] using fit

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_room (flight : Bool := true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → 0<b → η+tol≤δread → δread≤r →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤r ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δread ∧
            FullMetricRowJetPrice met (J+513) K (N.row z) ∧ FullMeanReaderJetPrice met (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤2 ∧
            ∀ v:CriticalEmbedding.E qFrame,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) :=
  anchors.first_gaussian_flight_room_with_orders (grades:=PaidMaterialGrades.blockGrades n) (flight:=flight) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_feedback_room (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → 0<b → η+tol≤δread → δread≤r →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤r ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δread ∧
            FullMetricRowJetPrice met (J+513) K (N.row z) ∧ FullMeanReaderJetPrice met (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤2 ∧
            ∀ v:CriticalEmbedding.E qFrame,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) := by
  exact anchors.first_gaussian_flight_room (flight:=false) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room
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
      (P.menu y P.atCenter).Signed ∧ Nonempty (anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P) := by
  obtain ⟨P,same,signed,menu,_⟩ := anchors.reached_material_haar_room_with_window
    (N:=N) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx a charts center hy actual solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth metricPos stressEq isHaar compact mass
    atN demand force hits «near»
  exact ⟨P,same,signed,⟨menu⟩⟩

theorem OriginalTerminalTemplates.Anchors.HaarMenu.count_uniform
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) :
    P.count≤∑ j:«ι»,Fintype.card (anchors.Label j true) := by
  classical
  exact (menu.count_le anchors hx stamp kernel frames).trans
    (Finset.single_le_sum (fun j _=>Nat.zero_le (Fintype.card (anchors.Label j true))) (Finset.mem_univ i))


/-- All arities come from the same finite family of frozen labels before
its active subset is selected. -/
def OriginalTerminalTemplates.Anchors.momentArityBound : ℕ :=
  ∑ i:«ι»,∑ l:anchors.Label i true,(anchors.frozen l).haarArity (registry:=book)

theorem OriginalTerminalTemplates.Anchors.HaarMenu.arity_le
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) (j:Fin P.count) :
    P.arity j≤anchors.momentArityBound := by
  classical
  let l := (menu.index j).val
  rw [menu.arity_eq j]
  exact (Finset.single_le_sum (fun k _=>Nat.zero_le ((anchors.frozen (i:=i) (side:=true) k).haarArity (registry:=book)))
    (Finset.mem_univ l)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ k:anchors.Label u true,
      (anchors.frozen k).haarArity (registry:=book))) (Finset.mem_univ i))

/-- The common count and the restored square-root amplitude bound are
fixed by the same early labels. The actual layout can be read directly
in its own sheet order, without transporting its source measure. -/
theorem OriginalTerminalTemplates.Anchors.initial_fixed_moment_layouts (degree:ℕ) :
    ∃ slots>0,∃ amplitude>0,
      ∀ k:ℕ,k≤∑ u:«ι»,Fintype.card (anchors.Label u true) →
      ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
        NativeMomentStrata arity degree slots ∧
        Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude :=
  finite_native_moment_layouts _ _ degree

/-- The correction size, the allowable rejected Haar mass and the physical
square-root amplitude sum are fixed over the complete early set of layouts. -/
theorem OriginalTerminalTemplates.Anchors.initial_fixed_moment_packets (degree:ℕ) :
    ∃ slots>0,∃ amplitude>0,∃ rejection>0,
      ∀ k:ℕ,k≤∑ u:«ι»,Fintype.card (anchors.Label u true) →
      ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
        NativeMomentStrataAt arity degree slots rejection ∧
        Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude := by
  obtain ⟨slots,count,amplitude,positive,buy⟩:=anchors.initial_fixed_moment_layouts degree
  obtain ⟨rejection,hr,correct⟩:=finite_native_moment_rejection _ _ degree slots
    (fun k hk arity ha=>(buy k hk arity ha).1)
  exact ⟨slots,count,amplitude,positive,rejection,hr,fun k hk arity ha=>
    ⟨correct k hk arity ha,(buy k hk arity ha).2⟩⟩

theorem OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_strata
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (degree slots:ℕ) (amplitude:ℝ)
    (early:∀ k:ℕ,k≤∑ u:«ι»,Fintype.card (anchors.Label u true) →
      ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
        NativeMomentStrata arity degree slots ∧
        Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude) :
    NativeMomentStrata P.arity degree slots ∧
      Real.sqrt ((nativeMomentHaar P.arity).real univ)*Real.sqrt slots≤amplitude :=
  early P.count (menu.count_uniform anchors hx stamp kernel frames) P.arity
    (menu.arity_le anchors hx stamp kernel frames)

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
