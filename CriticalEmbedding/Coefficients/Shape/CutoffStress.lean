import CriticalEmbedding.Coefficients.Shape.SheetGaussian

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

theorem OriginalTerminalTemplates.Anchors.HaarMenu.common_coefficient_price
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
    (cap:ℝ) (hcap:0≤cap) (angles:∀ l:anchors.Label i true,let a:=anchors.frozen l
      ∀ t∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖t‖≤cap) :
    P.JointCoefficientPrice J v Z ((J.factorial:ℝ)*price*
      (1+((J:ℝ)+1)*max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J) := by
  intro Θ K j count coefficient same l
  let project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j):=ContinuousLinearMap.proj j
  have contraction:‖project‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    simpa only [one_mul] using norm_le_pi_norm θ j
  exact menu.coefficient_joint_price anchors hx stamp kernel frames nominal registered positive metric
    inside close upper boundedFrame v small J R R₁ S price hp paid rows jets framesPaid j project
    contraction K cap hcap (fun θ hθ=>menu.product_body_bound anchors hx stamp kernel frames cap hcap
      angles θ (fun j=>hθ j (Set.mem_univ j))) (fun θ hθ=>hθ j (Set.mem_univ j)) coefficient same l

set_option maxHeartbeats 12000000 in
/-- Recovery uses both the physical null condition and the ambient vectors
of the very same Gaussian read. No identity of independently selected
kernel bases is needed. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.right_price_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (stress:N.stress=j₀) (metric:∀ z∈P.window,N.metric z=met)
    {motion K:ℝ} (paid:book.RightBoundsAt motion K)
    (raw:∀ j:Fin P.count,let l:anchors.Label i true:=(menu.index j).val
      let frozen:=anchors.frozen l
      ∃ observer:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
        ∃ member:observer∈(anchors.family i true l.1).window l.2,
          let live:=anchors.matched l observer member
          ∀ z∈P.window,
          let d:=_root_.Dist.dist (frozen_mean_jet N (frozen.mark,frozen.action) z)
            ((live.mark,live.action),live.nominalJetPair book)
          d<r ∧ d≤motion) :
    P.RightPrice K := by
  intro z hz j θ s p
  let l:anchors.Label i true:=(menu.index j).val
  let fixed:=anchors.frozen l
  obtain ⟨t,ht,fit⟩:=raw j
  let live:=anchors.matched l t ht
  let T:=book.template i true live.room
  let c:=T.cell live.center
  let src:=T.source live.center.val
  let stem:=(fixed.mark,fixed.action)
  let w:=frozen_mean_jet N stem z
  have move:_root_.Dist.dist stem (live.mark,live.action)≤motion:=(le_max_left _ _).trans (fit z hz).2
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤motion:=
    (le_max_right _ _).trans (fit z hz).2
  obtain ⟨u,_,actual⟩:=menu.sheet_gaussian anchors hx stamp kernel frames j z (metric z hz) θ
  have radius:P.samplingRadius∈Icc 0 r:=⟨P.radius_pos.le,menu.radius.le.trans menu.scale_le⟩
  have bound:=paid i true live stem move (N.row z) (fderiv ℝ N.row z) fits
    P.samplingRadius radius u.val u.property
  let point:=(w,c.sectionPoint w+P.samplingRadius • u.val)
  let ξ:=src.chart (1,c.angle point)
  have nz:ξ≠0:=by
    intro zero
    have h:((1:ℝ),c.angle point)=0:=src.chart.injective (zero.trans (map_zero src.chart).symm)
    have bad: (1:ℝ)=0:=congrArg Prod.fst h
    exact one_ne_zero bad
  obtain ⟨_,_,_,works,_⟩:=live.gaussian_guard_domain book
  have active:=works w ⟨N.onto z (P.inDomain hz),(fit z hz).1⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,physical,_,_⟩:=active.2
  have kernel (k:Fin 2):mixedStressPencil N.stress (N.row z) ξ (c.right point k)=0:=by
    rw [stress]
    exact (physical point bound.2).1.1 k
  have same:=((P.sheetPolynomial_parameters j z (P.samplingRadius • θ.val) 1).symm.trans
    (actual P.samplingRadius 1)).trans
    (jointPhysicalGaussianRaw_at_chart j₀ met eb src c N z stem P.samplingRadius u.val stress (metric z hz))
  have freq:s.frequency p=ξ:=congrArg (fun v:RadialGaussianTuple n=>v.1) same
  have columns (k:Fin 2):s.angular.right p k=c.right point k:=by
    have hk:= (s.angular.physical p (s.inside z hz θ)).1 k
    have ground:N.groundVector z (s.frequency p) (s.angular.right p k)=N.groundVector z ξ (c.right point k):=by
      fin_cases k
      · exact congrArg (fun v:RadialGaussianTuple n=>v.2.2.2.1) same
      · exact congrArg (fun v:RadialGaussianTuple n=>v.2.2.2.2) same
    rw [freq] at ground
    change mixedStressPencil N.stress (N.row z) (s.frequency p) (s.angular.right p k)=0 at hk
    rw [freq] at hk
    exact physical_ground_right_unique (P.inDomain hz) nz hk (kernel k) ground
  refine ⟨fun h=>nz (freq.symm.trans h),?_⟩
  rw [columns 0,columns 1]
  exact bound.1

set_option maxHeartbeats 12000000 in
/-- Recovery uses both the physical null condition and the ambient vectors
of the very same Gaussian read. No identity of independently selected
kernel bases is needed. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.right_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (stress:N.stress=j₀) (metric:∀ z∈P.window,N.metric z=met)
    (close:∀ z∈P.window,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤r/2)
    {K:ℝ} (paid:book.RightBounds K) :
    P.RightPrice K := by
  apply menu.right_price_at anchors hx stamp kernel frames stress metric (motion:=r/2) paid
  intro j l frozen
  obtain ⟨t,ht,pair⟩:=registered j
  refine ⟨t,ht,?_⟩
  intro live z hz dist₀
  have move:_root_.Dist.dist (frozen.mark,frozen.action) (live.mark,live.action)≤r/2:=
    ((anchors.family i true l.1).stem_near l.2 t ht).le.trans (by linarith only [δpos,δsmall])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤r/2:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact close z hz
  have bound:dist₀≤r/2:=max_le move fits
  exact ⟨bound.trans_lt (by linarith only [δpos,δsmall]),bound⟩

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.right_price

/-- The registered trace can have a different observer for each sheet.
Its actual raw distance is sufficient on the retained outer shell. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.registered_right_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (raw:menu.RegisteredRawWindow anchors hx stamp kernel frames)
    (stress:N.stress=j₀) (metric:N.metric=fun _=>met)
    {K:ℝ} (paid:book.RightBoundsAt r K) :
    P.RightPrice K := by
  apply menu.right_price_at anchors hx stamp kernel frames stress (fun z _=>congrFun metric z) paid
  intro j l frozen
  obtain ⟨t,ht,fit⟩:=raw j
  exact ⟨t,ht,fun z hz=>⟨fit z hz,(fit z hz).le⟩⟩

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.registered_right_price

/-- The common damping floor and the complete zeroth-order price apply
to the same polynomial that enters the Gaussian table. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian_bounds
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (upper «λ» value:ℝ) (paid:book.GaussianBounds δ₁ upper «λ» value)
    (z:Model) (metric:N.metric z=met)
    («near»:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁) (frame:‖N.frame z‖≤upper)
    (j:Fin P.count) (scale:ℝ) (hscale:scale∈Icc 0 r) (θ:bodies i (P.sheet j) (P.arity j)) (d:ℝ) :
    let mark:=P.sheetPolynomial j 1 (z,(P.original j).offset z+scale • θ.val) d
    (∀ u:Model,«λ»*‖u‖^2≤mark.damping u u) ∧
      ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤value := by
  intro mark
  let l:anchors.Label i true:=(menu.index j).val
  let fixed:=anchors.frozen l
  obtain ⟨t,ht,pair⟩:=registered j
  let live:=anchors.matched l t ht
  let stem:=(fixed.mark,fixed.action)
  have move:_root_.Dist.dist stem (live.mark,live.action)≤δ₁:=
    ((anchors.family i true l.1).stem_near l.2 t ht).le.trans (by linarith only [δpos])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤δ₁:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact «near»
  obtain ⟨u,_,actual⟩:=menu.sheet_gaussian anchors hx stamp kernel frames j z metric θ
  have bound:=paid i true live stem move (N.row z) (fderiv ℝ N.row z) fits (N.frame z) frame
    scale hscale u.val u.property
  have source:=actual scale d
  have damping:=congrArg (fun v:StrongDual ℝ Model × ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
    ((Model→L[ℝ]Model→L[ℝ]ℝ) × (Target × Target)))=>v.2.1) source
  refine ⟨fun x=>?_,(congrArg norm source).le.trans bound.2⟩
  change «λ»*‖x‖^2≤mark.damping x x
  rw [show mark.damping=_ from damping]
  exact bound.1 x

/-- The zeroth-order price applies throughout a purchased room whenever
the live row and its complete derivative remain in the common tube. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.raw_bound_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (upper M₀ K:ℝ) (paid:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale)
    (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (metric:N.metric z=met)
    («near»:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁) (frame:‖N.frame z‖≤upper)
    (inverse:‖metricKernelProjection met (N.row z)‖≤K) :
    ‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖≤max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1) := by
  apply P.templateRaw_bound _ z hz M₀ (‖met.symm.toContinuousLinearMap‖*K)
  · intro j
    let l:anchors.Label i true := (menu.index j).val
    obtain ⟨p,member,eqn⟩ := registered j
    let live:=anchors.matched l p member
    let fixed:=anchors.frozen l
    let stem:=(fixed.mark,fixed.action)
    have move:_root_.Dist.dist stem (live.mark,live.action)≤δ₁ :=
      ((anchors.family i true l.1).stem_near l.2 p member).le.trans (by linarith only [δpos])
    have rowNear:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤δ₁ := by
      rw [show live.nominalJetPair book=nominal from eqn]
      exact «near»
    rw [menu.joint_column_at_scale anchors hx stamp kernel frames j z hz stress metric]
    exact (paid i true live stem move (N.row z) (fderiv ℝ N.row z) rowNear (N.frame z) frame).1
  · exact normalizedMeanGraphRead_norm N y P.graph P.coordinates menu.center_projection
      menu.coordinates_norm met z metric K inverse

/-- Spatial jets of the complete Haar covector and its actual coordinate
vector on a common observation set. The derivative of the row is charged
at one higher order and contributes the displayed inverse width. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.spatial_prices_of_jet
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    {Z:Set Model} (obs:Z⊆P.window) (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S K price upper:ℝ)
    (hK:0≤K) (hp:0≤price) (all:book.WholeHaarPrice δ₁ upper J price angularScale)
    («near»:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (framesPaid:∀ z∈Z,‖N.frame z‖≤upper) (rowPaid:WeightedJetBound J v Z N.row R)
    (derivativePaid:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framePaid:WeightedJetBound J v Z N.frame S)
    (inverse:∀ z∈Z,FullMeanReaderJetPrice met J K (N.row z)) :
    let host:=max (max anchors.stemBudget (max R R₁)) S
    let col:=(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*host)^J
    let reader:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
    WeightedJetBound J v Z (nativeMeanGraphRead N P.graph P.coordinates) reader ∧
      ∀ j:Fin P.count,
        WeightedJetBound J v Z (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) col ∧
        WeightedJetBound J v Z (fun z=>P.vector z j) (2^J*reader*col) := by
  intro host col reader
  have inside:Z⊆N.domain := obs.trans P.inDomain
  have read := normalizedMeanGraphRead_weighted_jets N y P.graph P.coordinates menu.center_projection
    menu.coordinates_norm met positive metric inside v J R K hK rowPaid inverse
  refine ⟨read,?_⟩
  intro j
  let l : anchors.Label i true := (menu.index j).val
  let A:=anchors.family i true l.1
  obtain ⟨z₀,member,registeredPair⟩ := registered j
  let live:=anchors.matched l z₀ member
  let fixed:=anchors.frozen l
  let stem:=(fixed.mark,fixed.action)
  have move : _root_.Dist.dist stem (live.mark,live.action)<δ₁ :=
    (A.stem_near l.2 z₀ member).trans_le (by linarith only [δpos])
  have close (z:Model) (hz:z∈Z) : _root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)<δ₁ := by
    rw [show live.nominalJetPair book=nominal from registeredPair]
    exact «near» z hz
  have actual := live.spatial_column_price_at_scale book N angularScale
    ⟨lt_of_lt_of_eq P.radius_pos menu.radius,menu.scale_le⟩ positive haar compact stem inside
    (fun z hz=>(max_lt_iff.mpr ⟨move,close z hz⟩).trans_le δsmall) v J R R₁ S price hp rowPaid derivativePaid framePaid
    (fun z hz=>(all i true live stem move.le (N.row z) (fderiv ℝ N.row z) (close z hz).le
      (N.frame z) (framesPaid z hz)).2)
  have eq : EqOn (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z))
      (fun z=>live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem z)) P.window := by
    intro z hz
    rw [←P.menu_column z hz j]
    exact menu.joint_column_at_scale anchors hx stamp kernel frames j z hz stress (metric (P.inDomain hz))
  let H:=max (max ‖stem‖ (max R R₁)) S
  have hH : H≤host := max_le_max (max_le_max (anchors.stem_le l) le_rfl) le_rfl
  have hH₀ : 0≤H := framePaid.1.trans (le_max_right _ _)
  have scalar : (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*H)^J≤col := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hp)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hH (by positivity))) _
  have priceCol : WeightedJetBound J v Z (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) col := by
    refine ⟨actual.1.trans scalar,?_⟩
    intro k hk z hz
    rw [((eq.eventuallyEq_of_mem (P.openWindow.mem_nhds (obs hz))).iteratedFDeriv ℝ k).eq_of_nhds]
    exact (actual.2 k hk z hz).trans scalar
  refine ⟨priceCol,?_⟩
  exact weighted_jet_apply (nativeMeanGraphRead N P.graph P.coordinates)
    (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) P.openWindow
    ((nativeMeanGraphRead_smooth N P.graph P.coordinates).mono P.inDomain) (P.regular j)
    obs v J read priceCol

theorem OriginalTerminalTemplates.Anchors.HaarMenu.spatial_prices
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    {Z:Set Model} (obs:Z⊆P.window) (v:{t:ℝ // 0<t}) (J:ℕ) (R S K price upper:ℝ)
    (hK:0≤K) (hp:0≤price) (all:book.WholeHaarPrice δ₁ upper J price)
    («near»:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (framesPaid:∀ z∈Z,‖N.frame z‖≤upper) (rowPaid:WeightedJetBound (J+1) v Z N.row R)
    (framePaid:WeightedJetBound J v Z N.frame S)
    (inverse:∀ z∈Z,FullMeanReaderJetPrice met J K (N.row z)) :
    let host:=max (max anchors.stemBudget (max R (R/(v:ℝ)))) S
    let col:=(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*host)^J
    let reader:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
    WeightedJetBound J v Z (nativeMeanGraphRead N P.graph P.coordinates) reader ∧
      ∀ j:Fin P.count,
        WeightedJetBound J v Z (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) col ∧
        WeightedJetBound J v Z (fun z=>P.vector z j) (2^J*reader*col) := by
  have rowJ : WeightedJetBound J v Z N.row R :=
    ⟨rowPaid.1,fun k hk=>rowPaid.2 k (hk.trans (Nat.le_succ _))⟩
  exact menu.spatial_prices_of_jet anchors hx stamp kernel frames nominal registered positive
    haar compact stress metric obs v J R (R/(v:ℝ)) S K price upper hK hp all «near» framesPaid rowJ
    (weighted_jet_fderiv N.row Z v J rowPaid) framePaid inverse


theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.physical_margin
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (z:Model) (hz:z∈W.domain) (u:CriticalEmbedding.E n) (unit:‖u‖=1) :
    ∃ j,γ≤ inner ℝ (P.vector z j) u := by
  let slots:=menu.slots anchors hx stamp kernel frames
  let a:=slots.symm ⟨0,P.positiveCount⟩
  obtain ⟨j,h⟩:=W.margin z hz a u unit
  refine ⟨slots j,?_⟩
  simpa only [(P.templateRaw_columns slots z (W.subset hz) a j).2.1] using h

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.signed_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (positive:0<γ) (z:Model) (hz:z∈W.domain) : (P.menu z (W.subset hz)).Signed := by
  intro u hu
  have hn:0<‖u‖:=norm_pos_iff.mpr hu
  let v:=‖u‖⁻¹ • u
  have hv:‖v‖=1:=by
    change ‖‖u‖⁻¹ • u‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  obtain ⟨j,hj⟩:=W.physical_margin anchors hx stamp kernel frames z hz v hv
  have h:0<‖u‖⁻¹*inner ℝ (P.vector z j) u:=by
    simpa only [v,real_inner_smul_right] using positive.trans_le hj
  refine ⟨j,?_⟩
  rw [←P.vector_eq z (W.subset hz) j]
  by_contra! neg
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn.le) neg)) h

/-- The Riesz read of an original unit stress is bounded below in the fixed
chart coordinates, uniformly over the original cutoff atlas. -/
theorem original_cutoff_stress_dual_price (b : Basis (Fin n) ℝ Model)
    (tensor : Vg≃ₗ[ℝ]SymmetricSquare Model) (metric : Vg≃L[ℝ]StrongDual ℝ Vg)
    (chart₀ : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart₀ i))
    (positive : ∀ v:Vg,v≠0→0<metric v v) :
    ∃ c>0,∀ i x, x∈originalCutoffBody atlas chart₀ i →
      ∀ hx':x∈(extChartAt IM (chart₀ i)).source,∀ v:Vg,
        let Q:=(originalChartTensorEquiv tensor hx').symm v
        stressMetricForm g x Q Q=1 → c*‖v‖≤metric v v := by
  classical
  obtain ⟨K,compact,gap,gapPos,away,collect⟩ :=
    original_cutoff_unit_stress_compact (atlas:=atlas) (g:=g) b tensor chart₀ charts
  let ratio:=fun v:Vg=>metric v v/max 1 ‖v‖
  have denom (v:Vg) : 0<max 1 ‖v‖ := zero_lt_one.trans_le (le_max_left _ _)
  have continuous : Continuous ratio :=
    (metric.continuous.clm_apply continuous_id).div (continuous_const.max continuous_norm)
      (fun v=>(denom v).ne')
  have bound : ∃ c>0,∀ v∈K,c≤ratio v := by
    by_cases nonempty:K.Nonempty
    · obtain ⟨v,hv,minimum⟩:=compact.exists_isMinOn nonempty continuous.continuousOn
      have vn:v≠0:=norm_pos_iff.mp (gapPos.trans_le (away v hv))
      exact ⟨ratio v,div_pos (positive v vn) (denom v),fun _ h=>minimum h⟩
    · exact ⟨1,zero_lt_one,fun v h=>(nonempty ⟨v,h⟩).elim⟩
  obtain ⟨c,hc,fee⟩:=bound
  refine ⟨c,hc,?_⟩
  intro i x member hx' v Q unit
  have hv:v∈K:=collect i x member v unit
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans
    ((le_div_iff₀ (denom v)).mp (fee v hv))

/-- The coordinate margin reads the actual integrated covector on each true
kernel. The coordinates are the center's orthogonal projection followed by
its fixed isometry. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.integral_of_riesz_floor
    {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (z:Model) (hz:z∈W.domain) (v:Vg) (null:v∈(N.row z).ker) (nz:v≠0)
    (c:ℝ) (cpos:0<c) (γpos:0≤γ) (lower:c*‖v‖≤N.metric z v v) :
    ∃ j:Fin P.count,γ*c≤N.primaryColumn z (P.sheetLaw j) (P.mark j z) v := by
  let K:=(N.row z).ker
  let q':K:=⟨v,null⟩
  let A:=P.menu z (W.subset hz)
  let B:K→L[ℝ]StrongDual ℝ K:=
    ((N.metric z).toContinuousLinearMap.bilinearComp K.subtypeL K.subtypeL).flip
  let dual:=(B q').comp A.coordinates.symm.toContinuousLinearMap
  let sharp:CriticalEmbedding.E A.dim≃ₗᵢ[ℝ]StrongDual ℝ (CriticalEmbedding.E A.dim):=
    InnerProductSpace.toDual ℝ _
  let u:=sharp.symm dual
  have read (w:K) : inner ℝ (A.coordinates w) u=N.metric z (w:Vg) v := by
    calc
      _=inner ℝ u (A.coordinates w):=real_inner_comm _ _
      _=dual (A.coordinates w):=congrArg
        (fun T:StrongDual ℝ (CriticalEmbedding.E A.dim)=>T (A.coordinates w)) (sharp.apply_symm_apply dual)
      _=_:=by
        change N.metric z (A.coordinates.symm (A.coordinates w):K) v=_
        rw [A.coordinates.symm_apply_apply]
  have basisNorm (w:(N.row y).ker) : ‖P.coordinates w‖=‖w‖ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (menu.coordinates_norm (P.coordinates w)).symm
  have contraction (w:K) : ‖A.coordinates w‖≤‖(w:Vg)‖ := by
    change ‖P.coordinates ((P.graph.fiberEquiv z (P.inGraph (W.subset hz))).symm w)‖≤_
    rw [basisNorm,←P.graph.coordinates_eq z (P.inGraph (W.subset hz)) w,menu.center_projection]
    exact (N.row y).ker.norm_orthogonalProjectionOnto_apply_le _
  have vn:=norm_pos_iff.mpr nz
  have compare:c*‖v‖≤‖u‖*‖v‖ := by
    calc
      _≤N.metric z v v:=lower
      _=inner ℝ (A.coordinates q') u:=(read q').symm
      _≤‖A.coordinates q'‖*‖u‖:=real_inner_le_norm _ _
      _≤‖(q':Vg)‖*‖u‖:=mul_le_mul_of_nonneg_right (contraction q') (norm_nonneg _)
      _=‖u‖*‖v‖:=mul_comm _ _
  have uc:c≤‖u‖:=le_of_not_gt (fun contrary=>compare.not_gt (mul_lt_mul_of_pos_right contrary vn))
  have un:=cpos.trans_le uc
  obtain ⟨j,hj⟩:=W.physical_margin anchors hx stamp kernel frames z hz (‖u‖⁻¹ • u)
    (norm_smul_inv_norm (norm_pos_iff.mp un))
  have div:γ≤ inner ℝ (P.vector z j) u/‖u‖ := by
    simpa only [real_inner_smul_right,div_eq_mul_inv,mul_comm] using hj
  have rhs:inner ℝ (P.vector z j) u=N.primaryColumn z (P.sheetLaw j) (P.mark j z) v := by
    rw [P.vector_eq z (W.subset hz) j]
    change inner ℝ (A.coordinates (N.projectMean z (P.inDomain (W.subset hz)) (A.column j))) u=_
    rw [read]
    have trueRead:=projected_mean_kernel_read (N:=N) (y:=z) (hy:=P.inDomain (W.subset hz)) (A.column j) q'
    exact trueRead.trans (congrArg (fun T:StrongDual ℝ Vg=>T v) (P.menu_column z (W.subset hz) j))
  exact ⟨j,((mul_le_mul_of_nonneg_left uc γpos).trans ((le_div_iff₀ un).mp div)).trans_eq rhs⟩

/-- A single prescribed-norm margin serves all true correction kernels on the
whole native window. The original point of each test is the inverse of the
actual scaled chart at that window point. -/
theorem OriginalTerminalTemplates.Anchors.original_window_stress_margins
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (positive : ∀ v:Vg,v≠0→0<met v v) (γ:ℝ) (γpos:0<γ) :
    ∃ κ>0,∀ (centers:«ι»→Model) (s:Installation.FiniteInstallationFamily.Scale) (small:(s:ℝ)≤1) (i:«ι»),
      let e:=(TransferAtlas.ofBufferedScalarAtlas atlas centers s small).chart i
      ∀ (xm:M) (hx':xm∈(extChartAt IM (chart i)).source)
        (mark:HeldChartMark Model (n/20)) (K:Set (Old xm))
        (bases:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
        (Fbar:M→Target) (σ:ℝ) (N₁:NormalMeanChart Vg qFrame Fbar e σ) (y:Model)
        (P:MaterialHaarRoom (laws i) (bodies i) N₁ y) (menu:anchors.HaarMenu hx' mark K bases P)
        (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper rawCost:ℝ)
        (W:menu.TemplateWindow anchors hx' mark K bases nominal upper rawCost γ),
        N₁.metric=(fun _=>met) → W.domain⊆atlas.observationSet centers s i →
        ∀ z∈W.domain,∃ hz':e.symm z∈(extChartAt IM (chart i)).source,
        ∀ Q:Old (e.symm z),Q≠0 →
          let χ:=originalChartTensorEquiv j₀ hz'
          χ Q∈(N₁.row z).ker →
          let size:=Real.sqrt (stressMetricForm g (e.symm z) Q Q)
          ∃ j k : Fin P.count,κ*size<N₁.primaryColumn z (P.sheetLaw j) (P.mark j z) (χ Q) ∧
            N₁.primaryColumn z (P.sheetLaw k) (P.mark k z) (χ Q)< -(κ*size) := by
  obtain ⟨c,cpos,read⟩:=original_cutoff_stress_dual_price (atlas:=atlas) (g:=g)
    basis₀ j₀ met chart charts positive
  have floorPos:=mul_pos γpos cpos
  refine ⟨γ*c/2,half_pos floorPos,?_⟩
  intro centers s small i e xm hx' mark K bases Fbar σ N₁ y P menu nominal upper rawCost W metric observed z hz
  let point:=centers i+(s:ℝ) • z
  have obs:=observed hz
  have cut:point∈tsupport (atlas.cutoff i):=by
    change z∈tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) s) at obs
    rwa [nativeOuterCutoff_tsupport] at obs
  have back:(extChartAt IM (chart i)).symm point=e.symm z:=by
    change (extChartAt IM (chart i)).symm point=(atlas.chart i).symm point
    exact (congrArg (fun a:PartialEquiv M Model=>a.symm point) (charts i)).symm
  have member:e.symm z∈originalCutoffBody atlas chart i:=⟨point,cut,back⟩
  have support:tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  have here:=originalCutoffBody_source atlas chart i support member
  refine ⟨here,?_⟩
  intro Q nonzero χ null size
  let q':=prescribedStressDirection g (e.symm z) Q
  let v:=χ q'
  obtain ⟨sizePos,mulQ,inside,unit⟩:=prescribedStressDirection_kernel_unit j₀ here g Q nonzero (N₁.row z) null
  have scaled:size • v=χ Q:=((χ.map_smul size q').symm).trans (congrArg χ mulQ)
  have live:v≠0:=by
    intro h
    have vanish:χ Q=0:=by rw [←scaled,h,smul_zero]
    exact nonzero (χ.injective (vanish.trans (map_zero χ).symm))
  have dual:c*‖v‖≤N₁.metric z v v:=by
    rw [metric]
    apply read i (e.symm z) member here
    simpa only [v,q',χ,LinearEquiv.symm_apply_apply] using unit
  have dualNeg:c*‖-v‖≤N₁.metric z (-v) (-v):=by
    simpa only [norm_neg,map_neg,ContinuousLinearMap.neg_apply,neg_neg] using dual
  obtain ⟨j,hj⟩:=W.integral_of_riesz_floor anchors hx' mark K bases z hz v inside live c cpos γpos.le dual
  obtain ⟨k,hk⟩:=W.integral_of_riesz_floor anchors hx' mark K bases z hz (-v)
    ((N₁.row z).ker.neg_mem inside) (neg_ne_zero.mpr live) c cpos γpos.le dualNeg
  let column:=fun j:Fin P.count=>N₁.primaryColumn z (P.sheetLaw j) (P.mark j z)
  have scaledCol (l:Fin P.count) : column l (χ Q)=size*column l v:=by
    rw [←scaled,_root_.map_smul,smul_eq_mul]
  have plus:γ*c/2<column j v:=(half_lt_self floorPos).trans_le hj
  have minus:column k v< -(γ*c/2):=by
    change γ*c≤column k (-v) at hk
    rw [map_neg] at hk
    linarith only [hk,floorPos]
  refine ⟨j,k,?_,?_⟩
  · change (γ*c/2)*size<column j (χ Q)
    rw [scaledCol,mul_comm (γ*c/2) size]
    exact mul_lt_mul_of_pos_left plus sizePos
  · change column k (χ Q)< -((γ*c/2)*size)
    rw [scaledCol,mul_comm (γ*c/2) size,←mul_neg]
    exact mul_lt_mul_of_pos_left minus sizePos

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.contains
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (B:Set Model) (inside:B⊆P.window)
    («near»:∀ z∈B,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈B,‖N.frame z‖<upper)
    (raw:∀ z∈B,‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖<rawCost)
    (small:∀ z∈B,∀ j,‖P.vector z j-P.vector y j‖<γ) : B⊆W.domain :=
  fun z hz=>W.accept z (inside hz) («near» z hz) (frame z hz) (raw z hz) (small z hz)

/- Pay motion of each true column on a closed observation ball using
its first spatial derivative at the purchased width. -/
/-- Compare the actual fixed Haar columns and their kernel coordinates at two points of the first room. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.vector_oscillation
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (pos:∀ v:Vg,v≠0→0<met v v) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k))
    (upper M₀ K price η δread:ℝ) (hM:0≤M₀) (hK:0≤K) (hp:0≤price) (hη:0≤η)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale) (one:book.WholeHaarPrice δ₁ upper 1 price angularScale)
    (onto:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δ₁→Surjective C)
    (read:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δread→Surjective C ∧ FullMeanReaderJetPrice met 1 K C)
    (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (my:N.metric y=met) (mz:N.metric z=met)
    (withinY:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) nominal≤δ₁/2)
    (withinZ:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2)
    (readY:‖N.row y-nominal.1‖<δread) (readZ:‖N.row z-nominal.1‖<δread)
    (fy:‖N.frame y‖≤upper) (fz:‖N.frame z‖≤upper)
    (drow:‖N.row z-N.row y‖≤η) (djet:‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η)
    (dframe:‖N.frame z-N.frame y‖≤η) (j:Fin P.count) :
    ‖P.vector z j-P.vector y j‖≤(‖met.symm.toContinuousLinearMap‖*K)*(price+M₀)*η := by
  let l:anchors.Label i true:=(menu.index j).val
  let A:=anchors.family i true l.1
  let T:=book.template i true l.1
  obtain ⟨p,hw,eq⟩:=registered j
  let live:=anchors.matched l p hw
  let fixed:=anchors.frozen l
  let stem:=(fixed.mark,fixed.action)
  have eqn:live.nominalJetPair book=nominal:=eq
  have stemClose:_root_.Dist.dist stem (live.mark,live.action)≤δ₁:=
    (A.stem_near l.2 p hw).le.trans (by linarith only [δpos])
  have inside (u:Model) («near»:_root_.Dist.dist (N.row u,fderiv ℝ N.row u) nominal≤δ₁/2) :
      ‖N.row u-(live.nominalJetPair book).1‖≤δ₁/2 ∧
        ‖fderiv ℝ N.row u-(live.nominalJetPair book).2‖≤δ₁/2 := by
    rw [eqn]
    exact (measuredPairDistance (N.row u,fderiv ℝ N.row u) nominal).mp «near»
  have cy:=inside y withinY
  have cz:=inside z withinZ
  have buyer:=T.anchored_column_oscillation pos haar compact δpos δsmall A l.2 p hw angularScale
    (lt_of_lt_of_eq P.radius_pos menu.radius) menu.scale_le N y z hη hp cy.1 cz.1 cy.2 cz.2 fy fz drow djet dframe
    (fun C nearC=>onto C (by simpa only [←eqn] using nearC))
  have diff:‖live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem z)-
      live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem y)‖≤price*η:=by
    apply buyer
    intro C hC D₁ hD b hb
    have nearCD:_root_.Dist.dist (C,D₁) (live.nominalJetPair book)≤δ₁ :=
      (measuredPairDistance (C,D₁) (live.nominalJetPair book)).mpr ⟨hC,hD⟩
    exact (one i true live stem stemClose C D₁ nearCD b hb).2 1 le_rfl
  let col (u:Model):=N.primaryColumn u (P.sheetLaw j) (P.mark j u)
  have identify (u:Model) (hu:u∈P.window) (hm:N.metric u=met) :
      col u=live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem u):=by
    rw [show col u=(P.menu u hu).column j from (P.menu_column u hu j).symm]
    exact menu.joint_column_at_scale anchors hx stamp kernel frames j u hu stress hm
  have centerNear:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)≤δ₁:=by
    rw [eqn]
    exact withinY.trans (half_le_self δpos.le)
  have basePrice:‖col y‖≤M₀:=by
    rw [identify y P.atCenter my]
    exact (value i true live stem stemClose (N.row y) (fderiv ℝ N.row y) centerNear (N.frame y) fy).1
  have moveCol:‖col z-col y‖≤price*η:=by rw [identify z hz mz,identify y P.atCenter my];exact diff
  let O:=Metric.ball nominal.1 δread
  have valid (C:Vg→L[ℝ]ObsOut) (hC:C∈O) := read C (measuredOperatorBall.mp hC)
  exact normalizedMeanGraphColumn_oscillation N y z P.graph P.coordinates menu.center_projection
    menu.coordinates_norm met pos my mz O Metric.isOpen_ball (convex_ball _ _) (fun C hC=>(valid C hC).1)
    (measuredOperatorBall.mpr readY) (measuredOperatorBall.mpr readZ) hK hη hp hM
    (fun C hC=>(valid C hC).2) drow col basePrice moveCol

/-- The original coordinate margin persists on any specified subset of the first room
where its three measured fields have the prepaid oscillation. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.contains_of_column_motion
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K₀ γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (pos:∀ v:Vg,v≠0→0<met v v) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    (Z:Set Model) (yZ:y∈Z) (inside:Z⊆P.window)
    (K₁ price η δread:ℝ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price) (hη:0≤η)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale) (one:book.WholeHaarPrice δ₁ upper 1 price angularScale)
    (onto:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δ₁→Surjective C)
    (reader:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δread→Surjective C ∧ FullMeanReaderJetPrice met 1 K₁ C)
    (price₀:∀ z∈Z,‖metricKernelProjection met (N.row z)‖≤K₀)
    («near»:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2)
    (rowIn:∀ z∈Z,‖N.row z-nominal.1‖<δread) (frame:∀ z∈Z,‖N.frame z‖<upper)
    (motion:∀ z∈Z,‖N.row z-N.row y‖≤η ∧ ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η ∧ ‖N.frame z-N.frame y‖≤η)
    (fits:(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ) : Z⊆W.domain := by
  have fullNear z (hz:z∈Z):_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁:=
    («near» z hz).trans_lt (half_lt_self δpos)
  apply W.contains anchors hx stamp kernel frames Z inside fullNear frame
  · intro z hz
    have raw:=menu.raw_bound_at anchors hx stamp kernel frames nominal registered upper M₀ K₀
      value z (inside hz) stress (metric (P.inDomain (inside hz))) (fullNear z hz).le (frame z hz).le (price₀ z hz)
    exact raw.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · intro z hz j
    obtain ⟨drow,djet,dframe⟩:=motion z hz
    exact (menu.vector_oscillation anchors hx stamp kernel frames nominal registered pos haar compact
      upper M₀ K₁ price η δread hM hK hp hη value one onto reader z (inside hz) stress
      (metric (P.inDomain P.atCenter)) (metric (P.inDomain (inside hz))) («near» y yZ) («near» z hz)
      (rowIn y yZ) (rowIn z hz) (frame y yZ).le (frame z hz).le drow djet dframe j).trans_lt fits

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.closedBall_of_spatial_price
    {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (paid:book.WholeHaarPrice δ₁ upper 0 M₀)
    (stress:N.stress=j₀) (metric:EqOn N.metric (fun _=>met) N.domain)
    (s:ℝ) (hs:0≤s) (inside:Metric.closedBall y s⊆P.window)
    («near»:∀ z∈Metric.closedBall y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈Metric.closedBall y s,‖N.frame z‖<upper)
    (inverse:∀ z∈Metric.closedBall y s,‖metricKernelProjection met (N.row z)‖≤K)
    (w:{t:ℝ // 0<t}) (fee:ℝ)
    (cost:∀ j:Fin P.count,WeightedJetBound 1 w (Metric.closedBall y s) (fun z=>P.vector z j) fee)
    (room:s*fee<γ*(w:ℝ)) : Metric.closedBall y s⊆W.domain := by
  refine W.contains anchors hx stamp kernel frames _ inside «near» frame ?_ ?_
  · intro z hz
    have h:=menu.raw_bound_at anchors hx stamp kernel frames nominal registered upper M₀ K
      paid z (inside hz) stress (metric (P.inDomain (inside hz))) («near» z hz).le (frame z hz).le (inverse z hz)
    exact h.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · intro z hz j
    let f:=fun z=>P.vector z j
    have derivative (p:Model) (hp:p∈Metric.closedBall y s) : ‖fderiv ℝ f p‖≤fee/(w:ℝ) := by
      apply (le_div_iff₀ w.property).mpr
      simpa only [mul_comm, pow_one, norm_iteratedFDeriv_one] using (cost j).2 1 le_rfl p hp
    have diff (p:Model) (hp:p∈Metric.closedBall y s) : DifferentiableAt ℝ f p :=
      ((P.vector_smooth j).contDiffAt (P.openWindow.mem_nhds (inside hp))).differentiableAt (by simp)
    have estimate := (convex_closedBall y s).norm_image_sub_le_of_norm_fderiv_le diff derivative
      (Metric.mem_closedBall_self hs) hz
    have displacement:‖z-y‖≤s := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    calc
      ‖P.vector z j-P.vector y j‖≤(fee/(w:ℝ))*‖z-y‖:=estimate
      _≤(fee/(w:ℝ))*s:=mul_le_mul_of_nonneg_left displacement (div_nonneg (cost j).1 w.property.le)
      _=(s*fee)/(w:ℝ):=by ring
      _<γ:=(div_lt_iff₀ w.property).mpr room

/-- Test a prescribed observation radius against the paid spatial row,
its derivative, the frame, and the variation of the fixed Haar menu. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.closedBall_of_row_frame
    {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    (s:ℝ) (hs:0≤s) (inside:Metric.closedBall y s⊆P.window)
    («near»:∀ z∈Metric.closedBall y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈Metric.closedBall y s,‖N.frame z‖<upper)
    (w:{t:ℝ // 0<t}) (R R₁ S price:ℝ) (hK:0≤K) (hp:0≤price)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀) (derivative:book.WholeHaarPrice δ₁ upper 1 price)
    (rowPaid:WeightedJetBound 1 w (Metric.closedBall y s) N.row R)
    (firstPaid:WeightedJetBound 1 w (Metric.closedBall y s) (fderiv ℝ N.row) R₁)
    (framePaid:WeightedJetBound 1 w (Metric.closedBall y s) N.frame S)
    (inverse:∀ z∈Metric.closedBall y s,FullMeanReaderJetPrice met 1 K (N.row z)) :
    let H:=max (max anchors.stemBudget (max R R₁)) S
    let vectorFee:=2*(‖met.symm.toContinuousLinearMap‖*(K*(1+2*R)))*(price*(1+2*H))
    s*vectorFee<γ*(w:ℝ) → Metric.closedBall y s⊆W.domain := by
  intro H vectorFee fits
  obtain ⟨_,columns⟩ := menu.spatial_prices_of_jet anchors hx stamp kernel frames
    nominal registered positive haar compact stress metric inside w 1 R R₁ S K price upper
    hK hp derivative «near» (fun z hz=>(frame z hz).le) rowPaid firstPaid framePaid inverse
  refine W.closedBall_of_spatial_price anchors hx stamp kernel frames registered value
    stress metric s hs inside «near» frame (fun z hz=>(inverse z hz).1) w vectorFee ?_ fits
  intro j
  simpa [vectorFee,H,Nat.factorial,add_assoc] using (columns j).2

theorem OriginalTerminalTemplates.Anchors.HaarMenu.template_window
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper A B γ:ℝ)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) nominal<δ₁)
    (frame:‖N.frame y‖<upper) (hγ:0<γ)
    (floor:∀ u:CriticalEmbedding.E n,‖u‖=1→∃ j,γ≤ inner ℝ (P.vector y j) u)
    (columns:∀ j,‖(P.menu y P.atCenter).column j‖≤A)
    (reader:‖nativeMeanGraphRead N P.graph P.coordinates y‖≤B) :
    Nonempty (menu.TemplateWindow anchors hx stamp kernel frames nominal upper (max A (max B 1)+1) (γ/2)) := by
  classical
  let slots:=menu.slots anchors hx stamp kernel frames
  let Mraw:=max A (max B 1)+1
  let shape:=fun z=>(N.row z,fderiv ℝ N.row z)
  let W₀:=P.window ∩ shape ⁻¹' Metric.ball nominal δ₁
  let W₁:=W₀∩N.frame ⁻¹' Metric.ball 0 upper
  let W₂:=W₁∩(P.templateRaw slots) ⁻¹' Metric.ball 0 Mraw
  let W:=W₂ ∩ (fun z=>P.vector z-P.vector y) ⁻¹' Metric.ball (0:Fin P.count→CriticalEmbedding.E n) (γ/2)
  have shapeC:ContinuousOn shape P.window := ((N.rowSmooth.prodMk
    (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp))).mono P.inDomain).continuousOn
  have op₀:IsOpen W₀:=shapeC.isOpen_inter_preimage P.openWindow Metric.isOpen_ball
  have sub₀:W₀⊆P.window:=inter_subset_left
  have op₁:IsOpen W₁:=(N.frameSmooth.mono (sub₀.trans P.inDomain)).continuousOn.isOpen_inter_preimage op₀ Metric.isOpen_ball
  have sub₁:W₁⊆P.window:=inter_subset_left.trans sub₀
  have reg:=P.templateRaw_smooth slots
  have op₂:IsOpen W₂:=(reg.mono sub₁).continuousOn.isOpen_inter_preimage op₁ Metric.isOpen_ball
  have sub₂:W₂⊆P.window:=inter_subset_left.trans sub₁
  have vec:ContDiffOn ℝ ∞ P.vector W₂:=(contDiffOn_pi.mpr P.vector_smooth).mono sub₂
  have op:IsOpen W:=(vec.sub contDiffOn_const).continuousOn.isOpen_inter_preimage op₂ Metric.isOpen_ball
  have sub:W⊆P.window:=inter_subset_left.trans sub₂
  have accept (z:Model) (hz:z∈P.window) (jump:_root_.Dist.dist (shape z) nominal<δ₁)
      (fc:‖N.frame z‖<upper) (raw:‖P.templateRaw slots z‖<Mraw)
      (small:∀ j,‖P.vector z j-P.vector y j‖<γ/2) : z∈W := by
    have delta:‖P.vector z-P.vector y‖<γ/2:=(pi_norm_lt_iff (half_pos hγ)).mpr small
    exact ⟨⟨⟨⟨hz,jump⟩,by simpa only [Metric.mem_ball,dist_zero_right] using fc⟩,
      by simpa only [Metric.mem_ball,dist_zero_right] using raw⟩,
      by simpa only [Metric.mem_ball,dist_zero_right] using delta⟩
  have cy:y∈W:=accept y P.atCenter «near» frame
    ((P.templateRaw_bound slots y P.atCenter A B columns reader).trans_lt (by dsimp [Mraw]; linarith))
    (fun _=>by simpa only [sub_self,norm_zero] using half_pos hγ)
  have margin (z:Model) (hz:z∈W) (u:CriticalEmbedding.E n) (unit:‖u‖=1) :
      ∃ j,γ/2≤ inner ℝ (P.vector z j) u := by
    obtain ⟨j,h⟩:=floor u unit
    have dv:‖P.vector z-P.vector y‖<γ/2:=by simpa only [Metric.mem_ball,dist_zero_right] using hz.2
    have diff:‖P.vector z j-P.vector y j‖≤γ/2:=(norm_le_pi_norm (P.vector z-P.vector y) j).trans dv.le
    have h₁:=real_inner_le_norm (P.vector y j-P.vector z j) u
    rw [inner_sub_left,unit,mul_one,norm_sub_rev] at h₁
    exact ⟨j,by linarith⟩
  refine ⟨{
    domain:=W,opened:=op,center:=cy,subset:=sub,row_near:=fun _ hz=>hz.1.1.1.2,
    frame_bound:=?_,regular:=reg.mono sub,cost:=?_,margin:=?_,«hull»:=?_,accept:=accept}⟩
  · intro z hz
    have h:‖N.frame z‖<upper:=by simpa only [Metric.mem_ball,dist_zero_right] using hz.1.1.2
    exact h.le
  · intro z hz
    have h:‖P.templateRaw slots z‖<Mraw:=by simpa only [Metric.mem_ball,dist_zero_right] using hz.1.2
    exact h.le
  · intro z hz a u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    refine ⟨slots.symm j,?_⟩
    rw [(P.templateRaw_columns slots z (sub hz) a (slots.symm j)).2.1,slots.apply_symm_apply]
    exact hj
  · letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
    intro z hz
    apply closedBall_subset_convexHull_of_finite_support
    intro u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    exact ⟨j,hj.trans_eq (real_inner_comm u (P.vector z j))⟩

/-- A coordinate direction fixes one prescribed-unit central stress. The
conversion factor bounds every covector on this same stress, including
polar forms evaluated at another point of this room. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.center_stress_test
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (same:N.metric y=met) (U:ℝ) (hU:0<U)
    (unitPrice:∀ v:Vg,unitOn v → ‖v‖≤U) (u:CriticalEmbedding.E n) (unit:‖u‖=1) :
    ∃ v:Vg,v∈(N.row y).ker ∧ unitOn v ∧ ∃ a>0,a≤(max 1 ‖met.toContinuousLinearMap‖)*2*U ∧
      ∀ H:StrongDual ℝ Vg,H v=a*inner ℝ (nativeMeanGraphRead N P.graph P.coordinates y H) u := by
  let hy:=P.inDomain P.atCenter
  let coord:=(P.menu y P.atCenter).coordinates
  have nz:u≠0:=by intro zero;rw [zero,norm_zero] at unit;norm_num at unit
  obtain ⟨v,nv,dual⟩:=physical_right_kernel_read (hy:=hy) coord u nz
  let co:=originalChartTensorEquiv j₀ hx
  let a:=(Real.sqrt (stressMetricForm g x (co.symm (v:Vg)) (co.symm (v:Vg))))⁻¹
  obtain ⟨ha,ker,_,energy⟩:=actual_row_normalize_stress j₀ g x hx (N.row y) v v.property
    (fun zero=>nv (Subtype.ext zero))
  let q₀:=a • (v:Vg)
  have cost:‖q₀‖≤U:=unitPrice q₀ energy
  let w:=coord.symm u
  have bound:‖(w:Vg)‖≤2:=by
    have paid:=menu.coordinate_bound anchors hx stamp kernel frames y P.atCenter u
    simpa only [unit,mul_one] using paid
  have readOne:N.metric y (w:Vg) (v:Vg)=1:=by
    rw [dual,show coord w=u from coord.apply_symm_apply u,real_inner_self_eq_norm_sq,unit,one_pow]
  have scaled:N.metric y (w:Vg) q₀=a:=by
    change N.metric y (w:Vg) (a • (v:Vg))=a
    rw [_root_.map_smul,smul_eq_mul,readOne,mul_one]
  have upper:‖(N.metric y).toContinuousLinearMap‖≤max 1 ‖met.toContinuousLinearMap‖:=by
    rw [same];exact le_max_right _ _
  have cap:a≤(max 1 ‖met.toContinuousLinearMap‖)*2*U:=calc
    a=‖N.metric y (w:Vg) q₀‖:=by rw [scaled,Real.norm_eq_abs,abs_of_pos ha]
    _≤‖N.metric y (w:Vg)‖*‖q₀‖:=(N.metric y (w:Vg)).le_opNorm q₀
    _≤_:=mul_le_mul (((N.metric y).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul upper bound (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))) cost
      (norm_nonneg _) (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num))
  refine ⟨q₀,ker,energy,a,ha,cap,?_⟩
  intro H
  have named:nativeMeanGraphRead N P.graph P.coordinates y H=coord (N.projectMean y hy H):=
    nativeMeanGraphRead_same N P.graph P.coordinates y hy (P.inGraph P.atCenter) H
  rw [named,←dual,projected_mean_kernel_read]
  exact H.map_smul a (v:Vg)

/-- When the same central stress sees every angular polarization with its
original sign, its full integrated column has norm controlled relative to
that reading. Only the unweighted reader perturbation enters the motion
test; the positive physical margin may be purchased later. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.relative_coordinate_margin
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (same:N.metric y=met) (U V physical dR:ℝ) (hU:0<U) (hV:0≤V)
    (hp:0<physical) (hd:0≤dR) (unitPrice:∀ v:Vg,unitOn v → ‖v‖≤U)
    (z:Model) (hz:z∈P.window)
    (change:‖nativeMeanGraphRead N P.graph P.coordinates z-
      nativeMeanGraphRead N P.graph P.coordinates y‖≤dR)
    (selected:∀ v∈(N.row y).ker,unitOn v → ∃ j:Fin P.count,
      let column:=(P.menu z hz).column j
      physical≤column v ∧ ‖column‖≤V*(column v)) :
    let cap:=(max 1 ‖met.toContinuousLinearMap‖)*2*U
    dR*V≤(2*cap)⁻¹ → ∀ u:CriticalEmbedding.E n,‖u‖=1 →
      ∃ j:Fin P.count,physical/(2*cap)≤ inner ℝ (P.vector z j) u := by
  intro cap movement u unit
  have capPos:0<cap:=mul_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by norm_num)) hU
  obtain ⟨v,null,energy,a,ha,aCap,all⟩:=menu.center_stress_test anchors hx stamp kernel frames same
    U hU unitPrice u unit
  obtain ⟨j,measured,normed⟩:=selected v null energy
  let T:=(P.menu z hz).column j
  let R:=nativeMeanGraphRead N P.graph P.coordinates
  have pos:0<T v:=hp.trans_le measured
  have base:T v=a*inner ℝ (R y T) u:=all T
  have basePos:0< inner ℝ (R y T) u:=pos_of_mul_pos_right (show 0<a*inner ℝ (R y T) u by rw [←base];exact pos) ha.le
  have cash:T v/cap≤ inner ℝ (R y T) u:=(div_le_iff₀ capPos).2 <| by
    calc T v=a*inner ℝ (R y T) u:=base
         _≤cap*inner ℝ (R y T) u:=mul_le_mul_of_nonneg_right aCap basePos.le
         _=inner ℝ (R y T) u*cap:=mul_comm _ _
  have back:‖R y-R z‖≤dR:=by rw [norm_sub_rev];exact change
  have err:inner ℝ (R y T) u-inner ℝ (R z T) u≤T v/(2*cap):=calc
    _=inner ℝ ((R y-R z) T) u:=by rw [ContinuousLinearMap.sub_apply,inner_sub_left]
    _≤‖(R y-R z) T‖*‖u‖:=real_inner_le_norm _ _
    _≤dR*(V*(T v)):=by
      rw [unit,mul_one]
      exact ((R y-R z).le_opNorm T).trans (mul_le_mul back normed (norm_nonneg T) hd)
    _=(dR*V)*(T v):=by ring
    _≤(2*cap)⁻¹*(T v):=mul_le_mul_of_nonneg_right movement pos.le
    _=T v/(2*cap):=by rw [div_eq_mul_inv,mul_comm]
  have split:T v/cap=T v/(2*cap)+T v/(2*cap):=by field_simp [ne_of_gt capPos] <;> ring
  have pay:physical/(2*cap)≤T v/(2*cap):=
    div_le_div_of_nonneg_right measured (mul_nonneg (by norm_num) capPos.le)
  have value:P.vector z j=R z T:=by
    change nativeMeanGraphRead N P.graph P.coordinates z (N.primaryColumn z (P.sheetLaw j) (P.mark j z))=_
    rw [←P.menu_column z hz j]
  refine ⟨j,?_⟩
  rw [value]
  exact pay.trans (by linarith only [cash,split,err])

/-- The support window may be the entire purchased room when the
signed directions are tested against their central physical stresses. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.relative_template_window
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (upper rawCost U V physical dR:ℝ) (hU:0<U) (hV:0≤V) (hp:0<physical) (hd:0≤dR)
    (unitPrice:∀ u:Vg,unitOn u → ‖u‖≤U) (my:N.metric y=met)
    («near»:∀ z∈P.window,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈P.window,‖N.frame z‖≤upper)
    (rawBound:∀ z∈P.window,‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖≤rawCost)
    (reader:∀ z∈P.window,‖nativeMeanGraphRead N P.graph P.coordinates z-
      nativeMeanGraphRead N P.graph P.coordinates y‖≤dR)
    (selected:∀ z,∀ hz:z∈P.window,∀ u∈(N.row y).ker,unitOn u → ∃ j:Fin P.count,
      let column:=(P.menu z hz).column j
      physical≤column u ∧ ‖column‖≤V*(column u))
    (movement:dR*V≤(2*((max 1 ‖met.toContinuousLinearMap‖)*2*U))⁻¹) :
    ∃ W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost
      (physical/(2*((max 1 ‖met.toContinuousLinearMap‖)*2*U))),W.domain=P.window := by
  classical
  let slots:=menu.slots anchors hx stamp kernel frames
  have margin (z:Model) (hz:z∈P.window) :=
    menu.relative_coordinate_margin anchors hx stamp kernel frames my U V physical dR
      hU hV hp hd unitPrice z hz (reader z hz) (selected z hz) movement
  refine ⟨{
    domain:=P.window,opened:=P.openWindow,center:=P.atCenter,subset:=Subset.rfl,
    row_near:=«near»,frame_bound:=frame,regular:=P.templateRaw_smooth slots,cost:=rawBound,
    margin:=?_,«hull»:=?_,accept:=fun _ hz _ _ _ _=>hz},rfl⟩
  · intro z hz a u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    refine ⟨slots.symm j,?_⟩
    rw [(P.templateRaw_columns slots z hz a (slots.symm j)).2.1,slots.apply_symm_apply]
    exact hj
  · letI : Nonempty (Fin P.count):=⟨⟨0,P.positiveCount⟩⟩
    intro z hz
    apply closedBall_subset_convexHull_of_finite_support
    intro u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    exact ⟨j,hj.trans_eq (real_inner_comm u (P.vector z j))⟩

/-- This reader tolerance is purchased using the bare angular polarization
bound and the fixed reference metric. The integrated physical margin is
chosen after the terminal frame. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.relative_reader_threshold
    (U V K:ℝ) (hU:0<U) (hV:0≤V) (hK:0≤K) :
    ∃ osc>0,∀ η∈Icc 0 osc,
      ((‖met.symm.toContinuousLinearMap‖*K)*η)*V≤
        (2*((max 1 ‖met.toContinuousLinearMap‖)*2*U))⁻¹ := by
  let cap:=(max 1 ‖met.toContinuousLinearMap‖)*2*U
  have hc:0<2*cap:=mul_pos (by norm_num)
    (mul_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by norm_num)) hU)
  let rate:=(‖met.symm.toContinuousLinearMap‖*K)*V
  have hrate:0≤rate:=mul_nonneg (mul_nonneg (norm_nonneg _) hK) hV
  have den:0<1+rate:=by linarith only [hrate]
  refine ⟨(2*cap)⁻¹/(1+rate),div_pos (inv_pos.mpr hc) den,?_⟩
  intro η hη
  calc
    ((‖met.symm.toContinuousLinearMap‖*K)*η)*V=η*rate:=by dsimp only [rate];ring
    _≤η*(1+rate):=mul_le_mul_of_nonneg_left (by linarith only [hrate]) hη.1
    _≤(2*cap)⁻¹:=(le_div_iff₀ den).mp hη.2

/-- One reader tolerance works for every original unit stress in every
preferred chart on its purchased cutoff. -/
theorem original_relative_reader_price (b₀:Basis (Fin n) ℝ Model)
    (tensor:Vg≃ₗ[ℝ]SymmetricSquare Model) (chart₀:«ι»→M)
    (charts₀:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart₀ i))
    (metric:Vg≃L[ℝ]StrongDual ℝ Vg) (V K:ℝ) (hV:0≤V) (hK:0≤K) :
    ∃ U>0,(∀ i x,∀ hx:x∈(extChartAt IM (chart₀ i)).source,
      x∈originalCutoffBody atlas chart₀ i → ∀ v:Vg,
      let Q:=(originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x Q Q=1 → ‖v‖≤U) ∧ ∃ osc>0,∀ η∈Icc 0 osc,
      ((‖metric.symm.toContinuousLinearMap‖*K)*η)*V≤
        (2*((max 1 ‖metric.toContinuousLinearMap‖)*2*U))⁻¹ := by
  obtain ⟨S,compactS,_,_,_,unit⟩:=original_cutoff_unit_stress_compact
    (atlas:=atlas) (g:=g) b₀ tensor chart₀ charts₀
  obtain ⟨C,bounded⟩:=compactS.bddAbove_image continuous_norm.continuousOn
  have positive:0<max 1 C:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 C,positive,?_,?_⟩
  · intro i x hx mem v Q energy
    exact (bounded ⟨v,unit i x mem v energy,rfl⟩).trans (le_max_right _ _)
  · exact OriginalTerminalTemplates.Anchors.HaarMenu.relative_reader_threshold
      (met:=metric) (max 1 C) V K positive hV hK

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.raw_spatial_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    {Z:Set Model} (obs:Z⊆W.domain) (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S K price:ℝ)
    (hK:0≤K) (hp:0≤price) (all:book.WholeHaarPrice δ₁ upper J price angularScale)
    (rowPaid:WeightedJetBound J v Z N.row R) (derivativePaid:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framePaid:WeightedJetBound J v Z N.frame S)
    (inverse:∀ z∈Z,FullMeanReaderJetPrice met J K (N.row z)) :
    let host:=max (max anchors.stemBudget (max R R₁)) S
    let col:=(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*host)^J
    let reader:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
    WeightedJetBound J v Z (P.templateRaw (menu.slots anchors hx stamp kernel frames)) (max col (max reader 1)) := by
  intro host col reader
  obtain ⟨readerFee,columns⟩ := menu.spatial_prices_of_jet anchors hx stamp kernel frames
    nominal registered positive haar compact stress metric (obs.trans W.subset) v J R R₁ S K
    price upper hK hp all (fun z hz=>W.row_near z (obs hz)) (fun z hz=>W.frame_bound z (obs hz))
    rowPaid derivativePaid framePaid inverse
  exact P.templateRaw_weighted _ (obs.trans W.subset) v J col reader (fun j=>(columns j).1) readerFee

open GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- The scalar is selected from the finite anchor layouts before the
iteration, its grade, and the reached material equation. The primitive
price subsequently applies to the actual Gaussian plans and measures. -/
theorem OriginalTerminalTemplates.Anchors.exists_physical_template_prices
    (Mraw margin:ℝ) (hM:0≤Mraw) (hm:0<margin) (keepFloor:Bool:=false) :
    ∃ scalar:ℝ,0<scalar ∧ ∀ (level m₀:ℕ) (slowPrice:anchors.Layout→ℝ),
      (∀ t,1≤slowPrice t) →
      let kernelGrade:=Checks.outputGrade (blockExponent level)
      let J:=quarticFeedbackBase m₀ (nativeGridFeedbackDepth n level) (0:Fin 2).castSucc+3
      ∃ unit:ℝ≥0,∀ (win:MixedPriceGeometry atlas) (centers:«ι»→Model) (s:{t:ℝ // 0<t})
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
            (slowPrice ⟨i,menu.active⟩) →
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
            if keepFloor then 1≤coefficient else 0<coefficient) ∧
          (unit:ℝ)≤(unit:ℝ)*site.δ^(-1:ℝ) := by
  classical
  obtain ⟨scalar,positive,stages⟩ :=
    SpatialGaussianFamily.exists_uniform_physical_zeroMean_prices_of_templates_with_floor atlas j₀
      anchors.TemplateLabels anchors.templateCount anchors.templateDim anchors.templateSlot
      (fun _=>Mraw) (fun _=>margin) (fun _=>hM) (fun _=>hm)
  refine ⟨scalar,positive,?_⟩
  intro level m₀ slowPrice slowOne kernelGrade J
  obtain ⟨unit,all⟩ := stages level m₀ slowPrice slowOne
  refine ⟨unit,?_⟩
  intro win centers s small blocks grade exponent metric₀ initial smoothInitial μ₀ hμ μone
    fine hfine smallFine state phase wave standard buffer site v i k original stress
    F₀ e₀ σ₀ N₀ y P x hx stamp kernel frames angularScale menu nominal upper W subset bslow fit price
    angle _ _ _ _ _ angularBody A family pol data
  let slots:=menu.slots anchors hx stamp kernel frames
  let t:anchors.Layout:=⟨i,menu.active⟩
  obtain ⟨forcing,strict,reserve⟩ := all t k (Fin P.count) slots angle angularBody win
    centers s small blocks grade exponent metric₀ initial smoothInitial μ₀ hμ μone
    fine hfine smallFine state phase wave standard buffer i original stress A family pol
    bslow fit (P.templateRaw slots) (W.regular.mono subset) (fun z hz=>W.cost z (subset hz))
    (fun j _ hj z hz=>price.2 j hj z hz) (fun z hz=>W.margin z (subset hz))
    (fun z _=>data.coordinate z) data.enumeration data.label data.column data.read data.mask data.guard
  refine ⟨forcing,?_,reserve⟩
  intro z hz j plateau
  have p := strict z hz (slots.symm j)
  have paid : 1≤(A z).selected 0 scalar (original.readGlobalMeanTensor site.demand z.val)
      (family.labels z j).1 (family.labels z j).2 := by
    simpa only [Equiv.apply_symm_apply] using p (by simpa only [Equiv.apply_symm_apply] using plateau)
  cases keepFloor
  · exact zero_lt_one.trans_le paid
  · exact paid

include hh rawSmooth in
/-- Every selected label can be tested against one reached nominal pair.
The stress witnessing membership may depend on the label. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_common_pair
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
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P angularScale) :
    menu.CommonPair anchors hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y) := by
  intro j l
  obtain ⟨v,_,_,hit⟩ := (menu.selected (menu.index j).val).mp (menu.index j).property
  obtain ⟨z₀,member,physical,_⟩ := hit
  refine ⟨z₀,member,?_⟩
  exact OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    (anchors.matched l z₀ member) v physical

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_right_price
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
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P angularScale) {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx _ _ _
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y) upper rawCost γ)
    (domain:W.domain=P.window) (metric:N.metric=fun _=>met) (stress:N.stress=j₀)
    (half:δ₁≤r/2) {K:ℝ} (paid:book.RightBounds K) : P.RightPrice K := by
  have registered:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  exact menu.right_price anchors hx _ _ _ _ registered stress (fun z _=>congrFun metric z)
    (fun z hz=>(W.row_near z (domain.symm ▸ hz)).le.trans half) paid

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.reached_right_price

include hh rawSmooth in
/-- A reached room uses the same sheet, source and Hessian as its early
template on the entire purchased window. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_gaussian_bounds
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
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P angularScale) {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx _ _ _
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y) upper rawCost γ)
    (domain:W.domain=P.window) (metric:N.metric=fun _=>met) («λ» value:ℝ)
    (paid:book.GaussianBounds δ₁ upper «λ» value) : P.PolynomialGaussianBounds r «λ» value := by
  have registered:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  intro z hz j scale hscale θ d
  have here:z∈W.domain:=domain.symm ▸ hz
  exact menu.sheet_gaussian_bounds anchors hx _ _ _ _ registered upper «λ» value paid z
    (congrFun metric z) (W.row_near z here).le (W.frame_bound z here) j scale hscale θ d

include hh rawSmooth in
/-- At a reached slot the test point and its frozen anchor enter different
arguments of the paid tube. Uniform bounds for the nominated Haar laws
then apply to the actual finite subset and every direction in the real kernel. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_prices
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
    (strength₁ upper γ M₀:ℝ) (J:ℕ)
    (first:book.WholeHaarFloor δ₁ strength₁ upper γ) (all:book.WholeHaarPrice δ₁ upper J M₀)
    (stress:N.stress=j₀) (metric:N.metric y=met) (upperBound:‖N.frame y‖≤upper)
    (lowerBound:∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖N.frame y u‖)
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
        ‖iteratedFDeriv ℝ k (fz.jointColumn (registry:=book))
          (((fz.mark,fz.action),(N.row y,fderiv ℝ N.row y)),N.frame y)‖≤M₀ := by
  let actualStamp := terminalMark (chart i) terminalWidth x
  let actualKernel : Set (Old x) := actualAngularKernel terminalWidth x
  have test (j:Fin P.count) (v:Vg)
      (hit:anchors.Hit (menu.index j).val N y x hx actualStamp actualKernel (seeds.basis a) v) :
      γ≤(P.menu y P.atCenter).column j v ∧ ‖(P.menu y P.atCenter).column j‖≤M₀ ∧
        ∀ k≤J,let fz:=anchors.frozen (menu.index j).val
          ‖iteratedFDeriv ℝ k (fz.jointColumn (registry:=book))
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
      (N.frame y) upperBound lowerBound v fits
    have upperJet := all i true live stem move (N.row y) (fderiv ℝ N.row y) «near»
      (N.frame y) upperBound
    have column := menu.joint_column anchors hx actualStamp actualKernel (seeds.basis a)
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

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
