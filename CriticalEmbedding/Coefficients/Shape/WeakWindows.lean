import CriticalEmbedding.Coefficients.Shape.FixedMoments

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
/-- The original early value and first-derivative receipts license the entire stated feedback subset for the same sampled menu. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_feedback_window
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
    (owner:rooms.chart a=i)
    (innerY:center+(terminalWidth:ℝ) • y∈Metric.ball (atlas.chart i a) (rooms.radius a/8))
    (strength₁ upper physical γ M₀ K₀ K₁ price η δread:ℝ)
    (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price) (hη:0≤η)
    (positive:∀ v:Vg,v≠0→0<met v v) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k))
    (first:book.WholeHaarFloor δ₁ strength₁ upper physical)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀) (one:book.WholeHaarPrice δ₁ upper 1 price)
    (coordinate:anchors.CoordinateMargin physical γ)
    (bought₀:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (bought₁:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 δread K₁)
    (stress:N.stress=j₀) (metric:EqOn N.metric (fun _=>met) N.domain)
    (lowerBound:∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖N.frame y u‖)
    (Z:Set Model) (yZ:y∈Z) (inside:Z⊆P.window)
    (frame:∀ z∈Z,‖N.frame z‖<upper)
    (motion:∀ z∈Z,‖N.row z-N.row y‖≤η ∧ ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η ∧ ‖N.frame z-N.frame y‖≤η)
    (fits:(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2) :
    let nominal:=( originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
    (∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2 ∧ ‖N.row z-nominal.1‖<δread) →
    ∃ W:menu.TemplateWindow anchors hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2), Z⊆W.domain := by
  subst i
  let i:=rooms.chart a
  intro nominal «near»
  obtain ⟨W⟩:=menu.reached_template_window
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) anchors hx a charts center hy actual solve
    hs rangeχ marked imm rad geom rot hd hflag hsite smooth rfl innerY strength₁ upper physical γ M₀ K₀
    hγ first value coordinate bought₀ stress (metric (P.inDomain P.atCenter)) (frame y yZ) lowerBound
    ((«near» y yZ).1.trans_lt (half_lt_self δpos))
  have registered:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  have fee₀:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth met 0 δ₁ K₀
    bought₀ terminalWidth a center y innerY
  have fee₁:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth met 1 δread K₁
    bought₁ terminalWidth a center y innerY
  refine ⟨W,W.contains_of_column_motion anchors hx _ _ _ registered positive haar compact stress metric
    Z yZ inside K₁ price η δread hM hK hp hη value one (fun C hC=>(fee₀ C hC.le).1.1)
      (fun C hC=>⟨(fee₁ C hC.le).1.1,(fee₁ C hC.le).2⟩) ?_
      (fun z hz=>(«near» z hz).1) (fun z hz=>(«near» z hz).2) frame motion fits⟩
  intro z hz
  have close₀:‖N.row z-nominal.1‖≤δ₁:=by
    rw [←dist_eq_norm]
    exact (le_max_left (_root_.Dist.dist (N.row z) nominal.1) (_root_.Dist.dist (fderiv ℝ N.row z) nominal.2)).trans
      ((«near» z hz).1.trans (half_le_self δpos.le))
  exact (fee₀ (N.row z) close₀).2.1

include hh rawSmooth in
/-- Extend the tested center sheets across the purchased set using the common coordinate margin. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_tested_feedback_window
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
    (owner:rooms.chart a=i)
    (innerY:center+(terminalWidth:ℝ) • y∈Metric.ball (atlas.chart i a) (rooms.radius a/8))
    (upper physical γ M₀ K₀ K₁ price η δread:ℝ)
    (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price) (hη:0≤η)
    (positive:∀ v:Vg,v≠0→0<met v v) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k))
    (first:book.TestedHaarFloor δ₁ upper (r^2) physical angularScale)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale) (one:book.WholeHaarPrice δ₁ upper 1 price angularScale)
    (coordinate:anchors.CoordinateMargin physical γ)
    (bought₀:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (bought₁:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 δread K₁)
    (stress:N.stress=j₀) (metric:EqOn N.metric (fun _=>met) N.domain)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (start:Local)
    (gain:let w₀:=funded i center start
          let V:=w₀.point ⁻¹' roomBase a
          let w:=workingShapeWindow w₀ V V
          let F₀:=actualFrame a i (w.point)
          ∀ v:ObsOut,‖N.frame y v‖=‖terminalHeldStrength F₀ w.C y v‖)
    (Z:Set Model) (yZ:y∈Z) (inside:Z⊆P.window)
    (frame:∀ z∈Z,‖N.frame z‖<upper)
    (motion:∀ z∈Z,‖N.row z-N.row y‖≤η ∧ ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η ∧ ‖N.frame z-N.frame y‖≤η)
    (fits:(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2) :
    let nominal:=( originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
    (∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2 ∧ ‖N.row z-nominal.1‖<δread) →
    ∃ W:menu.TemplateWindow anchors hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2), Z⊆W.domain := by
  subst i
  let i:=rooms.chart a
  intro nominal «near»
  have ground:=menu.reached_physical_ground_pair_at_scales
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) anchors hx a charts center hy actual solve
    hs rangeχ marked imm rad geom rot hd hflag hsite smooth strong start gain
    ((«near» y yZ).1.trans (half_le_self δpos.le)) angularScale ⟨(lt_of_lt_of_eq P.radius_pos menu.radius).le,menu.scale_le⟩
  obtain ⟨W⟩:=menu.reached_ground_template_window
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) anchors hx a charts center hy actual solve
    hs rangeχ marked imm rad geom rot hd hflag hsite smooth rfl innerY (r^2) upper physical γ M₀ K₀
    hγ first value coordinate bought₀ stress (metric (P.inDomain P.atCenter)) (frame y yZ) ground
    ((«near» y yZ).1.trans_lt (half_lt_self δpos))
  have registered:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  have fee₀:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth met 0 δ₁ K₀
    bought₀ terminalWidth a center y innerY
  have fee₁:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth met 1 δread K₁
    bought₁ terminalWidth a center y innerY
  refine ⟨W,W.contains_of_column_motion anchors hx _ _ _ registered positive haar compact stress metric
    Z yZ inside K₁ price η δread hM hK hp hη value one (fun C hC=>(fee₀ C hC.le).1.1)
      (fun C hC=>⟨(fee₁ C hC.le).1.1,(fee₁ C hC.le).2⟩) ?_
      (fun z hz=>(«near» z hz).1) (fun z hz=>(«near» z hz).2) frame motion fits⟩
  intro z hz
  have close₀:‖N.row z-nominal.1‖≤δ₁:=by
    rw [←dist_eq_norm]
    exact (le_max_left (_root_.Dist.dist (N.row z) nominal.1) (_root_.Dist.dist (fderiv ℝ N.row z) nominal.2)).trans
      ((«near» z hz).1.trans (half_le_self δpos.le))
  exact (fee₀ (N.row z) close₀).2.1

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
/-- The actual stage-zero state spends the first spatial entry and the early weak-sheet
margin on one terminal room, with its original kernel chart and Haar law. -/
theorem OriginalTerminalTemplates.Anchors.first_weak_window_at_initial_entry_at_scale (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.TestedHaarFloor δ₁ 3 (r^2) physical angularScale) (value:book.WholeHaarPrice δ₁ 3 0 M₀ angularScale)
    (one:book.WholeHaarPrice δ₁ 3 1 price angularScale) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (weakSource:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) :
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
      0<η → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      (‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2 →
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
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window := by
  intro Kfast fastBill m₀ J K δread tol η b bill lowBound Λ entry H maxμ hη enough halfCap readerCap margin bought
    fieldsPaid curve μpos μcap grade a ha centers start small state low order standard highOrder lowPaid
    enoughOrder exp used i native e β σ Fn Din pair Fbar w₀ V w frame f₀ f₁ base strength₁
    moved actual field normals y hy xm hx atChart atPoint nodes old fast «near» par angle band t source
  obtain ⟨ht,N,aff,stress,metN,val,der,dom,lim,domain,forces,prices,rowCost,jetCost,motion,
    frameMove,frameEq,gain,frameCost,P,window,original,signed,fitGraph,menu,receipt⟩:=
    anchors.first_room_at_initial_entry_at_scale
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
      (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) angularScale hscale charts solve hs rangeχ marked imm rad geom rot
      hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass Kfast fastBill m₀ J K δread tol
      η b bill lowBound Λ entry H maxμ hη enough (halfCap.trans ((half_le_self δpos.le).trans δsmall))
      bought fieldsPaid curve μpos μcap grade a ha centers start small state low order standard highOrder
      lowPaid enoughOrder exp used normals y hy xm hx atChart atPoint nodes «near» par angle band
  have inBig:P.window⊆Metric.closedBall y (2*t):=by
    rw [window]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]))
  obtain ⟨W,covers⟩:=menu.reached_tested_feedback_window
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) anchors hx a charts (centers i)
    atChart atPoint solve hs rangeχ marked imm rad geom rot hd hsf hds hw rfl hy
    3 physical γ M₀ K₀ K₁ price η ρ₁ hγ hM hK hp hη.le positive (isHaar i) (compact i)
    floor value one coordinate zeroJet firstJet stress (fun z _=>congrFun metN z) weakSource start gain
    P.window P.atCenter Subset.rfl
    (fun z hz=>((frameMove z (inBig hz)).2.1).trans_lt (by norm_num))
    (fun z hz=>⟨(motion z (inBig hz)).1,(motion z (inBig hz)).2,(frameMove z (inBig hz)).1⟩) margin
    (fun z hz=>by
      have approved:= (prices z (inBig hz)).1
      refine ⟨approved.le.trans halfCap,?_⟩
      rw [←dist_eq_norm]
      exact ((le_max_left (_root_.Dist.dist (N.row z) old) (_root_.Dist.dist (fderiv ℝ N.row z) fast)).trans_lt approved).trans_le readerCap)
  exact ⟨ht,N,aff,stress,metN,val,der,dom,lim,domain,forces,prices,rowCost,jetCost,motion,
    frameMove,frameEq,gain,frameCost,P,window,original,signed,fitGraph,menu,receipt,W,
    Subset.antisymm W.subset covers⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_weak_window_at_initial_entry (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.TestedHaarFloor δ₁ 3 (r^2) physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (weakSource:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) :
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
      0<η → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      (‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2 →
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
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window :=
  anchors.first_weak_window_at_initial_entry_at_scale
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (blocks:=blocks)
    r ⟨δpos.trans_le δsmall,le_rfl⟩ charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass
    physical γ M₀ K₀ K₁ price ρ₁ hγ hM hK hp floor value one coordinate zeroJet firstJet weakSource

include hh rawSmooth in
/-- The full positive-sheet menu on a reached room. The movement test is
independent of the physical floor of its terminal frame. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_relative_window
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
    (owner:rooms.chart a=i)
    (innerY:center+(terminalWidth:ℝ) • y∈Metric.ball (atlas.chart i a) (rooms.radius a/8))
    (strength₁ upper physical U₀ V M₀ K₀ K₁ η δread:ℝ)
    (hs₁:0<strength₁) (hp:0<physical) (hU:0<U₀) (hV:0≤V) (hK:0≤K₁) (hη:0≤η)
    (unitPrice:∀ u:Vg,unitOn u → ‖u‖≤U₀)
    (positive:∀ v:Vg,v≠0→0<met v v)
    (first:book.WholeHaarFloor δ₁ strength₁ upper physical)
    (relative:book.PositiveColumnRatio δ₁ upper V) (value:book.WholeHaarPrice δ₁ upper 0 M₀)
    (bought₀:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (bought₁:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 δread K₁)
    (stress:N.stress=j₀) (metric:EqOn N.metric (fun _=>met) N.domain)
    (frame:∀ z∈P.window,‖N.frame z‖≤upper)
    (lower:∀ z∈P.window,∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖N.frame z u‖)
    (motion:∀ z∈P.window,‖N.row z-N.row y‖≤η)
    (fits:((‖met.symm.toContinuousLinearMap‖*K₁)*η)*V≤
      (2*((max 1 ‖met.toContinuousLinearMap‖)*2*U₀))⁻¹) :
    let nominal:=( originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
    (∀ z∈P.window,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁ ∧ ‖N.row z-nominal.1‖<δread) →
    ∃ W:menu.TemplateWindow anchors hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1)
      (physical/(2*((max 1 ‖met.toContinuousLinearMap‖)*2*U₀))),W.domain=P.window := by
  subst i
  let i:=rooms.chart a
  intro nominal «near»
  have registered:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  have fee₀:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth met 0 δ₁ K₀
    bought₀ terminalWidth a center y innerY
  have fee₁:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth met 1 δread K₁
    bought₁ terminalWidth a center y innerY
  have my:=metric (P.inDomain P.atCenter)
  have projection (z:Model) (hz:z∈P.window) : ‖metricKernelProjection met (N.row z)‖≤K₀ := by
    have close₀:‖N.row z-nominal.1‖≤δ₁:=by
      rw [←dist_eq_norm]
      exact (le_max_left (_root_.Dist.dist (N.row z) nominal.1) (_root_.Dist.dist (fderiv ℝ N.row z) nominal.2)).trans
        («near» z hz).1.le
    exact (fee₀ (N.row z) close₀).2.1
  let O:=Metric.ball nominal.1 δread
  have valid (C:Vg→L[ℝ]ObsOut) (hC:C∈O) := fee₁ C
    (by have hh:_root_.Dist.dist C nominal.1<δread:=hC;simpa only [dist_eq_norm] using hh.le)
  have atRow (z:Model) (hz:z∈P.window) : N.row z∈O := by
    simpa only [Metric.mem_ball,dist_eq_norm] using («near» z hz).2
  apply menu.relative_template_window anchors hx _ _ _ nominal upper _ U₀ V physical
    ((‖met.symm.toContinuousLinearMap‖*K₁)*η) hU hV hp
    (mul_nonneg (mul_nonneg (norm_nonneg _) hK) hη) unitPrice my (fun z hz=>(«near» z hz).1) frame
  · intro z hz
    have bounded:=menu.raw_bound_at anchors hx _ _ _ nominal registered upper M₀ K₀ value
      z hz stress (metric (P.inDomain hz)) («near» z hz).1.le (frame z hz) (projection z hz)
    exact bounded.trans (by linarith)
  · intro z hz
    exact normalizedMeanGraphRead_oscillation N y z P.graph P.coordinates menu.center_projection
      menu.coordinates_norm met positive my (metric (P.inDomain hz)) O Metric.isOpen_ball (convex_ball _ _)
      (fun C hC=>(valid C hC).1.1) (atRow y P.atCenter) (atRow z hz) hK hη
      (fun C hC=>(valid C hC).2) (motion z hz)
  · intro z₁ hz v null unit
    obtain ⟨j,z₀,member,physicalAt,_⟩:=menu.hits v null unit
    let l:anchors.Label i true:=(menu.index j).val
    let A:=anchors.family i true l.1
    let live:=anchors.matched l z₀ member
    let fixed:=anchors.frozen l
    let stem:=(fixed.mark,fixed.action)
    have move:_root_.Dist.dist stem (live.mark,live.action)≤δ₁:=
      (A.stem_near l.2 z₀ member).le.trans (by linarith only [δpos])
    have same:=OriginalTerminalTemplates.Address.reached_registered_pair
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) book hx a charts center hy actual
      solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth live v physicalAt
    have claim:_root_.Dist.dist (N.row z₁,fderiv ℝ N.row z₁) (live.nominalJetPair book)≤δ₁:=by
      rw [same]
      exact («near» z₁ hz).1.le
    have fitsStress:‖v-live.mark.2‖≤r:=by
      obtain ⟨_,old,_,_,stampEq,price⟩:=physicalAt
      simpa only [live,stampEq] using price.le
    refine ⟨j,?_⟩
    rw [menu.joint_column anchors hx _ _ _ j z₁ hz stress (metric (P.inDomain hz))]
    exact ⟨by
      simpa using first i true live stem move (N.row z₁) (fderiv ℝ N.row z₁) claim
        (N.frame z₁) (frame z₁ hz) (lower z₁ hz) v fitsStress,
      relative i live stem move (N.row z₁) (fderiv ℝ N.row z₁) claim (N.onto z₁ (P.inDomain hz))
        (N.frame z₁) (frame z₁ hz) v fitsStress⟩
  · exact fits

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- Against the actual joint entry threshold, the licensed raw template covers the full first room. -/
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_window_of_source_with_orders (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (flight:Bool:=true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (sourceFloor:(if sampleAll then False else book.WholeHaarFloor δ₁ strength 3 physical) ∨
      ((∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
        MaterialAngularScales sampleAll r (fun amp=>book.TestedHaarFloor δ₁ 3 (r^2) physical amp))) (value:MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 0 M₀ amp))
    (one:MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 1 price amp)) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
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
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window := by
  let change:=(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)
  have nonneg:0≤change:=mul_nonneg (mul_nonneg (norm_nonneg _) hK) (add_nonneg hp hM)
  let osc:=(γ/4)/(1+change)
  have den:0<1+change:=by linarith only [nonneg]
  have oscPos:0<osc:=div_pos (by linarith only [hγ]) den
  have fits:change*osc<γ/2:=by
    calc change*osc≤(1+change)*osc:=mul_le_mul_of_nonneg_right (by linarith) oscPos.le
         _=γ/4:=by dsimp only [osc];field_simp [ne_of_gt den]
         _<γ/2:=by linarith only [hγ]
  obtain ⟨Kfast,kp,go⟩:=anchors.first_gaussian_flight_room_with_orders (sampleAll:=sampleAll) (grades:=grades) (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass
  refine ⟨osc,oscPos,fits,Kfast,kp,?_⟩
  intro stage m₁ K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨entry,he,purchase⟩:=go stage m₁ K δread tol η b hη hb enough
    (hhalf.trans ((half_le_self δpos.le).trans δsmall)) bought
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard highOrder exp budget i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast «near» par angle band
  apply MaterialAngularScales.prove (δpos.trans_le δsmall)
  intro angularScale fitsAngle fixed
  intro t source
  obtain ⟨ht,N,aff,stress,metN,val,der,dom,lim,domain,forces,prices,rowCost,jetCost,motion,
    frameMove,frameCost,P,window,original,signed,fitGraph,menu,receipt⟩:=
    MaterialAngularScales.take (purchase a ha centers start small state low standard highOrder exp budget columns normals y hy
      xm hx atChart atPoint nodes «near» par angle band) angularScale fitsAngle fixed
  have inBig:P.window⊆Metric.closedBall y (2*t):=by
    rw [window]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]))
  have atN:=P.inDomain P.atCenter
  have facts:=highOrder.native_source small
  obtain ⟨_,_,gain⟩:=reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (doors:=doors) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=j₀) a centers start Fbar facts.1 facts.2.1 small y normals hy σ N atN aff
  have margin:(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2:=
    (mul_le_mul_of_nonneg_left ηle nonneg).trans_lt fits
  have frameCap (z:Model) (hz:z∈P.window):‖N.frame z‖<3:=
    ((frameMove z (inBig hz)).2.1).trans_lt (by norm_num)
  have moving (z:Model) (hz:z∈P.window):‖N.row z-N.row y‖≤η ∧
      ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η ∧ ‖N.frame z-N.frame y‖≤η:=
    ⟨(motion z (inBig hz)).1,(motion z (inBig hz)).2,(frameMove z (inBig hz)).1⟩
  have nearAll (z:Model) (hz:z∈P.window):
      _root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)≤δ₁/2 ∧ ‖N.row z-old‖<ρ₁:=by
    have approved:= (prices z (inBig hz)).1
    refine ⟨approved.le.trans hhalf,?_⟩
    rw [←dist_eq_norm]
    exact ((le_max_left (_root_.Dist.dist (N.row z) old) (_root_.Dist.dist (fderiv ℝ N.row z) fast)).trans_lt approved).trans_le hread
  have supplied:∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),P.window⊆W.domain:=by
    rcases sourceFloor with held | ⟨weak,tested⟩
    · cases sampleAll with
      | true => exact False.elim held
      | false =>
        have eq:=fixed rfl
        subst angularScale
        exact menu.reached_feedback_window
          (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
          (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) anchors hx a charts (centers i)
          atChart atPoint solve hs rangeχ marked imm rad geom rot hd hsf hds hw rfl hy
          strength 3 physical γ M₀ K₀ K₁ price η ρ₁ hγ hM hK hp hη.le positive (isHaar i) (compact i)
          held value one coordinate zeroJet firstJet stress (fun z _=>congrFun metN z) (fun v=>(gain v).1)
          P.window P.atCenter Subset.rfl frameCap moving margin nearAll
    · exact menu.reached_tested_feedback_window
        (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
        (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
        (terminalWidth:=terminalWidth) anchors hx a charts (centers i)
        atChart atPoint solve hs rangeχ marked imm rad geom rot hd hsf hds hw rfl hy
        3 physical γ M₀ K₀ K₁ price η ρ₁ hγ hM hK hp hη.le positive (isHaar i) (compact i)
        (MaterialAngularScales.take (tested) angularScale fitsAngle fixed) (MaterialAngularScales.take (value) angularScale fitsAngle fixed) (MaterialAngularScales.take (one) angularScale fitsAngle fixed) coordinate zeroJet firstJet stress (fun z _=>congrFun metN z) weak start (fun v=>(gain v).2)
        P.window P.atCenter Subset.rfl frameCap moving margin nearAll
  obtain ⟨W,covers⟩:=supplied
  exact ⟨ht,N,aff,stress,metN,val,der,dom,lim,domain,forces,prices,rowCost,jetCost,motion,frameMove,
    frameCost,P,window,original,signed,fitGraph,menu,receipt,W,Subset.antisymm W.subset covers⟩

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_window_of_source (flight:Bool:=true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (sourceFloor:book.WholeHaarFloor δ₁ strength 3 physical ∨
      ((∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
        book.TestedHaarFloor δ₁ 3 (r^2) physical)) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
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
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window :=
  anchors.first_gaussian_flight_window_of_source_with_orders (grades:=PaidMaterialGrades.blockGrades n) (flight:=flight) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass
    physical γ M₀ K₀ K₁ price ρ₁ hγ hM hK hp sourceFloor value one coordinate zeroJet firstJet

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_window (flight:Bool:=true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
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
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window := by
  exact anchors.first_gaussian_flight_window_of_source (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp (Or.inl floor) value one coordinate zeroJet firstJet

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_feedback_window (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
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
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window := by
  exact anchors.first_gaussian_flight_window (flight:=false)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet

/-- Packages an estimate with the tensor estimate transported by the same room.
The ordinary statement is recovered by choosing the first projection. -/
def MaterialEstimateWithRows (keepRows : Bool) (estimate rows : Prop) : Prop :=
  if keepRows then estimate ∧ rows else estimate

theorem MaterialEstimateWithRows.of_pair {estimate rows : Prop} (keepRows : Bool)
    (h : estimate) (price : rows) : MaterialEstimateWithRows keepRows estimate rows := by
  cases keepRows
  · exact h
  · exact ⟨h, price⟩

/-- The weighted inverse and the three spatial fields refer to this same normal chart on
the whole purchased window. The observation length is free up to twice its radius. -/
def PurchasedNormalRowBounds {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Vg qFrame F e σ) (metric : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (J : ℕ) (room : Set Model) (t rowCost inverseCost : ℝ) : Prop :=
  (∀ z ∈ room, FullMetricRowJetPrice metric (J+513) inverseCost (N.row z)) ∧
    ∀ (v : {s : ℝ // 0 < s}), (v : ℝ) ≤ 2*t → ∀ Z ⊆ room,
      WeightedJetBound J v Z N.row rowCost ∧
      WeightedJetBound J v Z (fderiv ℝ N.row) rowCost ∧ WeightedJetBound J v Z N.frame 2

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- A separate order for the actual first normal row, its derivative and the
frame. The original order only supplies the centre and a first inverse. -/
theorem FundedPolarChartCover.integral_first_normal_prices
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low R K limit η b:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low) (hr:0≤R) (hk:0≤K)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ entry>0, entry≤1 ∧ ∀ H:ℝ,0≤H → ∃ maxμ>0,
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
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→ObsOut→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n 0) (z₀:ℝ), sampledFeedbackBand true par z₀ →
      let t:=b*Real.sqrt (state.amplitude^z₀)
      ∀ (metric:Vg≃L[ℝ]StrongDual ℝ Vg) (base:ℕ) (Z:Set Model),
      Z=Metric.ball y t → PurchasedNormalRowBounds N metric base Z t R K →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ) ≤ 2*t → ∀ T ⊆ Z,
      WeightedJetBound J v T N.row (R+η) ∧
      WeightedJetBound J v T (fderiv ℝ N.row) (R+η) ∧ WeightedJetBound J v T N.frame 2 := by
  obtain ⟨r₁,_,r₂,_,f₁,_,f₂,_,Λ,_,entry,ep,eu,_,flight,prices⟩ :=
    rooms.initial_affine_flight_purchase (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L₀ a₀ bill low 1 R R K limit η b hα hb hl zero_le_one hr hr hk limitPos etaPos bPos
  refine ⟨entry,ep,eu,?_⟩
  intro H hH
  obtain ⟨maxμ,hμ,band⟩ := InitialAffineFlightPrices.on_integral_band (rooms:=rooms) (g:=g)
    (j₀:=j₀) (qFrame:=qFrame) m₀ J ord L₀ a₀ bill low 1 R R K limit η b r₁ r₂ f₁ f₂ Λ entry
    prices flight limitPos etaPos H hH
  refine ⟨maxμ,hμ,?_⟩
  intro blocks aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point f₀
    y inner curvature N affine par z₀ sampled t metric base Z window paid v fit T sub
  obtain ⟨actual,aff,eq,upper⟩ := affine
  have positive : 0 < t := mul_pos bPos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _))
  have atY : y ∈ Z := by rw [window]; exact Metric.mem_ball_self positive
  have inv : FullMetricRowJetPrice metric 1 K (N.row y) := by
    have old := paid.1 y atY
    exact ⟨old.1,old.2.1,old.2.2.1,fun k hk => old.2.2.2 k (by omega)⟩
  obtain ⟨r₀,d₀,_⟩ := paid.2 v fit Z Subset.rfl
  have row : ‖N.row y‖ ≤ R := by simpa using r₀.2 0 (Nat.zero_le _) y atY
  have derivative : ‖fderiv ℝ N.row y‖ ≤ R := by simpa using d₀.2 0 (Nat.zero_le _) y atY
  obtain ⟨hd,_,_,_,_,_,_,rows,jets,frames⟩ :=
    band blocks aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
      source lowPaid standard exponent used a ha y inner curvature actual N (eq ▸ upper) upper
      aff metric inv row derivative par z₀ sampled
  have inside : T ⊆ Metric.closedBall y (2*t) :=
    sub.trans (by
      rw [window]
      exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [positive])))
  have cut {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f:Model → V} {B C:ℝ}
      (h:WeightedJetBound J ⟨2*t,hd⟩ (Metric.closedBall y (2*t)) f B) (le:B≤C) :
      WeightedJetBound J v T f C := by
    refine ⟨h.1.trans le,?_⟩
    intro k hk x hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le fit k)
      (norm_nonneg _)).trans ((h.2 k hk x (inside hx)).trans le)
  exact ⟨cut rows (add_le_add le_rfl (min_le_left _ _)),
    cut jets (add_le_add le_rfl (min_le_left _ _)),
    cut frames (by linarith only [min_le_left (1:ℝ) η])⟩

#print axioms FundedPolarChartCover.integral_first_normal_prices

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
set_option maxHeartbeats 10000000 in
theorem FundedPolarChartCover.integral_stage_normal_prices
    (stage J:ℕ) (ord:1≤J) (L₀ a₀ μ R K limit η b:ℝ)
    (hα:0<a₀)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ entry>0, entry≤1 ∧
    ∀ (blocks:PhysicalTransferBlocks atlas) (aux:ℕ→TransferBlock) (order:ℕ),
    max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1),
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck stage order state →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) stage state →
    (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block stage).ε
    let u:=β*state.amplitude^(blockExponent stage/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→ObsOut→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n stage) (z₀:ℝ), sampledFeedbackBand true par z₀ →
      let t:=b*Real.sqrt (state.amplitude^z₀)
      ∀ (metric:Vg≃L[ℝ]StrongDual ℝ Vg) (base:ℕ) (Z:Set Model),
      Z=Metric.ball y t → PurchasedNormalRowBounds N metric base Z t R K →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ) ≤ 2*t → ∀ T ⊆ Z,
      WeightedJetBound J v T N.row (R+η) ∧
      WeightedJetBound J v T (fderiv ℝ N.row) (R+η) ∧ WeightedJetBound J v T N.frame 2 := by
  obtain ⟨r₁,_,r₂,_,f₁,hf₁,f₂,hf₂,Λ,_,pay⟩ :=
    integral_affine_row_frame_prices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      (J+513) μ a₀ L₀ 1 (max R 0) (max K 0) hα zero_le_one (le_max_right _ _) (le_max_right _ _)
  obtain ⟨entry,ep,eu,flight⟩ := rooms.integral_gaussian_flight_threshold (g:=g)
    stage J r₁ r₂ f₁ f₂ K limit η b hf₁.le hf₂.le limitPos etaPos bPos
  refine ⟨entry,ep,eu,?_⟩
  intro blocks aux order enough centers width small F smoothF state lowCheck
    source standard exponent used β u native σ current demand pair Fbar a ha i e point
    y inner N affine par z₀ sampled t metric base Z window paid v fit T sub
  obtain ⟨actual,aff,eq,upper⟩ := affine
  have positive : 0 < t := mul_pos bPos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _))
  have atY : y ∈ Z := by rw [window]; exact Metric.mem_ball_self positive
  have inv : FullMetricRowJetPrice metric 1 (max K 0) (N.row y) := by
    have old := paid.1 y atY
    exact ⟨old.1,old.2.1,old.2.2.1.trans (le_max_left _ _),fun k hk => (old.2.2.2 k (by omega)).trans (le_max_left _ _)⟩
  obtain ⟨r₀,d₀,_⟩ := paid.2 v fit Z Subset.rfl
  have row : ‖N.row y‖ ≤ R := by simpa using r₀.2 0 (Nat.zero_le _) y atY
  have derivative : ‖fderiv ℝ N.row y‖ ≤ R := by simpa using d₀.2 0 (Nat.zero_le _) y atY
  obtain ⟨βpos,βone,upos,uβ,_,_,_,_,moments,_⟩:=
    native_flight_interpolation_window standard exponent par z₀ sampled.floor
  obtain ⟨_,four,betaAtlas,test⟩:=flight blocks centers width small F μ state standard exponent used
  obtain ⟨tpos,du,_,rowCost,_,frameCost,charts⟩:=test par z₀ sampled
  have hd:0<2*t:=mul_pos (by norm_num : 0<(2:ℝ)) tpos
  obtain ⟨collar,obs⟩:=charts a ha y inner
  let O:=Metric.ball y (4*u)
  have target:O⊆atlas.observationSet centers width i∩e.target:=Metric.ball_subset_closedBall.trans obs
  have atO:y∈O:=Metric.mem_ball_self (by linarith only [upos])
  have box:O⊆Metric.closedBall y β:=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  obtain ⟨l,lowFee,highFee,_,frameFee⟩:=pay (materialObservationBlocks blocks.block aux) stage order enough centers width small
    g F state lowCheck source βpos βone i O O Metric.isOpen_ball Subset.rfl
    (convex_ball y (4*u)) target
    y atO box actual (eq ▸ upper) N aff metric inv (derivative.trans (le_max_left _ _))
  obtain ⟨smooth,imm⟩:=physical_chart_immersion Fbar (source.native_source small).1
    (source.native_source small).2.1 e (native.maximal i)
  have rowSmooth:ContDiffOn ℝ ∞ N.row O:=
    (AffineMeasuredShapeChart.row_smooth_of_immersion j₀ Fbar e σ y actual N aff smooth imm).mono
      (fun z hz=>(target hz).2)
  have frameSmooth:ContDiffOn ℝ ∞ N.frame O:=
    (AffineMeasuredShapeChart.frame_smooth_of_immersion j₀ Fbar e σ y actual N aff smooth imm).mono
      (fun z hz=>(target hz).2)
  let motion:=min η (min limit ((1/8)/(1+|K|)))
  have positiveMotion:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  obtain ⟨_,_,_,rows,jets,frames⟩ :=
    first_flight_spatial_fields N.row N.frame y J ord ⟨β,βpos⟩ ⟨u,upos⟩ ⟨2*t,hd⟩
      du uβ moments r₁ r₂ f₂ R R motion (min 1 η) positiveMotion (lt_min zero_lt_one etaPos)
      rowSmooth frameSmooth lowFee ⟨highFee.1,fun k hk=>highFee.2 k (by omega)⟩
      ⟨frameFee.1,fun k hk=>frameFee.2 k (by omega)⟩ row derivative upper rowCost frameCost
  have inside : T ⊆ Metric.closedBall y (2*t) :=
    sub.trans (by
      rw [window]
      exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [positive])))
  have cut {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f:Model → V} {B C:ℝ}
      (h:WeightedJetBound J ⟨2*t,hd⟩ (Metric.closedBall y (2*t)) f B) (le:B≤C) :
      WeightedJetBound J v T f C := by
    refine ⟨h.1.trans le,?_⟩
    intro k hk x hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le fit k)
      (norm_nonneg _)).trans ((h.2 k hk x (inside hx)).trans le)
  exact ⟨cut rows (add_le_add le_rfl (min_le_left _ _)),
    cut jets (add_le_add le_rfl (min_le_left _ _)),
    cut frames (by linarith only [min_le_left (1:ℝ) η])⟩

#print axioms FundedPolarChartCover.integral_stage_normal_prices

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
