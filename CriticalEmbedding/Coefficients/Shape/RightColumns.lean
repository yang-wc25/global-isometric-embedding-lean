import CriticalEmbedding.Coefficients.Shape.HaarColumns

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

section RecoverRightColumns
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  GlobalEmbedding.Upgrade

private theorem right_from_diagonal {ξ b c:StrongDual ℝ Model} (nz:ξ≠0)
    (diag:∀ u,ξ u*b u=ξ u*c u) : b=c := by
  obtain ⟨u,hu⟩:∃ u,ξ u≠0:=by
    by_contra! h
    apply nz
    apply ContinuousLinearMap.ext
    exact h
  have first:=mul_left_cancel₀ hu (diag u)
  apply ContinuousLinearMap.ext
  intro v
  by_cases hv:ξ v=0
  · have h:=diag (u+v)
    simp only [map_add,hv,add_zero,first] at h
    exact add_left_cancel (mul_left_cancel₀ hu h)
  exact mul_left_cancel₀ hv (diag v)

private theorem ground_diagonal {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {z:Model}
    (hz:z∈N.domain) {ξ b:StrongDual ℝ Model}
    (null:mixedStressPencil N.stress (N.row z) ξ b=0) (u:Model) :
    let q:=N.stress.symm (symmetricSquareProduct Model u u)
    let coeff:=metricRowCoefficient (N.metric z) (N.row z) (mixedStressCovector N.stress ξ b)
    coeff (N.row z q)=ξ u*b u := by
  intro q coeff
  have recovered:=N.groundVector_recovered hz ξ b
    ((mem_normedMixedStressPencil_ker_iff _ _ _ _).mpr
      ((mem_mixedStressPencil_ker_iff _ _ _ _).mp null))
  refine (DFunLike.congr_fun recovered q).trans ?_
  dsimp only [q]
  rw [mixedStressCovector_apply,N.stress.apply_symm_apply,contractionKernelCovectorEval_apply,
    contractionKernelQuotientMap_product]
  simp only [map_smul,map_add,smul_eq_mul] <;> ring!

theorem physical_ground_right_unique {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {z:Model} (hz:z∈N.domain) {ξ b c:StrongDual ℝ Model} (nz:ξ≠0)
    (hb:mixedStressPencil N.stress (N.row z) ξ b=0)
    (hc:mixedStressPencil N.stress (N.row z) ξ c=0)
    (eq:N.groundVector z ξ b=N.groundVector z ξ c) : b=c := by
  unfold NormalMeanChart.groundVector at eq
  have same:=physical_mean_frame_injective (N:=N) (hy:=hz) eq
  have coeff:metricRowCoefficient (N.metric z) (N.row z) (mixedStressCovector N.stress ξ b)=
      metricRowCoefficient (N.metric z) (N.row z) (mixedStressCovector N.stress ξ c):=
    (InnerProductSpace.toDual ℝ (CriticalEmbedding.E qFrame)).symm.injective same
  apply right_from_diagonal nz
  intro u
  exact (ground_diagonal hz hb u).symm.trans
    ((congrArg (fun f:StrongDual ℝ (CriticalEmbedding.E qFrame)=>
      f (N.row z (N.stress.symm (symmetricSquareProduct Model u u)))) coeff).trans (ground_diagonal hz hc u))

/-- At the actual sampling radius the two columns are bounded uniformly
in the material center, and the chart frequency is nonzero. -/
def MaterialHaarRoom.RightPrice (K:ℝ) : Prop :=
  ∀ z∈P.window,∀ j:Fin P.count,∀ θ:body (P.sheet j) (P.arity j),
    let s:=P.original j
    let p:=(z,s.offset z+P.samplingRadius • θ.val)
    s.frequency p≠0 ∧ max ‖s.angular.right p 0‖ ‖s.angular.right p 1‖≤K

end RecoverRightColumns

set_option maxHeartbeats 9000000 in
/-- A radial reading fixes the right columns as well. The old and new
normal charts can have different frames. Their ambient Hessian pairing
is unchanged because they read the same reference map. -/
theorem MaterialHaarRoom.RadialGaussianReadings.right_price
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels)
    (window:P'.window=P.window) (radius:P'.samplingRadius=P.samplingRadius)
    {r K:ℝ} (within:P.samplingRadius≤r) (paid:P.RightPrice K) :
    P'.RightPrice ((1+r)^n*K) := by
  intro z hz label
  obtain ⟨l,rfl⟩:=labels.surjective label
  intro θ fresh q
  obtain ⟨change,bodyMap,formula⟩:=same.gaussian l
  let read:=nativeRadialSourceSplit (P.arity l) (change.symm θ.val)
  let old:(body (P.sheet l) (P.arity l)):=⟨read.1,(bodyMap θ).1⟩
  let s:=P.samplingRadius
  let α:=1+s/2+s*read.2
  have rad : -(1/2:ℝ)≤read.2 ∧ read.2≤1/2 := (bodyMap θ).2
  have lo:=mul_le_mul_of_nonneg_left rad.1 P.radius_pos.le
  have hi:=mul_le_mul_of_nonneg_left rad.2 P.radius_pos.le
  have range:α∈Icc 1 (1+r) := by
    refine ⟨?_,?_⟩ <;> dsimp only [α,s] <;> linarith only [lo,hi,within]
  have pos:0<α:=zero_lt_one.trans_le range.1
  let prior:=P.original l
  let p:=(z,prior.offset z+s • old.val)
  have inOld:z∈P.window:=by rwa [←window]
  have hit:=prior.inside z inOld old
  have hit':=fresh.inside z hz θ
  obtain ⟨nz,bound⟩:=paid z inOld l old
  let tuple:=prior.gaussianParameters z (s • old.val)
  have eq:fresh.gaussianParameters z (P'.samplingRadius • θ.val)=radialGaussianParameters n α tuple:=by
    rw [radius]
    have gate:0<1+s/2+(nativeRadialSourceSplit (P.arity l) (change.symm (s • θ.val))).2:=by
      simpa [α,read,map_smul,smul_eq_mul] using pos
    simpa only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using formula z (s • θ.val) gate
  have freq:fresh.frequency q=α • prior.frequency p:=congrArg (fun v:RadialGaussianTuple n=>v.1) eq
  let g:=radialGroundGain n α
  have gp:0<g:=radialGroundGain_pos n pos
  have hp:0≤g/α:=div_nonneg gp.le pos.le
  have coefficient:g/α≤(1+r)^n:=by
    have root {x:ℝ} (hx:1≤x):Real.sqrt x≤x:=by
      nlinarith only [Real.sq_sqrt (zero_le_one.trans hx),hx,sq_nonneg (Real.sqrt x-1)]
    have step:1≤α^n:=one_le_pow₀ range.1 n
    have one:1≤Real.sqrt (α^n):=by simpa using Real.sqrt_le_sqrt step
    apply (div_le_self gp.le range.1).trans
    exact (div_le_self (Real.sqrt_nonneg (Real.sqrt (α^n))) range.1).trans
      (((root one).trans (root step)).trans (pow_le_pow_left₀ pos.le range.2 n))
  have price (k:Fin 2):‖fresh.angular.right q k‖≤(1+r)^n*K:=by
    have vectors:fresh.angular.realGround k q=g • prior.angular.realGround k p:=by
      fin_cases k
      · exact congrArg (fun v:RadialGaussianTuple n=>v.2.2.2.1) eq
      · exact congrArg (fun v:RadialGaussianTuple n=>v.2.2.2.2) eq
    have unique:fresh.angular.right q k=(g/α) • prior.angular.right p k:=by
      apply right_from_diagonal (ξ:=prior.frequency p) nz
      intro u
      have a:=fresh.angular.realGround_hessian_pairing k hit' u u
      have b:=prior.angular.realGround_hessian_pairing k hit u u
      change scaleₙ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ (Fₙ ∘ (eₙ.symm : Model → M))) z u u)
        (fresh.angular.realGround k q) =
        (1/2:ℝ)*(fresh.frequency q u*fresh.angular.right q k u+fresh.frequency q u*fresh.angular.right q k u) at a
      rw [vectors,freq,real_inner_smul_right,ContinuousLinearMap.smul_apply,smul_eq_mul] at a
      change scaleₙ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ (Fₙ ∘ (eₙ.symm : Model → M))) z u u)
        (prior.angular.realGround k p) =
        (1/2:ℝ)*(prior.frequency p u*prior.angular.right p k u+prior.frequency p u*prior.angular.right p k u) at b
      rw [ContinuousLinearMap.smul_apply,smul_eq_mul]
      apply mul_left_cancel₀ pos.ne'
      calc
        _ = g*(prior.frequency p u*prior.angular.right p k u) := by
          rw [mul_left_comm _ g,b] at a
          linarith only [a]
        _ = _ := by field_simp <;> ring
    have upper:‖prior.angular.right p k‖≤K:=by
      fin_cases k
      · exact (le_max_left _ _).trans bound
      · exact (le_max_right _ _).trans bound
    rw [unique,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    exact mul_le_mul coefficient upper (norm_nonneg _) (hp.trans coefficient)
  exact ⟨fun h=>(smul_ne_zero pos.ne' nz) (freq.symm.trans h),max_le (price 0) (price 1)⟩

#print axioms MaterialHaarRoom.RadialGaussianReadings.right_price

/-- All material parameters and the observation move together.
The first compact buffer extends the offset. The second is chosen in the
preimage of the genuine angular guard under that extended lift. Its plateau
contains the entire product of the original two compact sets. -/
theorem MaterialHaarRoom.joint_polynomial_mark
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    (j : Fin P.count) (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (Kθ : Set Θ) (compactθ : IsCompact Kθ)
    (projects : ∀ t∈Kθ,project t∈body (P.sheet j) (P.arity j))
    (K : Set Model) (compact : IsCompact K) (sub : K⊆P.window) :
    let actual := fun p : Θ×(ℝ×Model) => P.sheetPolynomial j 1
      (p.2.2,(P.original j).offset p.2.2 + P.samplingRadius • project p.1) p.2.1
    ∃ raw : (Θ×(ℝ×Model))→PolynomialMark (Fin 1) n (criticalDim n),
      PolynomialMarkSmooth raw ∧
      (∀ θ∈Kθ,∀ z∈K,∀ d : ℝ,raw =ᶠ[𝓝 (θ,(d,z))] actual) ∧
      ∀ θ∈Kθ,∀ z∈K,∀ d : ℝ,∀ v : Model,v≠0→0<(raw (θ,(d,z))).damping v v := by
  intro actual
  let sheet := P.original j
  obtain ⟨first⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    K P.window compact P.openWindow sub
  let off := first.extend sheet.offset
  have smOff : ContDiff ℝ ∞ off := first.extend_smooth P.openWindow _ sheet.offsetSmooth
  let lift := fun p : Θ×Model => (p.2,off p.2 + P.samplingRadius • project p.1)
  have smLift : ContDiff ℝ ∞ lift :=
    contDiff_snd.prodMk ((smOff.comp contDiff_snd).add
      (contDiff_const.smul (project.contDiff.comp contDiff_fst)))
  let guard := lift ⁻¹' sheet.angular.guard
  have op : IsOpen guard := sheet.angular.isOpen_guard.preimage smLift.continuous
  have represents (θ : Θ) (ht : θ∈Kθ) (z : Model) (hz : z∈K) :
      lift (θ,z)=(z,sheet.offset z+P.samplingRadius • project θ) := by
    change (_,first.extend sheet.offset z + _)=_
    rw [(first.extend_germ sheet.offset (first.includes hz)).self_of_nhds]
  have includeBody : Kθ ×ˢ K ⊆ guard := by
    rintro ⟨θ,z⟩ ⟨ht,hz⟩
    change lift (θ,z)∈sheet.angular.guard
    rw [represents θ ht z hz]
    exact sheet.inside z (sub hz) ⟨project θ,projects θ ht⟩
  obtain ⟨joint⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (Kθ ×ˢ K) guard (compactθ.prod compact) op includeBody
  let key := fun p : Θ×(ℝ×Model) => (p.1,p.2.2)
  have smKey : ContDiff ℝ ∞ key := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  let raw := fun p : Θ×(ℝ×Model) =>
    P.sheetPolynomial j (joint.cutoff (key p)) (lift (key p)) p.2.1
  have charge {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (f : (Model×NativeMarkSource 96 (P.arity j))→B) (sf : ContDiffOn ℝ ∞ f sheet.angular.guard) :
      ContDiff ℝ ∞ (fun p : Θ×(ℝ×Model) => joint.cutoff (key p) • f (lift (key p))) :=
    (joint.extend_smooth op (fun w=>f (lift w)) (sf.comp smLift.contDiffOn (fun _ h=>h))).comp smKey
  have reg : PolynomialMarkSmooth raw := by
    let coord := EuclideanSpace.equiv (Fin n) ℝ
    exact ⟨contDiff_fst.comp contDiff_snd,contDiff_const,charge _ sheet.angular.face,
      charge _ (sheet.angular.hessianForm_smooth coord Complex.imCLM),
      charge _ (sheet.angular.hessianForm_smooth coord Complex.reCLM),
      fun _=>charge _ (sheet.angular.realGround_smooth 0),fun _=>charge _ (sheet.angular.realGround_smooth 1)⟩
  have equal (θ : Θ) (ht : θ∈Kθ) (z : Model) (hz : z∈K) (d : ℝ) :
      raw =ᶠ[𝓝 (θ,(d,z))] actual := by
    have hit : key (θ,(d,z))∈joint.body := joint.includes ⟨ht,hz⟩
    have inJoint := smKey.continuous.continuousAt.preimage_mem_nhds (joint.openBody.mem_nhds hit)
    have inFirst : ∀ᶠ p : Θ×(ℝ×Model) in 𝓝 (θ,(d,z)),p.2.2∈first.body :=
      ((continuous_snd.comp continuous_snd).continuousAt).preimage_mem_nhds
        (first.openBody.mem_nhds (first.includes hz))
    filter_upwards [inJoint,inFirst] with p hj hf
    change P.sheetPolynomial j (joint.cutoff (key p))
      (p.2.2,first.extend sheet.offset p.2.2+P.samplingRadius • project p.1) p.2.1=_
    rw [joint.plateau hj,(first.extend_germ sheet.offset hf).self_of_nhds]
  refine ⟨raw,reg,equal,?_⟩
  intro θ ht z hz d v hv
  rw [(equal θ ht z hz d).self_of_nhds]
  have damp := sheet.angular.damping_definite (EuclideanSpace.equiv (Fin n) ℝ)
    (sheet.inside z (sub hz) ⟨project θ,projects θ ht⟩) v hv
  simpa only [actual,MaterialHaarRoom.sheetPolynomial,sheet,one_smul] using damp

/-- Read the singleton ground coefficient at each name of a menu.
The equality with the actual plan mark is checked before this array is
used to build any spatial coefficient. -/
def repeatGroundCoefficient {m s : ℕ} (q : ℕ) (g : PolynomialMark (Fin 1) m s) :
    PolynomialMark (Fin q) m s :=
  ⟨g.width,g.weight,g.frequency,g.damping,g.chirp,fun _=>g.realCoeff 0,fun _=>g.imagCoeff 0⟩

/-- The physical product of the original angular bodies is kept for
every label and every derivative order. Its named coefficients may be
any of the copies made by the selected plan. -/
def MaterialHaarRoom.JointCoefficientPrice (J:ℕ) (v:{t:ℝ // 0<t}) (Z:Set Model) (fee:ℝ) : Prop :=
  let Θ:=(j:Fin P.count)→NativeMarkSource 96 (P.arity j)
  let K:Set Θ:=Set.univ.pi (fun j=>body (P.sheet j) (P.arity j))
  ∀ (j:Fin P.count) (count:ℕ) (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n)),
    (∀ θ∈K,∀ z∈Z,∀ d:ℝ,coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • p.1 j) p.2.1)) →
    ∀ l:Fin count,WeightedJetBound J v {p:Θ×(ℝ×Model)|p.1∈K ∧ p.2.2∈Z}
      (fun p=>let mark:=coefficient p
        (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))) fee

private def nativeRoomGaussianTuple {H:Type*} {y:Model}
    {μ:H→∀k,Measure (NativeMarkSource 96 k)} {body:H→∀k,Set (NativeMarkSource 96 k)}
    {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} (P:MaterialHaarRoom μ body N y) (j:Fin P.count)
    (p:((l:Fin P.count)→NativeMarkSource 96 (P.arity l))×(ℝ×Model)) : RadialGaussianTuple n :=
  (P.original j).gaussianParameters p.2.2 (P.samplingRadius • p.1 j)

private theorem MaterialHaarRoom.joint_tuple_domain (j:Fin P.count) :
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let K:Set Θ:=univ.pi (fun l=>body (P.sheet l) (P.arity l))
    ∃U:Set (Θ×(ℝ×Model)),IsOpen U ∧
      (∀p:Θ×(ℝ×Model),p.1∈K→p.2.2∈P.window→p∈U) ∧ ContDiffOn ℝ ∞ (nativeRoomGaussianTuple P j) U := by
  intro Θ K
  let sheet:=P.original j
  let z:=fun w:Θ×(ℝ×Model)=>w.2.2
  let start:=z ⁻¹' P.window
  let atMark:=fun w:Θ×(ℝ×Model)=>(z w,sheet.offset (z w)+P.samplingRadius • w.1 j)
  let σ:=EuclideanSpace.equiv (Fin n) ℝ
  have sz:ContDiff ℝ ∞ z:=contDiff_snd.comp contDiff_snd
  have sm:ContDiffOn ℝ ∞ atMark start:=sz.contDiffOn.prodMk
    ((sheet.offsetSmooth.comp sz.contDiffOn (fun _ h=>h)).add
      (((ContinuousLinearMap.proj j : Θ→L[ℝ]NativeMarkSource 96 (P.arity j)).contDiff.comp
        contDiff_fst).contDiffOn.const_smul P.samplingRadius))
  let U := start∩atMark ⁻¹' sheet.angular.guard
  have op:=sm.continuousOn.isOpen_inter_preimage (P.openWindow.preimage sz.continuous) sheet.angular.isOpen_guard
  refine ⟨U,op,fun w h hw=>⟨hw,sheet.inside _ hw ⟨w.1 j,h j (mem_univ j)⟩⟩,?_⟩
  have sm' := sm.mono (inter_subset_left : U⊆start)
  have maps : MapsTo atMark U sheet.angular.guard := fun _ h=>h.2
  exact (sheet.angular.face.comp sm' maps).prodMk
    (((sheet.angular.hessianForm_smooth σ Complex.imCLM).comp sm' maps).prodMk
      (((sheet.angular.hessianForm_smooth σ Complex.reCLM).comp sm' maps).prodMk
        (((sheet.angular.realGround_smooth 0).comp sm' maps).prodMk
          ((sheet.angular.realGround_smooth 1).comp sm' maps))))

private theorem MaterialHaarRoom.joint_tuple_price {J:ℕ} {v:{t:ℝ//0<t}} {Z:Set Model} {cost:ℝ}
    (paid:P.JointCoefficientPrice J v Z cost) (j:Fin P.count) :
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    WeightedJetBound J v {p:Θ×(ℝ×Model) | p.1∈univ.pi (fun l=>body (P.sheet l) (P.arity l)) ∧ p.2.2∈Z}
      (nativeRoomGaussianTuple P j) cost := by
  intro Θ
  let f:=fun p:Θ×(ℝ×Model)=>repeatGroundCoefficient 1
    (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • p.1 j) p.2.1)
  have pay:=paid j 1 f (fun _ _ _ _ _=>Filter.EventuallyEq.rfl) 0
  have eq:(fun p:Θ×(ℝ×Model)=>let mark:=f p
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0)))))=nativeRoomGaussianTuple P j :=
    funext fun p=>P.sheetPolynomial_parameters j p.2.2 (P.samplingRadius • p.1 j) p.2.1
  rwa [eq] at pay

/-- Apply the actual radial dilation to the full room's mixed
angular, width, and material derivatives. The outer nonlinear Gaussian
price is chosen at the original booked radius and zeroth tuple value;
it is independent of all later labels, rooms, and amplitudes. -/
theorem radial_gaussian_joint_price_before_rooms (n J:ℕ) (radius zeroCost:ℝ) :
    ∃outer>0,∀α∈Icc 1 (1+radius),∀q:RadialGaussianTuple n,‖q‖≤zeroCost→∀m≤J,
      ‖iteratedFDeriv ℝ m (fun x:ℝ×RadialGaussianTuple n=>radialGaussianParameters n x.1 x.2)
        (α,q)‖≤outer :=
  radialGaussianParameters_compact_price n J radius zeroCost

theorem MaterialHaarRoom.RadialGaussianReadings.joint_price
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels)
    (radii:P'.samplingRadius=P.samplingRadius) (J:ℕ) (v:{t:ℝ//0<t}) (small:(v:ℝ)≤1)
    (Z:Set Model) (inside:Z⊆P.window) (radius damping zeroCost cost outer:ℝ) (cap:P.samplingRadius≤radius)
    (base:P.PolynomialGaussianBounds P.samplingRadius damping zeroCost)
    (paid:P.JointCoefficientPrice J v Z cost) (positive:0<outer)
    (price:∀α∈Icc 1 (1+radius),∀q:RadialGaussianTuple n,‖q‖≤zeroCost→∀m≤J,
      ‖iteratedFDeriv ℝ m (fun x:ℝ×RadialGaussianTuple n=>radialGaussianParameters n x.1 x.2)
        (α,q)‖≤outer) :
    P'.JointCoefficientPrice J v Z
      ((J.factorial:ℝ)*outer*(1+((J:ℝ)+1)*max (1+radius) cost)^J) := by
  classical
  let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
  let Θ':=(l:Fin P'.count)→NativeMarkSource 96 (P'.arity l)
  let Y:=Θ×(ℝ×Model)
  let Y':=Θ'×(ℝ×Model)
  let K:Set Θ:=univ.pi (fun l=>body (P.sheet l) (P.arity l))
  let K':Set Θ':=univ.pi (fun l=>nativeRadialBodies body (P'.sheet l) (P'.arity l))
  let observed:Set Y:={p|p.1∈K ∧ p.2.2∈Z}
  let observed':Set Y':={p|p.1∈K' ∧ p.2.2∈Z}
  choose eqv stays formula using same.gaussian
  let split:=fun l:Fin P.count=>(nativeRadialSourceSplit (P.arity l)).toContinuousLinearMap.comp
    ((eqv l).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj (labels l) : Θ'→L[ℝ]_))
  let collapse:Θ'→L[ℝ]Θ:=ContinuousLinearMap.pi
    (fun l=>(ContinuousLinearMap.fst ℝ _ _).comp (split l))
  let spatial:Y'→L[ℝ]Y:=collapse.prodMap (ContinuousLinearMap.id ℝ (ℝ×Model))
  have cn : ‖collapse‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro l
    exact (le_max_left _ _).trans ((nativeRadialSourceSplit_contracts _ _).trans
      (by simpa using norm_le_pi_norm θ (labels l)))
  have normSpatial : ‖spatial‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change max ‖collapse p.1‖ ‖p.2‖≤1*max ‖p.1‖ ‖p.2‖
    rw [one_mul]
    exact max_le_max ((collapse.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) cn)) le_rfl
  have mapBody (θ:Θ') (h:θ∈K') : collapse θ∈K := fun l _=>(stays l ⟨θ (labels l),h _ (mem_univ _)⟩).1
  have maps:MapsTo spatial observed' observed:=fun _ h=>⟨mapBody _ h.1,h.2⟩
  intro label count coefficient germ l
  obtain ⟨j,rfl⟩:=labels.surjective label
  let last:Y'→L[ℝ]ℝ := ((ContinuousLinearMap.snd ℝ _ _).comp (split j)).comp (ContinuousLinearMap.fst ℝ _ _)
  let a:=P.samplingRadius
  let α:=fun x:Y'=>1+a/2+(a • last) x
  let orig:=nativeRoomGaussianTuple P j
  have ar : 0<a := P.radius_pos
  have range (x:Y') (hx:x∈observed') : α x∈Icc 1 (1+radius) := by
    have rad : last x∈nativeRadialInterval := (stays j ⟨x.1 (labels j),hx.1 _ (mem_univ _)⟩).2
    have low:=mul_le_mul_of_nonneg_left rad.1 ar.le
    have high:=mul_le_mul_of_nonneg_left rad.2 ar.le
    change 1≤1+a/2+a*(last x) ∧ 1+a/2+a*(last x)≤1+radius
    constructor <;> linarith
  have lastBound : ‖last‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have h:=nativeRadialSourceSplit_contracts (P.arity j) ((eqv j).symm (x.1 (labels j)))
    have h':‖split j x.1‖≤‖x.1 (labels j)‖ := by simpa [split] using h
    exact (le_max_right _ _).trans (h'.trans ((norm_le_pi_norm x.1 _).trans (le_max_left _ _)))
  have slope : ‖a • last‖≤1+radius := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ar]
    exact (mul_le_of_le_one_right ar.le lastBound).trans (by linarith)
  have αsmooth : ContDiff ℝ ∞ α := contDiff_const.add (a • last).contDiff
  have bounded:=radial_affine_price (a • last) (a:=1+a/2) observed' v small J slope
    (fun x hx=>by rw [Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le (range x hx).1)];exact (range x hx).2)
    (by linarith : 0≤1+radius)
  obtain ⟨U,op,domain,smooth⟩:=P.joint_tuple_domain j
  have insideU:observed⊆U:=fun x hx=>domain x hx.1 (inside hx.2)
  have lift:=weighted_jet_precompose_contraction spatial normSpatial orig op smooth insideU maps v J (P.joint_tuple_price paid j)
  have pair:=weighted_jet_pair α (orig ∘ spatial) (op.preimage spatial.continuous) αsmooth.contDiffOn
    (smooth.comp spatial.contDiff.contDiffOn (fun _ h=>h)) (fun _ h=>insideU (maps h)) v J bounded lift
  let f:=fun p:Y'=>(α p,orig (spatial p))
  have sm:ContDiffOn ℝ ∞ f (spatial ⁻¹' U):=αsmooth.contDiffOn.prodMk
    (smooth.comp spatial.contDiff.contDiffOn (fun _ h=>h))
  have pairPrice : 0 ≤ max (1+radius) cost := pair.1
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) positive.le)
    (pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) pairPrice)) _),?_⟩
  intro k hk x hx
  have atOld:=maps hx
  have ap:=zero_lt_one.trans_le (range x hx).1
  let body : body (P.sheet j) (P.arity j) := ⟨(spatial x).1 j,atOld.1 j (mem_univ _)⟩
  have oldBound:=base (spatial x).2.2 (inside atOld.2) j a ⟨ar.le,le_rfl⟩ body x.2.1
  have eq₀:=P.sheetPolynomial_parameters j (spatial x).2.2 (a • (spatial x).1 j) x.2.1
  have zprice:‖orig (spatial x)‖≤zeroCost:=eq₀ ▸ oldBound.2
  let out:=fun t:ℝ×RadialGaussianTuple n=>radialGaussianParameters n t.1 t.2
  have bound:=weighted_spatial_operator_comp_price f out (op.preimage spatial.continuous)
    (isOpen_Ioi.prod isOpen_univ) sm (radialGaussianParameters_smooth n) x (insideU atOld) hx
    ⟨ap,mem_univ _⟩ v J _ outer pair (price _ (range x hx) _ zprice) k hk
  have eqGerm:(fun t:Y'=>let g:=coefficient t
    (g.frequency,(g.damping,(g.chirp,(g.realCoeff l,g.imagCoeff l))))) =ᶠ[𝓝 x] out ∘ f := by
    filter_upwards [germ x.1 hx.1 x.2.2 hx.2 x.2.1,
      αsmooth.continuous.continuousAt.eventually (Ioi_mem_nhds ap)] with t ht hα
    rw [ht]
    change (_,(_,(_,(_,_))))=_
    rw [P'.sheetPolynomial_parameters (labels j) t.2.2 (P'.samplingRadius • t.1 (labels j)) t.2.1,radii]
    have rule:=formula j t.2.2 (a • t.1 (labels j))
    simpa [out,f,orig,nativeRoomGaussianTuple,α,spatial,collapse,split,last,map_smul,smul_eq_mul] using
      (rule (by simpa [α,split,last,map_smul,smul_eq_mul] using hα))
  rw [(eqGerm.iteratedFDeriv ℝ k).eq_of_nhds]
  exact bound

/-- Coefficients for the actual, fixed plan. The input identities concern
the primitive mark, center placement and scalar change of measure. The
global smooth mark and the compact damping estimate are constructed here
from the elected sheets. -/
theorem MaterialHaarRoom.unit_spatial_coefficients_with_support_prices
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity, closure D₁.domain⊆interior E.compactCenters ∧
      E.buffer=(Prod.snd : ℝ×Model→Model) ⁻¹' D₁.domain ∧ E.density=(fun _=>density) ∧ E.compactCenters⊆P.window ∧
      (∀ θ∈Kθ,∀ z∈E.compactCenters,∀ d:ℝ,
        E.raw =ᶠ[𝓝 (θ,(d,z))] fun w=>repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
          (w.2.2,(P.original j).offset w.2.2+P.samplingRadius • project w.1) w.2.1)) ∧
      ∀ «λ» value:ℝ,P.PolynomialGaussianBounds P.samplingRadius «λ» value →
        ∀ θ∈Kθ,∀ z∈E.compactCenters,∀ d:ℝ,
          let mark:=E.raw (θ,(d,z))
          (∀ u:Model,«λ»*‖u‖^2≤mark.damping u u) ∧ ∀ l,
            ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  obtain ⟨buffer⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (closure D₁.domain) P.window compact P.openWindow fits
  let large := tsupport buffer.cutoff
  have broad : closure D₁.domain⊆interior large := by
    apply buffer.includes.trans
    apply interior_maximal _ buffer.openBody
    intro z hz
    apply subset_tsupport
    rw [buffer.plateau hz]
    exact one_ne_zero
  obtain ⟨raw,smooth,same,definite⟩ :=
    P.joint_polynomial_mark j project Kθ G.compactAngle projects large buffer.compact buffer.supported
  let lifted := fun p : Θ×(ℝ×Model) => repeatGroundCoefficient (G.menu a).size (raw p)
  have sm : PolynomialMarkSmooth lifted :=
    ⟨smooth.width,smooth.weight,smooth.frequency,smooth.damping,smooth.chirp,
      fun _=>smooth.realCoeff 0,fun _=>smooth.imagCoeff 0⟩
  refine ⟨{
    buffer:=(Prod.snd : ℝ×Model→Model) ⁻¹' D₁.domain,
    openBuffer:=D₁.openDomain.preimage continuous_snd,centers:=fun _ hz => hz,inside:=fun _ hz=>hz,
    placed:=fun _ hz=>(G.plan a).tube.centers (placed hz),raw:=lifted,smooth:=sm,
    marks:=?_,density:=fun _=>density,smoothDensity:=contDiff_const,certified:=?_,
    compactCenters:=large,compact:=buffer.compact,contains:=subset_closure.trans (broad.trans interior_subset),definite:=?_},broad,rfl,rfl,buffer.supported,?_,?_⟩
  · rintro ⟨d,z⟩ hz θ
    change repeatGroundCoefficient (G.menu a).size (raw (θ.val,(d,z)))=_
    rw [(same θ.val θ.property z (interior_subset (broad (subset_closure hz))) d).self_of_nhds,read θ z hz d]
  · rintro ⟨d,z⟩ hz θ
    simpa only [SpatialGaussianFamily.unitIntensity,one_mul] using (volumeFactor z hz θ).symm
  · intro θ ht z hz v nz
    exact definite θ ht z hz 0 v nz
  · intro θ hθ z hz d
    filter_upwards [same θ hθ z hz d] with w hw
    exact congrArg (repeatGroundCoefficient (G.menu a).size) hw
  · intro «λ» value paid θ hθ z hz d mark
    have bound:=paid z (buffer.supported hz) j P.samplingRadius
      ⟨P.radius_pos.le,le_rfl⟩ ⟨project θ,projects θ hθ⟩ d
    have center:raw (θ,(d,z))=P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ) d:=
      (same θ hθ z hz d).self_of_nhds
    change (∀ u:Model,«λ»*‖u‖^2≤(raw (θ,(d,z))).damping u u) ∧ ∀ _:Fin (G.menu a).size,
      ‖((raw (θ,(d,z))).frequency,((raw (θ,(d,z))).damping,((raw (θ,(d,z))).chirp,
        ((raw (θ,(d,z))).realCoeff 0,(raw (θ,(d,z))).imagCoeff 0))))‖≤value
    rw [center]
    exact ⟨bound.1,fun _=>bound.2⟩

theorem MaterialHaarRoom.unit_spatial_coefficients_with_prices
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity, closure D₁.domain⊆interior E.compactCenters ∧
      E.buffer=(Prod.snd : ℝ×Model→Model) ⁻¹' D₁.domain ∧ E.density=(fun _=>density) ∧
      (∀ θ∈Kθ,∀ z∈E.compactCenters,∀ d:ℝ,
        E.raw =ᶠ[𝓝 (θ,(d,z))] fun w=>repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
          (w.2.2,(P.original j).offset w.2.2+P.samplingRadius • project w.1) w.2.1)) ∧
      ∀ «λ» value:ℝ,P.PolynomialGaussianBounds P.samplingRadius «λ» value →
        ∀ θ∈Kθ,∀ z∈E.compactCenters,∀ d:ℝ,
          let mark:=E.raw (θ,(d,z))
          (∀ u:Model,«λ»*‖u‖^2≤mark.damping u u) ∧ ∀ l,
            ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  obtain ⟨E,thick,cylinder,densityEq,_inside,germ,bounds⟩:=
    P.unit_spatial_coefficients_with_support_prices G a j project projects compact fits
      placed density volumeFactor read
  exact ⟨E,thick,cylinder,densityEq,germ,bounds⟩

theorem MaterialHaarRoom.unit_spatial_coefficients_with_cylinder
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity, closure D₁.domain⊆interior E.compactCenters ∧
      E.buffer=(Prod.snd : ℝ×Model→Model) ⁻¹' D₁.domain ∧ E.density=(fun _=>density) := by
  obtain ⟨E,thick,cylinder,densityEq,_,_⟩:=
    P.unit_spatial_coefficients_with_prices G a j project projects compact fits placed density volumeFactor read
  exact ⟨E,thick,cylinder,densityEq⟩

theorem MaterialHaarRoom.unit_spatial_coefficients_buffered
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity, closure D₁.domain⊆interior E.compactCenters := by
  obtain ⟨E,thick,_,_⟩ := P.unit_spatial_coefficients_with_cylinder G a j project projects compact fits
    placed density volumeFactor read
  exact ⟨E,thick⟩

theorem MaterialHaarRoom.unit_spatial_coefficients
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    Nonempty (G.Coefficients a SpatialGaussianFamily.unitIntensity) := by
  obtain ⟨E,_⟩ := P.unit_spatial_coefficients_buffered G a j project projects compact fits placed density volumeFactor read
  exact ⟨E⟩

section BufferedTaylorCoefficients

open GaussianPrimary Convergence.Smoothing Correction.Phase1


variable {Θ L : Type*} [Fintype L] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
  {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
  {A₁ : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A₁ L)
  (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The actual signed spatial moment has a globally smooth integrated
representative. On the collar only its primitive Gaussian formula is
continued. On the original domain we identify that formula through the
same plan, original source names, weights and measure. -/
theorem buffered_spatial_moment (a : L) (t : MeanIntensityField A₁)
    (E₀ : G.Coefficients a t) (compact : IsCompact (closure D₁.domain))
    (thick : closure D₁.domain ⊆ interior E₀.compactCenters) (j r : ℕ) :
    ∃ f : Model→StrongDual ℝ Vg,ContDiff ℝ ∞ f ∧
      ∀ z∈D₁.domain,f z=∫ y,G.nativeReading pol a t j r y z := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let K := Kθ ×ˢ ({(0:ℝ)} ×ˢ E₀.compactCenters)
  have ck : IsCompact K := G.compactAngle.prod (isCompact_singleton.prod E₀.compact)
  obtain ⟨c,hc,lower⟩ := E₀.floor
  let A₀ := GaussianSourcePlan.angularMenu (G.menu a) E₀.raw E₀.smooth E₀.density E₀.smoothDensity K ck c hc lower
  let T := (G.transport a).symm.toContinuousLinearMap.comp D₁.ofNativeSlots
  let U := gaussianTensorRead T A₀
  let J := materialWidthCoefficient j U
  let H := angularIntegral G.law₀ ((↑) : Kθ→Θ) J
  have su := gaussianTensorRead_smooth T A₀
  have sj := materialWidthCoefficient_smooth j U su
  have sh := angularIntegral_smooth G.law₀ ((↑) : Kθ→Θ) continuous_subtype_val J sj
  let W := interior E₀.compactCenters
  let native := fun y z : Model => signedSpatialMoment (G.transport a).toContinuousLinearMap r H (z,y)
  have rows (m : ℕ) : Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩ W volume native) := by
    obtain ⟨b,hb,paid⟩ := gaussianTensorRead_price T A₀ (G.menu a).plateau (m+r+j)
    let b₀ := ‖widthCoefficientMap (P:=Θ) (n:=n) (B:=StrongDual ℝ Vg) j‖*b
    let b₁ := b₀*G.law₀.real univ
    have hn : 0≤b₁ := mul_nonneg (mul_nonneg (norm_nonneg _) hb) measureReal_nonneg
    apply Nonempty.intro
    apply signedSpatialMoment_rows (G.transport a).toContinuousLinearMap m r H sh
      (show IsOpen W from isOpen_interior) (half_pos hc) hn _ ⟨1,one_pos⟩ le_rfl native (fun _ _ _=>rfl)
    intro x hx y k hk
    have each (θ : Kθ) : ‖iteratedFDeriv ℝ k J ((θ.val,x),y)‖≤b₀*Real.exp (-(c/2)*‖y‖^2) := by
      apply (materialWidthCoefficient_price j k U su _).trans
      have bd := paid (θ.val,((0:ℝ),x)) ⟨θ.property,by simp,interior_subset hx⟩ y (k+j) (by omega)
      exact (mul_le_mul_of_nonneg_left bd (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
    have bd := angularIntegral_jet_price G.law₀ ((↑) : Kθ→Θ) continuous_subtype_val J sj
      (x,y) k (ae_of_all _ each)
    simpa only [b₁,mul_right_comm] using bd
  have integralSmooth : ContDiffOn ℝ ∞ (fun x=>∫y,native y x) W := materialIntegral_smooth isOpen_interior rows
  obtain ⟨buf⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (closure D₁.domain) W compact isOpen_interior thick
  refine ⟨buf.extend (fun x=>∫y,native y x),buf.extend_smooth isOpen_interior _ integralSmooth,?_⟩
  intro z hz
  rw [(buf.extend_germ (fun x=>∫y,native y x) (buf.includes (subset_closure hz))).self_of_nhds]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let src := G.mother pol a
  have center (x : Model) (hx : x∈D₁.domain) : src.toTaylor.centerAmplitude t j y x=H (x,y) :=
    GaussianSourcePlan.material_centerAmplitude_eq E₀.smooth E₀.smoothDensity K ck c hc lower E₀.openBuffer
      (E₀.realization (pol:=pol)) j x y (E₀.centers x hx) (Or.inl MeasurableEmbedding.id)
  have «near» : src.toTaylor.centerAmplitude t j y =ᶠ[𝓝 z] fun x=>H (x,y) :=
    (D₁.openDomain.mem_nhds hz).mono fun x hx=>center x hx
  symm
  change (G.transport a) (((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r (src.toTaylor.centerAmplitude t j y) z
      (fun _=>-y)) = _
  let shift : Model×Model := (0,y)
  let horizontal := ContinuousLinearMap.inl ℝ Model Model
  have grid (x : Model) : shift+horizontal x=(x,y) := by simp [shift,horizontal]
  have frozen : iteratedFDeriv ℝ r (fun x=>H (x,y)) z =
      (iteratedFDeriv ℝ r H (z,y)).compContinuousLinearMap (fun _=>horizontal) := by
    simpa only [grid] using material_affine_slice_jet H sh shift horizontal z r
  rw [(«near».iteratedFDeriv ℝ r).eq_of_nhds,frozen]
  rfl

/-- Integrate each actual label and each complementary width/spatial
order, then reindex by the family's original slot equivalence. This
produces one smooth representative on the full material model for the
original table operator at every point of the original domain. -/
theorem buffered_spatial_operator (t : MeanIntensityField A₁) (grade : ℕ)
    (compact : IsCompact (closure D₁.domain)) (E₀ : ∀ a,G.Coefficients a t)
    (thick : ∀ a,closure D₁.domain⊆interior (E₀ a).compactCenters) :
    ∃ f : Model→StrongDual ℝ Vg,ContDiff ℝ ∞ f ∧
      ∀ z : D₁.domain,f z.val=(G.table pol).operator grade t z := by
  classical
  choose f smooth reads using fun a (j : Fin (grade+1)) =>
    buffered_spatial_moment G pol a t (E₀ a) compact (thick a) j.val (grade-j.val)
  refine ⟨fun z=>∑ a,∑ j,f a j z,
    ContDiff.sum (s:=Finset.univ) fun a _=>ContDiff.sum (s:=Finset.univ) fun j _=>smooth a j,?_⟩
  intro z
  have integ (a : L) (j : Fin (grade+1)) :
      Integrable (fun y=>G.nativeReading pol a t j.val (grade-j.val) y z.val) volume := by
    obtain ⟨_,_,all⟩ := G.exists_nativeReading_rows pol a t (E₀ a) j.val (grade-j.val) 0
    obtain ⟨r,_⟩ := all ⟨1,one_pos⟩ le_rfl
    exact r.value_integrable z.property
  have native : (G.table pol).NativeTermsIntegrable volume t grade z := by
    intro b l j
    let a := (G.labels z).symm ⟨b,l⟩
    change Integrable (fun y=>((G.table pol).source z b l).nativeTerm t j.val (grade-j.val) y) volume
    change Integrable (fun y=>((G.mother pol a).atNativeCenter z.val).nativeTerm t j.val (grade-j.val) y) volume
    exact integ a j
  rw [(G.table pol).operator_eq_integral t grade z (G.table_native pol z) native]
  have inside : (fun y=>(G.table pol).operatorIntegrand t grade z y)=
      fun y=>∑ a : L,∑ j : Fin (grade+1),G.nativeReading pol a t j.val (grade-j.val) y z.val :=
    funext fun y=>G.operatorIntegrand_eq pol z t grade y
  rw [inside,integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun j _=>integ a j))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun j _=>integ a j)]
  exact Finset.sum_congr rfl fun j _=>reads a j z.val z.property

end BufferedTaylorCoefficients

end ReadMaterialRoom

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))



section IndexedHaarPrices

variable {names j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)

local notation:max "pShape" h₀:arg => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation:max "pJet" h₀:arg => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation:max "value₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pShape h₀ p.1)
local notation:max "jet₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pJet h₀ p.1)

def OriginalTerminalTemplates.Address.nominalJetPair {side:Bool} (a:book.Address i side) :=
  (outputOrbitShape (a.room.val.shape (value₁ i)) (a.mark,a.action),
   outputOrbitJet (a.room.val.jet (jet₁ i)) (a.mark,a.action))


/-- The frequency, imaginary and real Hessians and both ambient ground
vectors of the addressed source at its translated angular argument. -/
def OriginalTerminalTemplates.Address.gaussianRaw {side:Bool} (a:book.Address i side) :=
  let T:=book.template i side a.room
  jointPhysicalGaussianRaw j₀ met eb (T.source a.center.val) (T.cell a.center)

/-- An open domain for differentiating the complete Gaussian at an
address. The translated support remains in the original guard down to
zero angular displacement. -/
theorem OriginalTerminalTemplates.Address.gaussian_guard_domain {side:Bool} (a:book.Address i side) :
    let T:=book.template i side a.room
    let l:=a.haarSheet (registry:=book)
    let cell:=T.cell a.center
    let src:=T.source a.center.val
    let L:=bodies i l cell.d
    let μ:=laws i l cell.d
    let O:=(fun w:((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
        ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))=>w.2.1) ⁻¹' {C | Surjective C} ∩
      Metric.ball ((a.mark,a.action),a.nominalJetPair book) r
    IsOpen O ∧ IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      (∀ w∈O,Surjective w.2.1 ∧ cell.works j₀ met eb src μ L w) ∧
      ∀ w∈O,∀ scale∈Icc 0 r,∀ θ∈L,(w,cell.sectionPoint w+scale • θ)∈cell.guard := by
  intro T l cell src L μ O
  let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  obtain ⟨_,_,small,_,op,regular,gate⟩:=T.paid a.center
  have opened:IsOpen O:=
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage
      (continuous_fst.comp continuous_snd)).inter Metric.isOpen_ball
  have works (w) (hw:w∈O):cell.works j₀ met eb src μ L w:=by
    obtain ⟨move,pair⟩:=max_lt_iff.mp
      (show _root_.Dist.dist w ((a.mark,a.action),a.nominalJetPair book)<r from hw.2)
    obtain ⟨row,jet⟩:=max_lt_iff.mp pair
    have owns:=gate live a.selected w.1 move.le w.2.1
      (measuredOperatorDistance.mp row.le) w.2.2 (measuredOperatorDistance.mp jet.le)
    have atStress:‖a.mark.2-(a.room.val.stress (value₁ i) Prod.snd T.null a.mark:Vg)‖≤r:=by
      rw [a.room.val.stress_eq _ _ T.null a.mark a.inCore]
      simpa only [sub_self,norm_zero] using T.positive.le
    exact (owns a.mark.2 atStress (if side then 1 else -1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  refine ⟨opened,op,regular,fun w hw=>⟨hw.1,works w hw⟩,?_⟩
  intro w hw scale hs θ hθ
  have data:=works w hw
  by_cases zero:scale=0
  · simpa only [zero,zero_smul,add_zero] using data.1
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=data
    exact (fiber scale (lt_of_le_of_ne hs.1 (Ne.symm zero)) (hs.2.trans small)).1 hθ

/-- The ordinary ratio of the addressed physical pencil. The Hessian and both
kernel frames are evaluated at the same translated mark as the Gaussian. -/
def OriginalTerminalTemplates.Address.ordinaryRatio {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut)) (z:Model)
    (radius:ℝ) (t:NativeMarkSource 96 (a.haarArity (registry:=book))) : ℝ :=
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let w:=frozen_mean_jet N₁ stem z
  let pt:=(w,cell.sectionPoint w+radius • t)
  nativePhysicalRatio j₀ met eb (N₁.row z) (fderiv ℝ N₁.row z)
    ((T.source a.center.val).chart (1,cell.angle pt)) (cell.right pt) (cell.left pt) (cell.hessian pt)

def OriginalTerminalTemplates.Address.ordinaryRatioFee {side:Bool} (a:book.Address i side) : ℝ :=
  let cell:=(book.template i side a.room).cell a.center
  cell.constant * (4*(2*(cell.cutoff:ℝ)+3))

open MeasureTheory Endpoint in
/-- The same native source used by the physical Gaussian controls the excluded
integer ratios for every positive angular radius in the purchased interval. -/
theorem OriginalTerminalTemplates.Address.ordinary_ratio_failure_of_works {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))
    (z:Model)
    (works:let T:=book.template i side a.room
           let c:=T.cell a.center
           let key:=a.haarSheet (registry:=book)
           c.works j₀ met eb (T.source a.center.val) (laws i key c.d) (bodies i key c.d)
             (frozen_mean_jet N₁ stem z))
    (radius:ℝ) (positive:0<radius) (small:radius≤r)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    let T:=book.template i side a.room
    let cell:=T.cell a.center
    let key:=a.haarSheet (registry:=book)
    let K:=bodies i key cell.d
    let law:=laws i key cell.d
    let ratio:=a.ordinaryRatio book N₁ stem z radius
    0<a.ordinaryRatioFee book ∧
      (compactMaterialHaar K law) (spectralFailure (fun t:K=>ratio t.val) ε₀)≤
        ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius) := by
  intro T cell key K law ratio
  letI : law.IsAddHaarMeasure:=isHaar key cell.d
  let w:=frozen_mean_jet N₁ stem z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=works
  obtain ⟨_,_,fits,constant,_,_,_⟩:=T.paid a.center
  have cpos:0<cell.constant:=constant
  have feePos:0<a.ordinaryRatioFee book:=by
    change 0<cell.constant*(4*(2*(cell.cutoff:ℝ)+3));positivity
  have bound:=((fiber radius positive (small.trans fits)).2 K (compact key cell.d).measurableSet
    Subset.rfl (fun _=>1) 1 (Filter.Eventually.of_forall (fun _=>le_rfl))).2.2 ε₀ nonneg unit
  have estimate: law.restrict K (spectralFailure ratio ε₀)≤
      ENNReal.ofReal (cell.constant/radius)*ENNReal.ofReal (4*(2*(cell.cutoff:ℝ)+3)*ε₀):=by
    simpa only [MeasureTheory.withDensity_const,ENNReal.coe_one,one_smul,one_mul] using bound
  have prod:ENNReal.ofReal (cell.constant/radius)*ENNReal.ofReal (4*(2*(cell.cutoff:ℝ)+3)*ε₀)=
      ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius):=by
    rw [←ENNReal.ofReal_mul (div_nonneg cpos.le positive.le)]
    congr 1
    change cell.constant/radius*(4*(2*(cell.cutoff:ℝ)+3)*ε₀)=
      cell.constant*(4*(2*(cell.cutoff:ℝ)+3))*ε₀/radius
    ring
  refine ⟨feePos,?_⟩
  exact (spectral_failure_bound_of_source_law (compactMaterialHaar K law) (law.restrict K)
    Subtype.val measurable_subtype_coe (compactMaterialHaar_spec K law (compact key cell.d)).2
    ratio ε₀ _ estimate).trans_eq prod

theorem OriginalTerminalTemplates.Address.ordinary_ratio_failure {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))
    (z:Model) (hz:z∈N₁.domain)
    (inside:_root_.Dist.dist (frozen_mean_jet N₁ stem z) ((a.mark,a.action),a.nominalJetPair book)<r)
    (radius:ℝ) (positive:0<radius) (small:radius≤r)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    let T:=book.template i side a.room
    let cell:=T.cell a.center
    let key:=a.haarSheet (registry:=book)
    let K:=bodies i key cell.d
    let law:=laws i key cell.d
    let ratio:=a.ordinaryRatio book N₁ stem z radius
    0<a.ordinaryRatioFee book ∧
      (compactMaterialHaar K law) (spectralFailure (fun t:K=>ratio t.val) ε₀)≤
        ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius) := by
  obtain ⟨_,_,_,raw,_⟩:=a.gaussian_guard_domain book
  exact a.ordinary_ratio_failure_of_works book N₁ stem z
    (raw (frozen_mean_jet N₁ stem z) ⟨N₁.onto z hz,inside⟩).2
    radius positive small isHaar compact ε₀ nonneg unit

/-- The entire joint ball is licensed by the original cell at the live
address. Only surjective rows are used. The stem of a frozen column
may differ from this address inside that ball. -/
theorem OriginalTerminalTemplates.Address.spatial_column_price_at_scale {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound J v Z N₁.row R) (drow:WeightedJetBound J v Z (fderiv ℝ N₁.row) R₁)
    (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,‖iteratedFDeriv ℝ k (a.jointColumnAtScale (registry:=book) angularScale)
      (frozen_mean_host N₁ stem z)‖≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R R₁)) S)^J) := by
  let live: a.room.val.core ×ˢ orthogonalOutputActions ObsOut := ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  let T := book.template i side a.room
  let cell := T.cell a.center
  let src := T.source a.center.val
  let l := a.haarSheet (registry:=book)
  let μ := laws i l cell.d
  let L := bodies i l cell.d
  letI : μ.IsAddHaarMeasure := haar l cell.d
  let Host := (((HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) ×
    ((Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))) × (ObsOut→L[ℝ]Target)
  let O:Set Host:=(fun z:Host=>z.1.2.1) ⁻¹' {C | Surjective C} ∩
    Prod.fst ⁻¹' Metric.ball ((a.mark,a.action),a.nominalJetPair book) r
  have op:IsOpen O :=
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).inter
      (Metric.isOpen_ball.preimage continuous_fst)
  obtain ⟨_,_,scale,_,og,rg,gate⟩ := T.paid a.center
  have works (z:Host) (hz:z∈O) : cell.works j₀ met eb src μ L z.1 := by
    have hraw : _root_.Dist.dist z.1 ((a.mark,a.action),a.nominalJetPair book)<r := hz.2
    obtain ⟨move,rowJet⟩ := max_lt_iff.mp hraw
    obtain ⟨rowClose,jetClose⟩ := max_lt_iff.mp rowJet
    let owns := gate live a.selected z.1.1 move.le z.1.2.1
      (measuredOperatorDistance.mp rowClose.le) z.1.2.2
      (measuredOperatorDistance.mp jetClose.le)
    have stressNear : ‖a.mark.2-(a.room.val.stress (value₁ i) Prod.snd T.null a.mark:Vg)‖≤r := by
      rw [a.room.val.stress_eq _ _ T.null a.mark a.inCore]
      simpa only [sub_self,norm_zero] using T.positive.le
    exact (owns a.mark.2 stressNear (if side then 1 else -1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  exact jointPhysicalHaarColumn_from_spatial_jet j₀ met eb src cell positive angularScale hscale.1 (hscale.2.trans scale)
    L (compact l cell.d) μ O op og rg (fun _ h=>h.1) works N₁ stem inside
    (fun z hz=>⟨N₁.onto z (inside hz),within z hz⟩) v J R R₁ S price hp row drow frame column

theorem OriginalTerminalTemplates.Address.spatial_column_price_of_jet {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound J v Z N₁.row R) (drow:WeightedJetBound J v Z (fderiv ℝ N₁.row) R₁)
    (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,‖iteratedFDeriv ℝ k (a.jointColumn (registry:=book))
      (frozen_mean_host N₁ stem z)‖≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumn (registry:=book) (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R R₁)) S)^J) :=
  a.spatial_column_price_at_scale book N₁ r ⟨(book.template i side a.room).positive,le_rfl⟩
    positive haar compact stem inside within v J R R₁ S price hp row drow frame column

theorem OriginalTerminalTemplates.Address.spatial_column_price {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound (J+1) v Z N₁.row R) (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,‖iteratedFDeriv ℝ k (a.jointColumn (registry:=book))
      (frozen_mean_host N₁ stem z)‖≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumn (registry:=book) (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R (R/(v:ℝ)))) S)^J) := by
  have first:WeightedJetBound J v Z N₁.row R :=
    ⟨row.1,fun k hk=>row.2 k (hk.trans (Nat.le_succ _))⟩
  exact a.spatial_column_price_of_jet book N₁ positive haar compact stem inside within v J
    R (R/(v:ℝ)) S price hp first (weighted_jet_fderiv N₁.row Z v J row) frame column

/-- All charts, signs, and original ordinary cells use one exponent and
one material sublevel bound before any cubature degree is chosen. The
dimension allowance counts the independent radial coordinate on each
sheet as well as the coordinates of its original angular host. -/
theorem OriginalTerminalTemplates.quadratic_sublevel_inventory
    (haar : ∀ i l k,(laws i l k).IsAddHaarMeasure)
    (windows : ∀ i side room,(book.template i side room).QuadraticWindows) :
    ∃ C ε : ℝ, ∃ m dᵥ : ℕ, 0<C ∧ 0<ε ∧ ε≤1 ∧ 0<m ∧ 0<dᵥ ∧
      ∀ i side room,∀ k : (book.template i side room).centers,
        finrank ℝ (NativeMarkSource 96 ((book.template i side room).cell k).d)+1 ≤ dᵥ ∧
        (book.template i side room).QuadraticCellPrice k C ε m := by
  classical
  let Idx := Σ i : «ι»,Σ side : Bool,Σ room : book.rooms i side,(book.template i side room).centers
  let dim (u : Idx) := finrank ℝ (NativeMarkSource 96
    ((book.template u.1 u.2.1 u.2.2.1).cell u.2.2.2).d)+1
  have buy (u : Idx) := (book.template u.1 u.2.1 u.2.2.1).quadratic_cell_price
    (windows u.1 u.2.1 u.2.2.1) (haar u.1) u.2.2.2
  choose cost threshold order hC hε hm paid using buy
  obtain ⟨δ,hδ,below⟩ := positive_floor_on_finset threshold hε Finset.univ
  let cap := min δ 1
  let price := 1+∑ u : Idx,cost u
  let m := 1+∑ u : Idx,order u
  let dᵥ := 1+∑ u : Idx,dim u
  have total : 0≤∑ u : Idx,cost u := Finset.sum_nonneg fun u _ => (hC u).le
  refine ⟨price,cap,m,dᵥ,by dsimp [price]; linarith,lt_min hδ one_pos,min_le_right _ _,
    by dsimp [m]; omega,by dsimp [dᵥ]; omega,?_⟩
  intro i side room k
  let u : Idx := ⟨i,side,room,k⟩
  have boundDim : dim u≤∑ v : Idx,dim v := Finset.single_le_sum (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
  have boundOrd : order u≤∑ v : Idx,order v := Finset.single_le_sum (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
  have boundCost : cost u≤∑ v : Idx,cost v := Finset.single_le_sum (fun v _ => (hC v).le) (Finset.mem_univ u)
  refine ⟨(show dim u≤dᵥ by dsimp [dᵥ]; omega),?_⟩
  apply (paid u).weaken (hm u) (hC u).le (by dsimp [price]; linarith)
    ((min_le_left δ 1).trans (below u (Finset.mem_univ u))) (min_le_right δ 1)
  dsimp [m]
  omega

/-- All pairs of the original finite directional charts share a single
positive determinant coefficient floor. An empty index set requires no
choice of a particular sheet. Each first sheet keeps its kernel basis
as the second chart varies. -/
theorem OriginalTerminalTemplates.registered_hessian_inventory
    (windows:∀i side room,(book.template i side room).QuadraticWindows) :
    let Idx:=Σ i:«ι»,Σ side:Bool,Σ room:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rows:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
        ∃κ>0,∀u v:Idx,(templ u).RegisteredHessianPrice u.2.2.2 (β u) (rows u)
          ((templ v).source v.2.2.2.val).chart κ := by
  classical
  intro Idx templ
  have buy (u:Idx) := (templ u).registered_hessian_prices (windows _ _ _) u.2.2.2
  choose β rows price using buy
  have pair (uv:Idx×Idx) := price uv.1 ((templ uv.2).source uv.2.2.2.2.val).chart
  choose fee positive paid using pair
  obtain ⟨κ,hκ,sub⟩:=positive_floor_on_finset fee positive Finset.univ
  exact ⟨β,rows,κ,hκ,fun u v=>(paid (u,v)).weaken (sub (u,v) (Finset.mem_univ _))⟩

/-- Fix the original row and covector bases once, before taking the
bounds on the changes of material chart. Only the actual inverse norm
of the second covector change enters the common floor. -/
theorem OriginalTerminalTemplates.registered_hessian_transport_inventory
    (windows:∀i side room,(book.template i side room).QuadraticWindows) :
    let Idx:=Σ i:«ι»,Σ side:Bool,Σ room:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rows:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
        ∀A:ℝ,0≤A→∃κ>0,∀u v:Idx,∀L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model,
          ‖L.symm.toContinuousLinearMap‖≤A →
          (templ u).RegisteredHessianPrice u.2.2.2 (β u) (rows u)
            (((templ v).source v.2.2.2.val).chart.trans L) κ := by
  classical
  intro Idx templ
  have buy (u:Idx) := (templ u).registered_hessian_prices_transport (windows _ _ _) u.2.2.2
  choose β rows price using buy
  refine ⟨β,rows,?_⟩
  intro A nonneg
  have pair (uv:Idx×Idx) := price uv.1 ((templ uv.2).source uv.2.2.2.2.val).chart A nonneg
  choose fee positive paid using pair
  obtain ⟨κ,hκ,sub⟩:=positive_floor_on_finset fee positive Finset.univ
  exact ⟨κ,hκ,fun u v L hL=>(paid (u,v) L hL).weaken (sub (u,v) (Finset.mem_univ _))⟩

/-- This price concerns derivatives in all joint parameters. It holds for
every allowed late stem even when several stems have the same early index. -/
def OriginalTerminalTemplates.JointHaarPrice (δ₁ framePrice:ℝ) (J:ℕ) (price:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤framePrice →
      let col := a.jointColumn (registry:=book)
      let at₁ := (((a.mark,a.action),(row,jet)),frame)
      ‖col at₁‖≤price ∧ ∀ k≤J,‖iteratedFDeriv ℝ k col at₁‖≤price

/-- A single aperture or all the positive apertures in its original window. -/
def MaterialAngularScales (select : Bool) (r : ℝ) (test : ℝ→Prop) : Prop :=
  match select with
  | false => test r
  | true => ∀ a∈Ioc 0 r,test a

theorem MaterialAngularScales.prove {select:Bool} {r:ℝ} {test:ℝ→Prop}
    (hr:0<r) (run:∀ a∈Ioc 0 r,(select=false → a=r) → test a) :
    MaterialAngularScales select r test := by
  cases select with
  | false => exact run r ⟨hr,le_rfl⟩ (fun _=>rfl)
  | true => exact fun a ha=>run a ha (by simp)

theorem MaterialAngularScales.take {select:Bool} {r:ℝ} {test:ℝ→Prop}
    (paid:MaterialAngularScales select r test) (a:ℝ) (ha:a∈Ioc 0 r)
    (fixed:select=false → a=r) : test a := by
  cases select with
  | false => simpa only [fixed rfl] using paid
  | true => exact paid a ha

end IndexedHaarPrices
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
