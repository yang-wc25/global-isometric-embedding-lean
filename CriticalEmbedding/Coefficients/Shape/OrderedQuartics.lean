import CriticalEmbedding.Coefficients.Shape.QuarticSelection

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

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticRunWithOrders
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
          quote.QuarticStagesWithOrders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
            (terminalWidth:=terminalWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl)
            (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q) (seeds:=chosenSeeds)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
            (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
            installedHeight.1 requestCaps guard positive starts L α₀ flight

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticRunWithOrders
    (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (firstFlight:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
  quote.QuarticRunWithOrders (sampleAll:=true) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      firstFlight requestCaps initialCaps guard positive L α₀ shapeOrder paidGrade fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticRun
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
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
          quote.QuarticStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
            (terminalWidth:=terminalWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl)
            (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q) (seeds:=chosenSeeds)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
            (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
            installedHeight.1 requestCaps guard positive starts L α₀ flight

include hh rawSmooth in
/-- Evaluate the curvature receipt on the doors of the selected run. Its first
flight uses the prepaid entry, and every positive flight uses the refined budget. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.run_of_full_rank_with_row_prices (keepRows : Bool)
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
    (L α₀:ℝ) (hα:0<α₀)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (gpos:0<guard)
    (shapeOrder paidGrade:ℕ) (fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) (comparison velocity:ℕ→ℝ≥0)
    (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (curvature:∀ runDoors:∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<A*totalRatio τ schedule) (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (run:FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      j₀ basis₀ met eb chart laws bodies r tol requestCaps initialCaps guard gpos
      L α₀ shapeOrder paidGrade fixedCost history componentCaps) :
    quote.QuarticRunWithRowPrices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      firstFlight requestCaps initialCaps guard gpos L α₀ shapeOrder paidGrade fixedCost history componentCaps := by
  obtain ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,signed⟩:=run
  refine ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,?_⟩
  intro flight flightPos sameFlight
  obtain ⟨rowCost,inverseCost,firstRow,firstInverse,stages⟩ := quote.quartic_iterations_with_row_prices (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names)
          (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray)
          (q:=q) (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (fund:=fund) (cap:=paidCap) (τ:=τ) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα heightOk.1
    positive isHaar compact mass cash tol ht within requestCaps guard gpos starts signed
    columns flight flightPos comparison velocity ordinary allStages bill Λ entry₀ H maxμ entryOne bufferAt
    (by simpa only [sameFlight] using firstBand) (curvature runDoors) μpos μcap entryPaid
  cases keepRows
  · exact stages false
  · exact ⟨rowCost,inverseCost,firstRow,firstInverse,stages true⟩

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.run_of_full_rank_with_orders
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
    (L α₀:ℝ) (hα:0<α₀)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (gpos:0<guard)
    (shapeOrder paidGrade:ℕ) (fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) (comparison velocity:ℕ→ℝ≥0)
    (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (curvature:∀ runDoors:∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<A*totalRatio τ schedule) (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (run:FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      j₀ basis₀ met eb chart laws bodies r tol requestCaps initialCaps guard gpos
      L α₀ shapeOrder paidGrade fixedCost history componentCaps) :
    quote.QuarticRunWithOrders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      firstFlight requestCaps initialCaps guard gpos L α₀ shapeOrder paidGrade fixedCost history componentCaps := by
  obtain ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,signed⟩:=run
  refine ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,?_⟩
  intro flight flightPos sameFlight
  exact quote.quartic_iterations_with_orders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names)
          (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray)
          (q:=q) (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (fund:=fund) (cap:=paidCap) (τ:=τ) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα heightOk.1
    positive isHaar compact mass cash tol ht within requestCaps guard gpos starts signed
    columns flight flightPos comparison velocity ordinary allStages bill Λ entry₀ H maxμ entryOne bufferAt
    (by simpa only [sameFlight] using firstBand) (curvature runDoors) μpos μcap entryPaid

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.run_of_full_rank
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
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (allStages:anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1)
      (γ/2) scalar)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (curvature:∀ runDoors:∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<A*totalRatio τ schedule) (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (run:FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      j₀ basis₀ met eb chart laws bodies r tol requestCaps initialCaps guard gpos
      L α₀ shapeOrder paidGrade fixedCost history componentCaps) :
    quote.QuarticRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      firstFlight requestCaps initialCaps guard gpos L α₀ shapeOrder paidGrade fixedCost history componentCaps := by
  obtain ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,signed⟩:=run
  refine ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,?_⟩
  intro flight flightPos sameFlight
  exact quote.quartic_iterations (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names)
          (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray)
          (q:=q) (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (fund:=fund) (cap:=paidCap) (τ:=τ) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα heightOk.1
    positive isHaar compact mass cash tol ht within requestCaps guard gpos starts signed
    columns flight flightPos comparison velocity ordinary allStages bill Λ entry₀ H maxμ entryOne bufferAt
    (by simpa only [sameFlight] using firstBand) (curvature runDoors) μpos μcap entryPaid

/-- Windows for every requested base, with one scalar on the installed map and all its later stages. -/

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticWindowsWithRowPrices (keepRows : Bool)
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (firstFlight:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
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
          quote.QuarticRunWithRowPrices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            firstFlight requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticWindowsWithOrders
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (firstFlight:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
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
          quote.QuarticRunWithOrders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            firstFlight requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticWindowsWithOrders
    (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (firstFlight:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
  quote.QuarticWindowsWithOrders (sampleAll:=true) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      firstFlight requestCaps initialCaps guard positive L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticWindows
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (firstFlight:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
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
          quote.QuarticRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            firstFlight requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps


include hh rawSmooth in
/-- Intersect the requested base bound with the original curvature ceiling.
The seed, widths and doors used for the reference table also serve all stages. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_full_rank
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
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (allStages:anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1)
      (γ/2) scalar)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (baseCap:ℝ) (hbase:0<baseCap)
    (curvature:∀ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∀ (base:Installation.FiniteInstallationFamily.Scale) (widths:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=gpos)
        (U:=U) (names:=names) (rooms:=rooms) j₀ tol L α₀ axisCost initialCost
        shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost history componentCaps
        strength τ schedule A price η u pl seeds₁ base widths p e →
      let seq₀:=realize (n:=n) innerData runColumns initialGraphₚ widths
        (fun k=>A*prefixRatio schedule k.castSucc) p (A*runPulse schedule)
      ∀ doors₀:∀ k≤bCount,ProjectionDoor (n:=n) (seq₀ k).F (seq₀ (k+1)).F,
      let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=widths) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₀)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<A*totalRatio τ schedule) (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (source:FullRankQuarticWindows (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      j₀ basis₀ met eb chart laws bodies r tol requestCaps initialCaps guard gpos L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps) :
    quote.QuarticWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      firstFlight requestCaps initialCaps guard gpos L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps := by
  obtain ⟨seeds₁,last,lastPos,buy⟩:=source
  refine ⟨seeds₁,last,lastPos,?_⟩
  intro requested requestedPos
  obtain ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,run,signed⟩:=
    buy (min requested baseCap) (lt_min requestedPos hbase)
  refine ⟨base,capBase.trans (min_le_left _ _),one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,run,?_⟩
  exact quote.run_of_full_rank (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    (chosenSeeds:=seeds₁) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα positive isHaar
    compact mass cash tol ht within requestCaps initialCaps guard gpos shapeOrder paidGrade
    fixedCost history componentCaps comparison velocity ordinary allStages firstFlight bill Λ entry₀ H maxμ
    entryOne bufferAt firstBand (curvature seeds₁ base widths p e (capBase.trans (min_le_right _ _)) one run)
    μpos μcap entryPaid signed


include hh rawSmooth in
/-- Use the funded seed, width and curvature receipts returned by the original
history to realize the selected material quote on every correction stage. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_priced_history_with_row_prices (keepRows : Bool)
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol)
    (cap₂:ℝ) (guarded:guard≤cap₂) (early:OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂)
    (stageOrder:∀ stage,firstMeasuredFeedbackOrder blocks paidGrade stage=
      quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage))
    (priced:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
        (hα:=initialCaps) (guard:=guard) (hg:=gpos) (U:=U) (names:=names) (rooms:=rooms)
        j₀ basis₀ href imm solve hd hsf hds hw chart charts tol tol L α₀ axisCost initialCost
        shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost history componentCaps
        strength τ schedule A price η u pl (max 1 (J₀+513)) bill H) :
    quote.QuarticWindowsWithRowPrices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      firstFlight requestCaps initialCaps guard gpos L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps := by
  obtain ⟨orbit,recovery,rank,_⟩:=sampling
  have fits:tol≤r:=
    (within.trans (by linarith [δpos])).trans δsmall
  obtain ⟨seeds₁,last,lastPos,buy⟩:=priced
  refine ⟨seeds₁,last,lastPos,?_⟩
  intro requested requestedPos
  obtain ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,fees,run,curvature⟩:=
    buy requested requestedPos
  refine ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,run,?_⟩
  have signed:=MeasuredQuarticTerminalRun.full_rank_quartic_iteration (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
    (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    j₀ basis₀ met eb href solve hs rangeχ marked imm rad geom rot hd hsf hds hw chart charts
    laws bodies r tol fits orbit recovery rank compact mass requestCaps initialCaps guard gpos
    L α₀ cap₂ axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost
    history componentCaps base μpos μone guarded early stageOrder run fees
  exact quote.run_of_full_rank_with_row_prices (keepRows:=keepRows) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    (chosenSeeds:=seeds₁) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα positive isHaar
    compact mass cash tol ht within requestCaps initialCaps guard gpos shapeOrder paidGrade
    fixedCost history componentCaps comparison velocity ordinary allStages firstFlight bill Λ entry₀ H maxμ
    entryOne bufferAt firstBand curvature
    μpos μcap entryPaid signed

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticRunWithJointPrices (earlyCost lateCost:ℝ)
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
      InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) shapeOrder earlyCost lateCost ∧
        ∀ flight:ℕ→ℝ,(∀ j,0<flight j) → flight 0=firstFlight →
            ∃ rowCost inverseCost : ℕ→ℝ,
              rowCost 0=max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0=quote.K ∧
              quote.QuarticStagesSelectingWithJointPrices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
                (useAngle:=fun _ _=>MaterialAngularScales sampleAll r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
                (terminalWidth:=terminalWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl)
                (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q) (seeds:=chosenSeeds)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
                (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
                installedHeight.1 requestCaps guard positive starts L α₀ flight

include hh rawSmooth in
/-- Evaluate the curvature receipt on the doors of the selected run. Its first
flight uses the prepaid entry, and every positive flight uses the refined budget. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.run_of_full_rank_with_joint_prices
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
    (L α₀:ℝ) (hα:0<α₀)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (gpos:0<guard)
    (shapeOrder paidGrade:ℕ) (fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) (comparison velocity:ℕ→ℝ≥0)
    (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (covers:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      max 1 (J₀+513)≤shapeOrder)
    (curvature:∀ runDoors:∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) shapeOrder bill H)
    (μpos:0<A*totalRatio τ schedule) (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (run:FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      j₀ basis₀ met eb chart laws bodies r tol requestCaps initialCaps guard gpos
      L α₀ shapeOrder paidGrade fixedCost history componentCaps) :
    quote.QuarticRunWithJointPrices (earlyCost:=bill) (lateCost:=H) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds) (charge:=charge) (fund:=fund) (τ:=τ)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      firstFlight requestCaps initialCaps guard gpos L α₀ shapeOrder paidGrade fixedCost history componentCaps := by
  obtain ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,signed⟩:=run
  refine ⟨runDoors,correction,heightOk,first,paidCap,capBound,starts,windows,columns,curvature runDoors,?_⟩
  intro flight flightPos sameFlight
  obtain ⟨rowCost,inverseCost,firstRow,firstInverse,stages⟩ := quote.quartic_iterations_with_joint_prices (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names)
          (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray)
          (q:=q) (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (fund:=fund) (cap:=paidCap) (τ:=τ) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα heightOk.1
    positive isHaar compact mass cash tol ht within requestCaps guard gpos starts signed
    columns flight flightPos comparison velocity ordinary allStages bill Λ entry₀ H maxμ entryOne bufferAt
    (by simpa only [sameFlight] using firstBand) (fun i center y hy k hk=>curvature runDoors i center y hy k (hk.trans covers)) μpos μcap entryPaid
  exact ⟨rowCost,inverseCost,firstRow,firstInverse,stages true⟩

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticWindowsWithJointPrices (earlyCost lateCost:ℝ)
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (firstFlight:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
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
          quote.QuarticRunWithJointPrices (earlyCost:=earlyCost) (lateCost:=lateCost) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            firstFlight requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

include hh rawSmooth in
/-- Use the funded seed, width and curvature receipts returned by the original
history to realize the selected material quote on every correction stage. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_priced_history_with_joint_prices
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol)
    (cap₂:ℝ) (guarded:guard≤cap₂) (early:OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂)
    (stageOrder:∀ stage,firstMeasuredFeedbackOrder blocks paidGrade stage=
      quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage))
    (covers:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      max 1 (J₀+513)≤shapeOrder)
    (priced:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
        (hα:=initialCaps) (guard:=guard) (hg:=gpos) (U:=U) (names:=names) (rooms:=rooms)
        j₀ basis₀ href imm solve hd hsf hds hw chart charts tol tol L α₀ axisCost initialCost
        shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost history componentCaps
        strength τ schedule A price η u pl shapeOrder bill H) :
    quote.QuarticWindowsWithJointPrices (earlyCost:=bill) (lateCost:=H) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      firstFlight requestCaps initialCaps guard gpos L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps := by
  obtain ⟨orbit,recovery,rank,_⟩:=sampling
  have fits:tol≤r:=
    (within.trans (by linarith [δpos])).trans δsmall
  obtain ⟨seeds₁,last,lastPos,buy⟩:=priced
  refine ⟨seeds₁,last,lastPos,?_⟩
  intro requested requestedPos
  obtain ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,fees,run,curvature⟩:=
    buy requested requestedPos
  refine ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,run,?_⟩
  have signed:=MeasuredQuarticTerminalRun.full_rank_quartic_iteration (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
    (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    j₀ basis₀ met eb href solve hs rangeχ marked imm rad geom rot hd hsf hds hw chart charts
    laws bodies r tol fits orbit recovery rank compact mass requestCaps initialCaps guard gpos
    L α₀ cap₂ axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost
    history componentCaps base μpos μone guarded early stageOrder run fees
  exact quote.run_of_full_rank_with_joint_prices (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    (chosenSeeds:=seeds₁) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα positive isHaar
    compact mass cash tol ht within requestCaps initialCaps guard gpos shapeOrder paidGrade
    fixedCost history componentCaps comparison velocity ordinary allStages firstFlight bill Λ entry₀ H maxμ
    entryOne bufferAt firstBand covers curvature
    μpos μcap entryPaid signed

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_priced_history_with_orders
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol)
    (cap₂:ℝ) (guarded:guard≤cap₂) (early:OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂)
    (stageOrder:∀ stage,firstMeasuredFeedbackOrder blocks paidGrade stage=
      quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage))
    (priced:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
        (hα:=initialCaps) (guard:=guard) (hg:=gpos) (U:=U) (names:=names) (rooms:=rooms)
        j₀ basis₀ href imm solve hd hsf hds hw chart charts tol tol L α₀ axisCost initialCost
        shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost history componentCaps
        strength τ schedule A price η u pl (max 1 (J₀+513)) bill H) :
    quote.QuarticWindowsWithOrders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      firstFlight requestCaps initialCaps guard gpos L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps := by
  obtain ⟨orbit,recovery,rank,_⟩:=sampling
  have fits:tol≤r:=
    (within.trans (by linarith [δpos])).trans δsmall
  obtain ⟨seeds₁,last,lastPos,buy⟩:=priced
  refine ⟨seeds₁,last,lastPos,?_⟩
  intro requested requestedPos
  obtain ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,fees,run,curvature⟩:=
    buy requested requestedPos
  refine ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,run,?_⟩
  have signed:=MeasuredQuarticTerminalRun.full_rank_quartic_iteration (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
    (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    j₀ basis₀ met eb href solve hs rangeχ marked imm rad geom rot hd hsf hds hw chart charts
    laws bodies r tol fits orbit recovery rank compact mass requestCaps initialCaps guard gpos
    L α₀ cap₂ axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost
    history componentCaps base μpos μone guarded early stageOrder run fees
  exact quote.run_of_full_rank_with_orders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    (chosenSeeds:=seeds₁) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα positive isHaar
    compact mass cash tol ht within requestCaps initialCaps guard gpos shapeOrder paidGrade
    fixedCost history componentCaps comparison velocity ordinary allStages firstFlight bill Λ entry₀ H maxμ
    entryOne bufferAt firstBand curvature
    μpos μcap entryPaid signed

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.windows_of_priced_history
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (allStages:anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1)
      (γ/2) scalar)
    (firstFlight bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+firstFlight) Λ entry₀ H maxμ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (μcap:A*totalRatio τ schedule≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀)
    (sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol)
    (cap₂:ℝ) (guarded:guard≤cap₂) (early:OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂)
    (stageOrder:∀ stage,firstMeasuredFeedbackOrder blocks paidGrade stage=
      quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage))
    (priced:let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
        (hα:=initialCaps) (guard:=guard) (hg:=gpos) (U:=U) (names:=names) (rooms:=rooms)
        j₀ basis₀ href imm solve hd hsf hds hw chart charts tol tol L α₀ axisCost initialCost
        shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost history componentCaps
        strength τ schedule A price η u pl (max 1 (J₀+513)) bill H) :
    quote.QuarticWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      firstFlight requestCaps initialCaps guard gpos L α₀ axisCost initialCost shapeOrder paidGrade
      upper lower stageCost columnCost fixedCost history componentCaps := by
  obtain ⟨orbit,recovery,rank,_⟩:=sampling
  have fits:tol≤r:=
    (within.trans (by linarith [δpos])).trans δsmall
  obtain ⟨seeds₁,last,lastPos,buy⟩:=priced
  refine ⟨seeds₁,last,lastPos,?_⟩
  intro requested requestedPos
  obtain ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,fees,run,curvature⟩:=
    buy requested requestedPos
  refine ⟨base,capBase,one,half,tables,widths,p,e,allWidths,pulse,terminal,ratio,lastBound,run,?_⟩
  have signed:=MeasuredQuarticTerminalRun.full_rank_quartic_iteration (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
    (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    j₀ basis₀ met eb href solve hs rangeχ marked imm rad geom rot hd hsf hds hw chart charts
    laws bodies r tol fits orbit recovery rank compact mass requestCaps initialCaps guard gpos
    L α₀ cap₂ axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost
    history componentCaps base μpos μone guarded early stageOrder run fees
  exact quote.run_of_full_rank (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (strength:=strength) (τ:=τ) (A:=A) (price:=price) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    (chosenSeeds:=seeds₁) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα positive isHaar
    compact mass cash tol ht within requestCaps initialCaps guard gpos shapeOrder paidGrade
    fixedCost history componentCaps comparison velocity ordinary allStages firstFlight bill Λ entry₀ H maxμ
    entryOne bufferAt firstBand curvature
    μpos μcap entryPaid signed

end QuarticStageWindows

def OriginalTerminalTemplates.Anchors.QuarticMaterialInstallation
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (tolerance:ℝ) (tolPos:0<tolerance) (shapeOrder:ℕ) : Prop :=
    let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart j₀ basis₀
      (fun i x => (fields.2.1 i x).2) fields.1 rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (tolerance/4) (completePacketOutputBound_pos _ _).le (div_pos tolPos (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tolerance cap₂ ∧
      ∃ L α roomCap : ℝ,0<L ∧ 0<α ∧ 0<roomCap ∧ roomCap≤1 ∧ roomCap≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤roomCap → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
         quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hdebit ε (fun k:Fin bCount=>prefixRatio t k.castSucc) (prefixRatio t (Fin.last bCount)) (totalRatio τ t) held).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧
            anchors.QuarticMaterialWindows (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ) (charge:=charge) (fund:=fund)
              tolerance initial hp room positive L α
              axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

/-- Use the signed windows bought for this particular installation to price all
positive stages of its actual Gaussian rooms. -/
theorem OriginalTerminalTemplates.Anchors.quartic_material_installation
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (tolerance:ℝ) (tolPos:0<tolerance) (shapeOrder:ℕ) (within:tolerance≤δ₁/8)
    (rangeχ:∀ h,range (χ h)⊆Icc 0 1) (marked:∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (positive:∀ v:Vg,v≠0→0<met v v) (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (purchased:OriginalQuarticGaussianInstallation (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s)
      (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
      href imm solve hd hflag hsite charts r tolerance tolPos shapeOrder) :
    anchors.QuarticMaterialInstallation (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height)
      (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
      href imm solve hd hflag hsite charts tolerance tolPos shapeOrder := by
  obtain ⟨earlyPaid,cap₂,pos₂,one₂,early,L,α,roomCap,hL,hα,roomPos,roomOne,capBound,buy⟩:=
    purchased
  refine ⟨earlyPaid,cap₂,pos₂,one₂,early,L,α,roomCap,hL,hα,roomPos,roomOne,capBound,?_⟩
  intro room hroom small comparison velocity
  obtain ⟨blocks,ordinary,high,orders,metricCap,metricPos,metricPaid,byRequest⟩:=
    buy room hroom small comparison velocity
  refine ⟨blocks,ordinary,high,orders,metricCap,metricPos,metricPaid,?_⟩
  intro request req initial initialPos G
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,byStrength⟩:=byRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held hheld
  obtain ⟨axis,xp,initialCost,initBound,upper,lower,hl,stages,hst,column,hc,
    fund,hfund,hist,fees,bill,bp,byCap⟩:=byStrength held hheld
  refine ⟨axis,xp,initialCost,initBound,upper,lower,hl,stages,hst,column,hc,
    fund,hfund,hist,fees,bill,bp,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,ratio,earlyBound,t,ht,maxA,positiveA,bounded,one,fee,hfee,respond⟩:=
    byCap ratioCap ratioPos amplitudeCap ampPos
  refine ⟨τ,hτ,ratio,earlyBound,t,ht,maxA,positiveA,bounded,one,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,μpos,μone,windows⟩:=respond A hA
  refine ⟨η,hη,u,pl,μpos,μone,?_⟩
  exact anchors.material_windows_of_full_rank (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=collar) (names:=names) (rooms:=regions) (schedule:=t) (pl:=pl)
    (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts solve (hmin.trans hheld) rangeχ marked imm rad geom rot hd hflag hsite fields.1
    L α hα positive isHaar compact mass cash tolerance tolPos within initial initialPos room
    hroom axis initialCost (max shapeOrder (physicalQuarticFeedbackOrder 0
      (nativeGridFeedbackDepth n 0)+1)) G upper lower stages column bill hist fees
    comparison velocity ordinary windows

/-- Select the terminal parameter once. Its signed book and anchors precede
all shape orders, requested widths and positive correction stages. -/
theorem PreferredMeasuredGaussianProgram.signed_material_installation
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code copyWeightsₚ ε
      (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p)
        (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k=>volume) (fun _ _ k=>nativeSamplingUnitBall k) radius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
        tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
        originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p)
          (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k=>volume) (fun _ _ k=>nativeSamplingUnitBall k) radius ∧
        originalNominalKernelAllowance (qFrame:=qFrame) (q:=p) (atlas:=atlas) (g:=g) (spray:=live)
          (fields:=fields) j₀ basis₀ chart radius tolerance ∧
        originalFullRankAllowance (qFrame:=qFrame) (q:=p) (atlas:=atlas) (g:=g) (spray:=live)
          (fields:=fields) j₀ basis₀ chart tolerance ∧
        ∀ shapeOrder:ℕ,1≤shapeOrder →
          A.QuarticMaterialInstallation (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height)
            (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
            href imm solve hd hflag hsite charts tolerance hTol shapeOrder := by
  obtain ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,hr,tol,ht,fit,sampling,purchase⟩:=
    PreferredMeasuredGaussianProgram.quartic_gaussian_installation
      (j₀:=j₀) (basis₀:=basis₀) (met:=met) (eb:=eb) (chart:=chart) (hh:=hh) (seed:=seed)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g:=g) (fields:=fields) positive href imm solve rad geom hd hflag hsite charts
      unitCutoff switch ranged layer (@firsts) hn hz prices program
  obtain ⟨orbit,recover,rank,book,δ₁,hδ,small,A,within,cash⟩:=sampling
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,hr,tol,ht,fit,
    book,δ₁,hδ,small,A,within,cash,orbit,recover,rank,?_⟩
  intro shapeOrder high
  exact A.quartic_material_installation (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height)
    (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    href imm solve hd hflag hsite charts tol ht shapeOrder within ranged (fun i=>(layer i).1)
    rad geom rotation positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
    cash (purchase shapeOrder high)

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
