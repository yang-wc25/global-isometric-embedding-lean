import CriticalEmbedding.Coefficients.Shape.MeasuredTargets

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

section IndexedTerminalCells

variable {names tensor}

variable {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι»→M}
  {metric : Fibre≃L[ℝ] StrongDual ℝ Fibre} {coords : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {laws : (i:«ι»)→(nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) tensor g
    (originalCutoffBody atlas chart i))→∀ d,Measure (NativeMarkSource 96 d)}
  {bodies : (i:«ι»)→(nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) tensor g
    (originalCutoffBody atlas chart i))→∀ d,Set (NativeMarkSource 96 d)} {r:ℝ}
  (book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) tensor basis₀ chart metric coords laws bodies r)

local notation:max "shapeₗ" i:arg => (fun w : ObsHost => nominalShape basis₀ (chart i) w.1)
local notation:max "jetₗ" i:arg => (fun w : ObsHost => nominalJet basis₀ (chart i) w.1)
local notation:max "signₗ" s:arg => (if s then (1:ℝ) else -1)

/-- The pivot test uses the original radius of the same signed sheets.
The ordinary case records precisely the original quadratic windows. -/
def OriginalTerminalTemplates.sampledShapeWindows (holdPivot : Bool) : Prop :=
  match holdPivot with
  | false => ∀ i side room, (book.template i side room).QuadraticWindows
  | true =>
      (∀ i side room, (book.template i side room).QuadraticWindows) ∧
      (∀ i side room, (book.template i side room).ShapePivotRadius (2*r)) ∧
      ∀ i, ContinuousOn (shapeₗ i) (roomShell basis₀ chart i)

#print axioms OriginalTerminalTemplates.sampledShapeWindows

/-- The outer templates are retained at their purchased radius. No cell,
measure, observer window or address is selected again. -/
def OriginalTerminalTemplates.restrictHalf (positive : 0 < r) :
    OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart metric coords laws bodies (r/2) where
  rooms := book.rooms
  cover := book.cover
  margin := fun i side room => (half_le_self positive.le).trans (book.margin i side room)
  template := fun i side room =>
    (book.template i side room).smaller (r/2) (half_pos positive) (half_le_self positive.le)

def OriginalTerminalTemplates.originalOuterShell : Prop :=
  ∃ R₀ : ℝ, ∃ hR₀ : 0 < R₀,
    ∃ large : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart metric coords laws bodies R₀,
      r = R₀/2 ∧ HEq book (large.restrictHalf hR₀) ∧
        ∀ i side room, (large.template i side room).QuadraticWindows


/-- A finite template index together with the actual late material mark and
actual orthogonal action. The latter two determine the stem fed to the cell. -/
structure OriginalTerminalTemplates.Address (i:«ι») (side:Bool) where
  room : book.rooms i side
  center : (book.template i side room).centers
  mark : ObsHost
  inCore : mark∈room.val.core
  action : ObsOut→L[ℝ]ObsOut
  orthogonal : action∈orthogonalOutputActions ObsOut
  selected : (⟨(mark,action),inCore,orthogonal⟩ : room.val.core ×ˢ orthogonalOutputActions ObsOut)∈
    (book.template i side room).window center

variable {i:«ι»} {side:Bool}
local notation:max "tmpl" a:arg => book.template i side (OriginalTerminalTemplates.Address.room a)
local notation:max "sourceₗ" a:arg => (tmpl a).source (OriginalTerminalTemplates.Address.center a).val
local notation:max "cellₗ" a:arg => (tmpl a).cell (OriginalTerminalTemplates.Address.center a)
local notation:max "sheetₗ" a:arg =>
  (⟨(OriginalTerminalTemplates.Address.center a).val.val.1,
     (OriginalTerminalTemplates.Address.room a).val.subset (OriginalTerminalTemplates.Address.center a).val.property.1⟩ :
    roomShell basis₀ chart i)
local notation:max "stemₗ" a:arg => (OriginalTerminalTemplates.Address.mark a,OriginalTerminalTemplates.Address.action a)

theorem OriginalTerminalTemplates.address_at (i:«ι») (side:Bool) (w:ObsHost)
    (inside:w∈roomShell basis₀ chart i)
    (frame:CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm ((extChartAt IM (chart i)).symm w.1.1)) :
    let fr := completeObservationMap names (Nrm ((extChartAt IM (chart i)).symm w.1.1)) frame
    ∃ a : book.Address i side,a.mark=w ∧
      outputOrbitShape (a.room.val.shape (shapeₗ i)) (a.mark,a.action)=fr.comp ((shapeₗ i) w) ∧
      outputOrbitJet (a.room.val.jet (jetₗ i)) (a.mark,a.action)=
        ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp ((jetₗ i) w) := by
  intro fr
  obtain ⟨R,hR,hit⟩ := book.cover i side w inside
  let room : book.rooms i side := ⟨R,hR⟩
  obtain ⟨O,orth,k,selected,hC,hD⟩ := (book.template i side room).select_late_pair w hit names frame
  exact ⟨⟨room,k,w,hit,O,orth,selected⟩,rfl,hC,hD⟩


/-- The action of this selected stem gives the whole output and its angular
jet in the prescribed frame at the same physical base point. -/
def OriginalTerminalTemplates.Address.readsFrame (a:book.Address i side)
    (frame:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u) : Prop :=
  let x₀ := (extChartAt IM (chart i)).symm a.mark.1.1
  let fr := completeObservationMap names (Nrm x₀) (frame x₀)
  outputOrbitShape (a.room.val.shape (shapeₗ i)) (stemₗ a)=fr.comp ((shapeₗ i) a.mark) ∧
    outputOrbitJet (a.room.val.jet (jetₗ i)) (stemₗ a)=
      ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp ((jetₗ i) a.mark)

/-- The source stored by the template at the identity action already supplies
surjectivity of this reference row. The late action is therefore determined by
the entire shape, even in the presence of repeated singular values. -/
theorem OriginalTerminalTemplates.Address.reference_onto (a:book.Address i side) :
    Surjective (a.room.val.shape (shapeₗ i) a.mark) := by
  let idMap:=ContinuousLinearMap.id ℝ ObsOut
  let basePoint:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=
    ⟨(a.mark,idMap),a.inCore,fun _=>rfl⟩
  have onto:=((book.template i side a.room).source basePoint).onto
  change Surjective (idMap.comp (a.room.val.shape (shapeₗ i) a.mark)) at onto
  simpa only [idMap,ContinuousLinearMap.id_comp] using onto

/-- Express the registered action using the two actual normal frames at the
same material point, in the original output ordering. -/
def OriginalTerminalTemplates.Address.registeredAction (a:book.Address i side)
    (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u) : ObsOut≃ₗᵢ[ℝ]ObsOut :=
  let R:=a.room.val
  let p:=R.base a.mark
  completeObservationOutputEquiv names names (Nrm p) (R.frame p) (frames p)

theorem OriginalTerminalTemplates.Address.action_eq_registered (a:book.Address i side)
    (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
    (reads:a.readsFrame book frames) :
    a.action=(a.registeredAction book frames).toContinuousLinearEquiv.toContinuousLinearMap := by
  let R:=a.room.val
  let p:=R.base a.mark
  let x:=(extChartAt IM (chart i)).symm a.mark.1.1
  have material:p=x:=R.same a.mark a.inCore a.mark (by simpa only [dist_self] using R.positive.le)
  have row:a.action.comp (R.shape (shapeₗ i) a.mark)=
      (completeObservationMap names (Nrm x) (frames x)).comp ((shapeₗ i) a.mark):=reads.1
  rw [←material] at row
  have moved:=(completeObservation_output_pair names names (Nrm p) (R.frame p) (frames p)
    ((shapeₗ i) a.mark) ((jetₗ i) a.mark)).1
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨q,rfl⟩:=a.reference_onto book v
  exact congrArg (fun T:Fibre→L[ℝ]ObsOut=>T q) (row.trans moved.symm)

/-- The weak read of the nominated covector at the live action is bounded
by its physical image. Only the registered spare coordinates of the old
frame are used, so the estimate is independent of the ordinary gains. -/
theorem OriginalTerminalTemplates.Address.weak_read_at_registered
    (a:book.Address i side) (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
    (reads:a.readsFrame book frames) {n₁ p₁:ℕ} (F₀:OldFrame n₁ p₁ qFrame)
    (spare:∀ k:Rnormal,F₀.kind (names.symm (.inr (.inr k)))≠.ordinary)
    (F₁:ObsOut→L[ℝ]Target) (phys:∀ v:ObsOut,‖terminalNonordinaryProjection F₀ v‖≤‖F₁ v‖)
    (cov:StrongDual ℝ ObsOut) :
    ‖nativeWeakOutputRead names (cov.comp a.action)‖≤‖F₁ ((InnerProductSpace.toDual ℝ ObsOut).symm cov)‖ := by
  let v:ObsOut:=(InnerProductSpace.toDual ℝ ObsOut).symm cov
  let z:=terminalNonordinaryProjection F₀ v
  have agrees (k:Rnormal):z (names.symm (.inr (.inr k)))=v (names.symm (.inr (.inr k))):=by
    let slot:=names.symm (.inr (.inr k))
    have read:=terminalNonordinaryProjection_coordinate F₀ v slot
    rw [if_neg (spare k),mul_one] at read
    simpa only [z,EuclideanSpace.basisFun_inner] using read
  let p:=a.room.val.base a.mark
  have weak:=completeObservationOutputEquiv_weak_read_bound names names (Nrm p) (a.room.val.frame p)
    (frames p) cov z agrees
  rw [a.action_eq_registered book frames reads]
  exact weak.trans (phys v)


def OriginalTerminalTemplates.Address.physicalAt (a:book.Address i side) (x:M)
    (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frame:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u) (v:Fibre) : Prop :=
  a.readsFrame book frame ∧ ∃ old:Old x,stressMetricForm g x old old=1 ∧ old∈kernel ∧
    a.mark=(stamp,originalChartTensorEquiv tensor hx old) ∧
    ‖v-originalChartTensorEquiv tensor hx old‖<r

/-- Local perturbations keep the selected center and the literal stem.
All members of the stress ball use the same law and the same full measured jet. -/
def OriginalTerminalTemplates.Address.Box (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (v:Fibre) (d:ℝ) : Prop :=
  0<d ∧ Metric.ball y d⊆N.domain ∧
  ∀ z∈Metric.ball y d,let sample := (stemₗ a,(N.row z,fderiv ℝ N.row z))
    (cellₗ a).works tensor metric coords (sourceₗ a) (laws i (sheetₗ a) (cellₗ a).d)
      (bodies i (sheetₗ a) (cellₗ a).d) sample ∧
    ∀ v'∈Metric.ball v d,∀ scale:ℝ,0≤scale → scale≤r →
      ∀ t∈bodies i (sheetₗ a) (cellₗ a).d,
        r<(cellₗ a).sampledStress tensor (sourceₗ a).chart sample v' (signₗ side) scale t

theorem OriginalTerminalTemplates.Address.open_box (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (inside:y∈N.domain)
    (v:Fibre) (nearStress:‖v-a.mark.2‖<r)
    (nearJet : _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (outputOrbitShape (a.room.val.shape (shapeₗ i)) (stemₗ a),
       outputOrbitJet (a.room.val.jet (jetₗ i)) (stemₗ a))<r) :
    ∃ d:ℝ,a.Box book N y v d := by
  let T := tmpl a
  let z₀ : a.room.val.core ×ˢ orthogonalOutputActions ObsOut := ⟨stemₗ a,a.inCore,a.orthogonal⟩
  let nominal := (outputOrbitShape (a.room.val.shape (shapeₗ i)) z₀,
    outputOrbitJet (a.room.val.jet (jetₗ i)) z₀)
  let jet := fun z : Model => (N.row z,fderiv ℝ N.row z)
  have smooth := N.rowSmooth.contDiffAt (N.openDomain.mem_nhds inside)
  have first := (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
    (N.openDomain.mem_nhds inside)
  have «near» : ∀ᶠ z in 𝓝 y,z∈N.domain ∧ jet z∈Metric.ball nominal r :=
    (N.openDomain.mem_nhds inside).inter ((smooth.continuousAt.prodMk first.continuousAt)
      (Metric.isOpen_ball.mem_nhds nearJet))
  obtain ⟨b₁,bpos,sub⟩ := Metric.mem_nhds_iff.mp «near»
  let d := min b₁ (r-‖v-a.mark.2‖)
  have hd : 0<d := lt_min bpos (sub_pos.mpr nearStress)
  have paid := (T.paid a.center).2.2.2.2.2.2 z₀ a.selected (stemₗ a)
    (by simpa using T.positive.le)
  have within : Metric.ball y d⊆Metric.ball y b₁ := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨d,hd,fun _ hz=>(sub (within hz)).1,?_⟩
  intro z hz sample
  have clos := max_lt_iff.mp (show max (_root_.Dist.dist (N.row z) nominal.1)
    (_root_.Dist.dist (fderiv ℝ N.row z) nominal.2)<r from (sub (within hz)).2)
  have test := paid (N.row z) (measuredOperatorDistance.mp clos.1.le)
    (fderiv ℝ N.row z) (measuredOperatorDistance.mp clos.2.le)
  have applyTest (q:Fibre) (hq:‖q-a.mark.2‖≤r) :=
    test q (by
      change ‖q-(a.room.val.stress (shapeₗ i) Prod.snd T.null a.mark:Fibre)‖≤r
      rwa [a.room.val.stress_eq _ _ T.null _ a.inCore])
      (signₗ side) (by simpa using T.positive.le)
  refine ⟨(applyTest a.mark.2 (by simpa using T.positive.le)).1,?_⟩
  intro q hq
  have step : _root_.Dist.dist q v<r-‖v-a.mark.2‖ :=
    (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
  have close : _root_.Dist.dist q a.mark.2<r := by
    have tri := dist_triangle q v a.mark.2
    rw [dist_eq_norm v a.mark.2] at tri
    linarith
  exact (applyTest q (by simpa only [dist_eq_norm] using close.le)).2

include hh rawSmooth in
/-- The chart is evaluated in its actual terminal frame. A closed pulse
representative supplies the original mark, and the unchanged complete model pair
puts this reached chart inside the chosen indexed perturbation box. -/
theorem OriginalTerminalTemplates.reached_box_with_frame
    (a:M) (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (materialCore:Set M) (inside:materialCore⊆(extChartAt IM (chart i)).source)
    (center y:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x:M) (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx:x∈materialCore) (old:Old x)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (atN:y∈N.domain) (v:Fibre)
    (inShell:((terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor (inside mx) old):ObsHost)
      ∈roomShell basis₀ chart i)
    (stressNear:‖v-originalChartTensorEquiv tensor (inside mx) old‖<r)
    («near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ (chart i) a center y)<r) :
    ∃ addr:book.Address i side,addr.mark=(terminalMark (chart i) terminalWidth x,
      originalChartTensorEquiv tensor (inside mx) old) ∧ addr.readsFrame book (seeds.basis a) ∧
      ∃ d:ℝ,addr.Box book N y v d := by
  let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor (inside mx) old)
  let x₀ := (extChartAt IM (chart i)).symm w.1.1
  obtain ⟨addr,selected,hC,hJ⟩ := book.address_at i side w inShell (seeds.basis a x₀)
  obtain ⟨d,paid⟩ := addr.open_box book N y atN v (by simpa only [selected] using stressNear) (by
    have equation := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
      (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      tensor basis₀ i (chart i) a (charts i) materialCore inside center y hy solve hs rangeχ marked imm rad
      geom rot hd hflag hsite smooth x actual mx old
    rw [hC,hJ,←equation]
    exact «near»)
  refine ⟨addr,selected,?_,d,paid⟩
  unfold OriginalTerminalTemplates.Address.readsFrame
  simpa only [selected] using And.intro hC hJ

include hh rawSmooth in
/-- Forget the two explicit operator identities while keeping the same address and box. -/
theorem OriginalTerminalTemplates.reached_box
    (a:M) (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (materialCore:Set M) (inside:materialCore⊆(extChartAt IM (chart i)).source)
    (center y:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x:M) (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx:x∈materialCore) (old:Old x)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (atN:y∈N.domain) (v:Fibre)
    (inShell:((terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor (inside mx) old):ObsHost)
      ∈roomShell basis₀ chart i)
    (stressNear:‖v-originalChartTensorEquiv tensor (inside mx) old‖<r)
    («near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ (chart i) a center y)<r) :
    ∃ addr:book.Address i side,addr.mark=(terminalMark (chart i) terminalWidth x,
      originalChartTensorEquiv tensor (inside mx) old) ∧ ∃ d:ℝ,addr.Box book N y v d := by
  obtain ⟨addr,hw,_,d₁,box⟩ := book.reached_box_with_frame (side:=side) (terminalWidth:=terminalWidth)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth)
    a charts materialCore inside center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    x actual mx old N atN v inShell stressNear «near»
  exact ⟨addr,hw,d₁,box⟩

/-- A finite family of possible material stems is fixed in each purchased
room. The smaller radius is used to locate the anchors only. The cell
guard, tested stress tolerance, angular radius and laws remain those of
the original template. -/
structure OriginalTerminalTemplates.Anchors (δ₁:ℝ) (positive:0<δ₁) (small:δ₁≤r) where
  family : ∀ i side (R:book.rooms i side),((book.template i side R).smaller δ₁ positive small).AnchoredFamily

theorem OriginalTerminalTemplates.has_anchors (δ₁:ℝ) (positive:0<δ₁) (small:δ₁≤r) :
    Nonempty (book.Anchors δ₁ positive small) :=
  ⟨⟨fun i side R=>Classical.choice (((book.template i side R).smaller δ₁ positive small).anchored_family)⟩⟩

section FixedIndexedStems

variable {book} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)

abbrev OriginalTerminalTemplates.Anchors.Label (i:«ι») (side:Bool) :=
  Σ R:book.rooms i side,Fin (anchors.family i side R).count

local notation:max "anchorFam" l₁:arg => anchors.family _ _ (Sigma.fst l₁)
local notation:max "anchorHost" l₁:arg => (l₁.1.val.core ×ˢ orthogonalOutputActions ObsOut)

def OriginalTerminalTemplates.Anchors.matched (l:anchors.Label i side) (z:anchorHost l)
    (member:z∈(anchorFam l).window l.2) : book.Address i side :=
  {room:=l.1,center:=(anchorFam l).index l.2,mark:=z.val.1,inCore:=z.property.1,
   action:=z.val.2,orthogonal:=z.property.2,selected:=(anchorFam l).inside l.2 member}

def OriginalTerminalTemplates.Anchors.frozen (l:anchors.Label i side) : book.Address i side :=
  anchors.matched l ((anchorFam l).anchor l.2) ((anchorFam l).at_anchor l.2)

/-- One of the fixed labels matches the entire actual physical pair.
The late action is retained as the reference point of the perturbation. -/
theorem OriginalTerminalTemplates.Anchors.select (i:«ι») (side:Bool) (w:ObsHost)
    (inShell:w∈roomShell basis₀ chart i)
    (frames:(x:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) :
    ∃ l:anchors.Label i side,∃ z:anchorHost l,∃ member:z∈(anchorFam l).window l.2,
      (anchors.matched l z member).mark=w ∧ (anchors.matched l z member).readsFrame book frames := by
  obtain ⟨R,inRooms,inRoom⟩ := book.cover i side w inShell
  let entry : book.rooms i side := ⟨R,inRooms⟩
  let A := anchors.family i side entry
  obtain ⟨action,orth,l,close,value,jet⟩ :=
    A.select_late_pair w inRoom names (frames ((extChartAt IM (chart i)).symm w.1.1))
  let z : R.core ×ˢ orthogonalOutputActions ObsOut := ⟨(w,action),inRoom,orth⟩
  have member : z∈A.window l := close (Metric.mem_closedBall_self A.positive.le)
  exact ⟨⟨entry,l⟩,z,member,rfl,value,jet⟩

/-- A prescribed spatial ball is licensed when the complete row and its
derivative stay in the original cell tube on that ball. The stress ball
is centered at the live material stress of the same anchor. -/
theorem OriginalTerminalTemplates.Anchors.frozen_box_on_ball (l:anchors.Label i side)
    (live:anchorHost l) (member:live∈(anchorFam l).window l.2)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (s:ℝ) (hs:0<s) (small:s≤r)
    (inside:Metric.ball y s⊆N.domain)
    («near»:∀ z∈Metric.ball y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (outputOrbitShape (l.1.val.shape (shapeₗ i)) live.val,
       outputOrbitJet (l.1.val.jet (jetₗ i)) live.val)≤r) :
    (anchors.frozen l).Box book N y live.val.1.2 s := by
  let A := anchorFam l
  let T := book.template i side l.1
  have stemNear : _root_.Dist.dist (A.stem l.2) live.val≤r :=
    (A.stem_near l.2 live member).le.trans (by linarith only [δpos,δsmall])
  have paid := (T.paid (A.index l.2)).2.2.2.2.2.2 live (A.inside l.2 member) (A.stem l.2) stemNear
  refine ⟨hs,inside,?_⟩
  intro z hz sample
  have clos := max_le_iff.mp (show max
    (_root_.Dist.dist (N.row z) (outputOrbitShape (l.1.val.shape (shapeₗ i)) live.val))
    (_root_.Dist.dist (fderiv ℝ N.row z) (outputOrbitJet (l.1.val.jet (jetₗ i)) live.val))≤r from «near» z hz)
  have test := paid (N.row z) (measuredOperatorDistance.mp clos.1)
    (fderiv ℝ N.row z) (measuredOperatorDistance.mp clos.2)
  have read (q:Fibre) (hq:‖q-live.val.1.2‖≤r) :=
    test q (by
      change ‖q-(l.1.val.stress (shapeₗ i) Prod.snd T.null live.val.1:Fibre)‖≤r
      rwa [l.1.val.stress_eq _ _ T.null _ live.property.1])
      (signₗ side) (by simpa using T.positive.le)
  refine ⟨(read live.val.1.2 (by simpa using T.positive.le)).1,?_⟩
  intro q hq
  exact (read q (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hq).le.trans small)).2

/-- The mark fed to every column in this box is the fixed anchor.
Each occurrence of the stress perturbation is compared with the live
material stress to which the complete pair was matched. -/
theorem OriginalTerminalTemplates.Anchors.frozen_open_box (l:anchors.Label i side)
    (z₀:anchorHost l) (member:z₀∈(anchorFam l).window l.2)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (atN:y∈N.domain)
    (v:Fibre) (nearStress:‖v-z₀.val.1.2‖<r)
    (nearJet:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
       (outputOrbitShape (l.1.val.shape (shapeₗ i)) z₀.val,
        outputOrbitJet (l.1.val.jet (jetₗ i)) z₀.val)<r) :
    ∃ t:ℝ,(anchors.frozen l).Box book N y v t := by
  let A := anchorFam l
  let T := book.template i side l.1
  let nominal := (outputOrbitShape (l.1.val.shape (shapeₗ i)) z₀.val,
    outputOrbitJet (l.1.val.jet (jetₗ i)) z₀.val)
  let jet := fun z:Model=>(N.row z,fderiv ℝ N.row z)
  have sm := N.rowSmooth.contDiffAt (N.openDomain.mem_nhds atN)
  have first := (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
    (N.openDomain.mem_nhds atN)
  have close : ∀ᶠ z in 𝓝 y,z∈N.domain ∧ jet z∈Metric.ball nominal r :=
    (N.openDomain.mem_nhds atN).inter
      ((sm.continuousAt.prodMk first.continuousAt) (Metric.isOpen_ball.mem_nhds nearJet))
  obtain ⟨h,hpos,within⟩ := Metric.mem_nhds_iff.mp close
  let t := min h (r-‖v-z₀.val.1.2‖)
  have ht : 0<t := lt_min hpos (sub_pos.mpr nearStress)
  have sub : Metric.ball y t⊆Metric.ball y h := Metric.ball_subset_ball (min_le_left _ _)
  have stemNear : _root_.Dist.dist (A.stem l.2) z₀.val≤r :=
    (A.stem_near l.2 z₀ member).le.trans (by linarith only [δpos,δsmall])
  have gate := (T.paid (A.index l.2)).2.2.2.2.2.2 z₀ (A.inside l.2 member) (A.stem l.2) stemNear
  refine ⟨t,ht,fun _ hz=>(within (sub hz)).1,?_⟩
  intro z hz sample
  have «near» := max_lt_iff.mp (show max (_root_.Dist.dist (N.row z) nominal.1)
    (_root_.Dist.dist (fderiv ℝ N.row z) nominal.2)<r from (within (sub hz)).2)
  have test := gate (N.row z) (measuredOperatorDistance.mp «near».1.le)
    (fderiv ℝ N.row z) (measuredOperatorDistance.mp «near».2.le)
  have read (q:Fibre) (hq:‖q-z₀.val.1.2‖≤r) :=
    test q (by
      change ‖q-(l.1.val.stress (shapeₗ i) Prod.snd T.null z₀.val.1:Fibre)‖≤r
      rwa [l.1.val.stress_eq _ _ T.null _ z₀.property.1])
      (signₗ side) (by simpa using T.positive.le)
  refine ⟨(read z₀.val.1.2 (by simpa using T.positive.le)).1,?_⟩
  intro q hq
  have step : _root_.Dist.dist q v<r-‖v-z₀.val.1.2‖ :=
    (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
  have tri := dist_triangle q v z₀.val.1.2
  rw [dist_eq_norm q z₀.val.1.2,dist_eq_norm v z₀.val.1.2] at tri
  exact (read q (by linarith only [step,tri])).2

/-- The live comparison and the frozen polynomial stem have separate
fields. The original full row is read in the live frame, and only the
fixed anchor enters the integrand of the new menu. -/
def OriginalTerminalTemplates.Anchors.Hit (l:anchors.Label i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (x:M)
    (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u) (v:Fibre) : Prop :=
  ∃ z:anchorHost l,∃ member:z∈(anchorFam l).window l.2,
    (anchors.matched l z member).physicalAt book x hx stamp kernel frames v ∧
    ∃ t:ℝ,(anchors.frozen l).Box book N y v t

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_hit
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center y:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {p | χ h p=1})
    (imm:∀ p,Injective (mfderiv IM 𝓘(ℝ,Amb) f p)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x:M) (hx:x∈(extChartAt IM (chart i)).source)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x) (old:Old x)
    (unit:stressMetricForm g x old old=1) (ker:old∈actualAngularKernel terminalWidth x)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (atN:y∈N.domain) (v:Fibre)
    (inShell:((terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old):ObsHost)
      ∈roomShell basis₀ chart i)
    (stressNear:‖v-originalChartTensorEquiv tensor hx old‖<r)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ (chart i) a center y)<r) :
    ∃ l:anchors.Label i side,anchors.Hit l N y x hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) v := by
  let w:ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
  obtain ⟨l,z₀,mem,atOld,carried⟩ := anchors.select i side w inShell (seeds.basis a)
  let adr := anchors.matched l z₀ mem
  have inside:({x}:Set M)⊆(extChartAt IM (chart i)).source := by
    intro z hz
    simpa only [mem_singleton_iff.mp hz] using hx
  have model := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
    (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) {x} inside center y hy solve hs rangeχ marked imm rad geom rot
    hd hflag hsite smooth x actual (mem_singleton x) old
  let realPair := fun w:ObsHost =>
    let x₁ := (extChartAt IM (chart i)).symm w.1.1
    let fr := completeObservationMap names (Nrm x₁) (seeds.basis a x₁)
    (fr.comp ((shapeₗ i) w),((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp ((jetₗ i) w))
  have identity : (outputOrbitShape (l.1.val.shape (shapeₗ i)) z₀.val,
      outputOrbitJet (l.1.val.jet (jetₗ i)) z₀.val)=realPair adr.mark :=
    Prod.ext carried.1 carried.2
  have «matches» := identity.trans ((congrArg realPair atOld).trans model.symm)
  have close : ‖v-z₀.val.1.2‖<r := by
    change ‖v-adr.mark.2‖<r
    rw [atOld]
    exact stressNear
  obtain ⟨t,box⟩ := anchors.frozen_open_box l z₀ mem N y atN v close (by rw [«matches»]; exact «near»)
  exact ⟨l,z₀,mem,⟨carried,old,unit,ker,atOld,stressNear⟩,t,box⟩

end FixedIndexedStems

end IndexedTerminalCells

include hh in
/-- For every material point and original unit stress, the actual smoothed
map uses a cell from the prepaid signed book. A narrower analytic tolerance
is allowed without changing the cell's signed margin or source measure. -/
theorem original_smoothed_orbit_cells
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r tol : ℝ) (posTol : 0<tol) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let price := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀ (fun h x => (fields.2.1 h x).2)
      smooth rawSmooth hd hflag hsite solve.2.1 validCutoff price (tol/4)
      (completePacketOutputBound_pos _ _).le (div_pos posTol (by norm_num))
    0<early.choose ∧ ∃ last>0,∀ e : Installation.FiniteInstallationFamily.Scale,(e:ℝ)/(pulseWidth:ℝ)<early.choose → (e:ℝ)<last →
      ∀ x : M,∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
        let i := rooms.chart a
        centers i+(e:ℝ) • y=atlas.chart i x ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,
        ∀ (tested : Old x),stressMetricForm g x tested tested=1 → tested∈actualAngularKernel e x → ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        let w : ObsHost := (terminalMark (chart i) e x,originalChartTensorEquiv tensor hx tested)
        ∃ room : outputRoom basis₀ chart i, w∈room.core ∧ r≤room.margin ∧
        room.sampled tensor metric coords (fun v => nominalShape basis₀ (chart i) v.1)
          (fun v => nominalJet basis₀ (chart i) v.1) Prod.snd (fun _ => sg) (law i) (support i) r ∧
        ∀ (start : Local) (small : (e:ℝ)≤1) (stage : ℕ) (state : State),
          shapeAt₀ e a centers start small stage state tol →
          let measured := physicalShapeJetAt (smoothed₀ e a centers start small stage state) y
          room.serves tensor metric coords (fun v => nominalShape basis₀ (chart i) v.1)
            (fun v => nominalJet basis₀ (chart i) v.1) Prod.snd (fun _ => sg) (law i) (support i) r w
            measured.1 measured.2 := by
  intro validCutoff price early
  obtain ⟨last,hlast,pay⟩ := early.choose_spec.2 rooms.centers rooms.chart
    (seeds.framePrice href imm chart charts)
    (fun a _ => (seeds.framePrice_pos href imm chart charts a).le)
  refine ⟨early.choose_spec.1,last,hlast,?_⟩
  intro e ratio narrow x
  obtain ⟨a,ha,arrives⟩ := funded_polar_smoothed_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e) (blocks:=blocks)
    tensor basis₀ href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts x
  refine ⟨a,ha,?_⟩
  intro centers
  obtain ⟨y,hy,coord,atPoint,inner,inRoom⟩ := arrives centers
  let i := rooms.chart a
  let body := materialBody chart i
  have inside : body⊆(extChartAt IM (chart i)).source := originalCutoffBody_source atlas chart i (validCutoff i)
  have hc : atlas.chart i x∈Metric.closedBall (atlas.chart i a) (rooms.radius a) := by
    have rr := rooms.positive a
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [rr]) inner)
  have mx : x∈body := by
    refine ⟨atlas.chart i x,subset_tsupport _ ((rooms.supported a _ hc).2.1.trans_ne one_ne_zero),?_⟩
    rw [←coord]
    exact atPoint
  refine ⟨y,coord,inside mx,?_⟩
  intro tested unit kernel sg hsg
  let w : ObsHost := (terminalMark (chart i) e x,originalChartTensorEquiv tensor (inside mx) tested)
  obtain ⟨J,cover,paidRoom⟩ := book i sg hsg
  have available := nominalUnitChartCore_contains_terminal
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth)
    (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door) (weak:=weak) (fields:=fields)
    (radii:=width) (slopes:=historyRatesₚ) (rp:=pulseWidth) (up:=αp) (gap:=doors) (Radii:=fun _ _ => 1)
    (baseField:=B) (spray:=spray) (parameter:=q) (bounded:=fun h x => (fields.2.1 h x).2)
    (c:=chart i) (j:=tensor) g body inside x mx e tested unit kernel
  obtain ⟨room,member,hit⟩ := cover w available.1
  refine ⟨room,hit,(paidRoom room member).1,(paidRoom room member).2,?_⟩
  intro start small stage state hstate
  let measured := physicalShapeJetAt (smoothed₀ e a centers start small stage state) y
  have «near» := (inRoom start small stage state tol hstate (pay e pulseWidth ratio narrow a ha).le).le.trans fits
  exact original_reference_cell_on_terminal_jet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=e)
    tensor basis₀ metric coords i (chart i) a (charts i) body inside (centers i) y hy solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth x atPoint mx tested r sg (law i) (support i)
    room hit (paidRoom room member).2 measured.1 measured.2 «near»

theorem FiniteGaussianChartRooms.original_preferred_orbit_book
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ R>0,∀ r,0<r → r≤R → originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r := by
  let validSlot (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨R,hR,handles⟩ := FiniteGaussianChartRooms.original_signed_sampling_radius
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
    basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart
    (originalCutoffBody atlas chart) (fun i => originalCutoffBody_compact atlas chart i (validSlot i))
    (fun i => originalCutoffBody_source atlas chart i (validSlot i)) menus geom smooth hf hd hsf hds solved
    metric positive coords law haar support supports
  refine ⟨R,hR,?_⟩
  intro r hr fits i sg hsg
  obtain ⟨rooms,cover,keep⟩ := handles i sg hsg
  exact ⟨rooms,cover,keep r hr fits⟩


/-- Carry the nominated nonzero weak right through the first finite choice
of material charts, both signs, reference rooms and angular sources. All
subsequent radii use the same selected sources and measures. -/
theorem FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ R>0,∀ r,0<r → r≤R →
      ∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
        (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
        (∀ i side entry,(book.template i side entry).WeakFloor (nativeWeakOutputRead names)) ∧
        ∀ i side entry,(book.template i side entry).QuadraticWindows := by
  classical
  let shell:=fun i=>roomShell basis₀ chart i
  let sg (s:Bool):ℝ:=if s then 1 else -1
  have sign (s:Bool):sg s=1 ∨ sg s= -1:=by cases s <;> simp [sg]
  let cut (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  have data (i:«ι») := FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=tensor) g imm old regular order rawRadius κ
    jets total geometry hr hk chart (originalCutoffBody atlas chart)
    (fun i=>originalCutoffBody_compact atlas chart i (cut i))
    (fun i=>originalCutoffBody_source atlas chart i (cut i)) menus i geom smooth hf hd hsf hds solved
    names metric positive coords
  have choices (i:«ι»):∃ J:Finset (outputRoom basis₀ chart i),
      ∀ w∈shell i,∃ room∈J,w∈room.core :=
    finite_actual_reference_rooms href imm (chart i) (fun w:ObsHost=>w.1.1)
      (contDiff_fst.comp contDiff_fst) (shell i) (data i).1 (data i).2.1 names
  choose J cover using choices
  let I:=Σ i:«ι»,Bool×J i
  let packet (i:«ι»):=fun w:ObsHost=>nominalShape basis₀ (chart i) w.1
  let angular (i:«ι»):=fun w:ObsHost=>nominalJet basis₀ (chart i) w.1
  let Template (u:I) (r:ℝ):=ReferenceOutputRoom.SamplingTemplate u.2.2.val tensor metric coords
    (packet u.1) (angular u.1) Prod.snd (fun _=>sg u.2.1) (law u.1) (support u.1) r
  have pick (u:I):∃ R>0,∃ T:Template u R,T.WeakFloor (nativeWeakOutputRead names) ∧ T.QuadraticWindows :=by
    let i:=u.1
    let room:=u.2.2.val
    let dim:=original_output_dimension («D»:=«D») tensor (chart i) basis₀ names
    apply room.weak_sampling_template_with_quadratics tensor metric positive coords dim (packet i) (angular i)
      Prod.snd (fun _=>sg u.2.1) (data i).2.2.1 (data i).2.2.2.1
      continuous_snd.continuousOn continuousOn_const (nativeWeakOutputRead names) _ g
      (law i) (haar i) (support i) (supports i)
    intro w hw frame
    obtain ⟨ker,won⟩:=(data i).2.2.2.2 (sg u.2.1) (sign u.2.1) w hw frame
    refine ⟨ker,fun T=>?_⟩
    obtain ⟨l,s,stress,signEq,_,_,ind⟩:=won.output_center positive ker dim T
    exact ⟨l,s,stress,signEq,ind.ne_zero 0⟩
  choose radius positiveRadius template keep quadratics using pick
  let fee (u:I):=min (radius u) u.2.2.val.margin
  obtain ⟨R,posR,lower⟩:=positive_floor_on_finset fee
    (fun u=>lt_min (positiveRadius u) u.2.2.val.positive) Finset.univ
  refine ⟨R,posR,?_⟩
  intro r pos fit
  have below (u:I):r≤fee u:=fit.trans (lower u (Finset.mem_univ _))
  have cell (u:I):r≤radius u:=(below u).trans (min_le_left _ _)
  let book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r:=
    {rooms:=fun i _=>J i,cover:=fun i _=>cover i,
     margin:=fun i side entry=>(below ⟨i,side,entry⟩).trans (min_le_right _ _),
     template:=fun i side entry=>(template ⟨i,side,entry⟩).smaller r pos (cell _)}
  refine ⟨book,?_,?_⟩
  · intro i side entry
    let u:I:=⟨i,side,entry⟩
    exact (template u).weakFloor_smaller (nativeWeakOutputRead names) (keep u) r pos (cell u)
  · intro i side entry
    let u:I:=⟨i,side,entry⟩
    exact (template u).quadraticWindows_smaller (quadratics u) r pos (cell u)

theorem FiniteGaussianChartRooms.original_preferred_weak_templates
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ R>0,∀ r,0<r → r≤R →
      ∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
        (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
        ∀ i side entry,(book.template i side entry).WeakFloor (nativeWeakOutputRead names) := by
  obtain ⟨R,pos,paid⟩ := FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
      menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  refine ⟨R,pos,?_⟩
  intro r hr₁ small
  obtain ⟨book,floor,_⟩ := paid r hr₁ small
  exact ⟨book,floor⟩


/-- The same early tolerance works for the future, normalized kernel of
every reached shape. Its comparison is in the original material metric
and its stress perturbation stays within the signed cell radius. -/
def originalNominalKernelAllowance (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M) (r tol : ℝ) : Prop :=
  ∀ i (w : ObsHost),w∈roomShell basis₀ chart i →
    let x := (extChartAt IM (chart i)).symm w.1.1
    ∀ late : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal),
    ∀ basis : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) basis).comp (nominalShape basis₀ (chart i) w.1)
      ∀ F : Fibre→L[ℝ] ObsOut,‖F-C₁‖≤tol → ∀ v∈F.ker,nominalChartEnergy basis₀ (chart i) tensor g (w.1.1,v)=1 →
        ∃ u∈C₁.ker,nominalChartEnergy basis₀ (chart i) tensor g (w.1.1,u)=1 ∧
          (w.1,u)∈roomShell basis₀ chart i ∧ ‖v-u‖<r
/-- A single chart menu bounds the distance at which every full shaped row remains onto. -/
def originalFullRankAllowance (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M) (tol : ℝ) : Prop :=
  ∀ i,NominalFullRowRankAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) (chart i) tensor g (materialBody chart i) qFrame tol

theorem FiniteGaussianChartRooms.original_rank_recovery_and_sampling
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ tol>0,tol≤r ∧
      originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart metric coords law support r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol ∧
      originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
        (fields:=fields) tensor basis₀ chart tol := by
  classical
  obtain ⟨r,positiveR,book⟩ := FiniteGaussianChartRooms.original_preferred_orbit_book
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
    basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
    menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨δ₁,hδ,keep⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x => (fields.2.1 h x).2) (j:=tensor) g imm old href regular order rawRadius κ
    jets total geometry hr hk chart (originalCutoffBody atlas chart)
    (fun i => originalCutoffBody_compact atlas chart i (cut i))
    (fun i => originalCutoffBody_source atlas chart i (cut i)) menus geom smooth hf hd hsf hds solved
    names metric positive coords r positiveR
  refine ⟨r,positiveR,min r δ₁,lt_min positiveR hδ,min_le_left _ _,book r positiveR le_rfl,?_,?_⟩
  · intro i w hwin x late basis nominal F «near» v null unit
    exact (keep i).2 w hwin late basis F («near».trans (min_le_right _ _)) v null unit
  · intro i w hwin x late basis nominal F «near»
    exact (keep i).1 w hwin late basis F («near».trans (min_le_right _ _))

theorem FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling_with_outer_shell
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
      (∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
      book.sampledShapeWindows true ∧ book.originalOuterShell ∧
      ∃ tol>0,tol≤r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol ∧
      originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
        (fields:=fields) tensor basis₀ chart tol := by
  classical
  obtain ⟨R₀,hR₀,book⟩ := FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
    basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
    menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  obtain ⟨large,weakLarge,windowsLarge⟩ := book R₀ hR₀ le_rfl
  let r := R₀/2
  have positiveR : 0 < r := half_pos hR₀
  have smallR : r ≤ R₀ := half_le_self hR₀.le
  let chosen := large.restrictHalf hR₀
  let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨δ₁,hδ,keep⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x => (fields.2.1 h x).2) (j:=tensor) g imm old href regular order rawRadius κ
    jets total geometry hr hk chart (originalCutoffBody atlas chart)
    (fun i => originalCutoffBody_compact atlas chart i (cut i))
    (fun i => originalCutoffBody_source atlas chart i (cut i)) menus geom smooth hf hd hsf hds solved
    names metric positive coords r positiveR
  refine ⟨r,positiveR,chosen,?_,?_,⟨R₀,hR₀,large,rfl,HEq.rfl,windowsLarge⟩,min r δ₁,lt_min positiveR hδ,min_le_left _ _,?_,?_⟩
  · intro i side room
    exact (large.template i side room).weakFloor_smaller (nativeWeakOutputRead names)
      (weakLarge i side room) r positiveR smallR
  · change (∀ i side room, (chosen.template i side room).QuadraticWindows) ∧
        (∀ i side room, (chosen.template i side room).ShapePivotRadius (2*r)) ∧
        ∀ i, ContinuousOn (fun w : ObsHost => nominalShape basis₀ (chart i) w.1) (roomShell basis₀ chart i)
    refine ⟨?_,?_,?_⟩
    · intro i side room
      exact (large.template i side room).quadraticWindows_smaller (windowsLarge i side room) r positiveR smallR
    · intro i side room
      have scale : 2*r=R₀ := by dsimp only [r]; ring
      rw [scale]
      exact (large.template i side room).shapePivotRadius_smaller (windowsLarge i side room) r positiveR smallR
    · intro i
      have regularShape := FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
        (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
        (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
        (bounded:=fun h x=>(fields.2.1 h x).2) (j:=tensor) g imm old regular order rawRadius κ
        jets total geometry hr hk chart (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_compact atlas chart i (cut i))
        (fun i=>originalCutoffBody_source atlas chart i (cut i)) menus i geom smooth hf hd hsf hds solved
        names metric positive coords
      exact regularShape.2.2.1
  · intro i w hwin x late basis nominal F «near» v null unit
    exact (keep i).2 w hwin late basis F («near».trans (min_le_right _ _)) v null unit
  · intro i w hwin x late basis nominal F «near»
    exact (keep i).1 w hwin late basis F («near».trans (min_le_right _ _))

theorem FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling_with_pivot
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
      (∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
      book.sampledShapeWindows true ∧
      ∃ tol>0,tol≤r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol ∧
      originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
        (fields:=fields) tensor basis₀ chart tol := by
  obtain ⟨r,hr,chosen,weak,windows,_,rest⟩ :=
    FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling_with_outer_shell
      (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
      menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  exact ⟨r,hr,chosen,weak,windows,rest⟩

#print axioms FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling_with_pivot

theorem FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
      (∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
      (∀ i side R,(book.template i side R).QuadraticWindows) ∧
      ∃ tol>0,tol≤r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol ∧
      originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
        (fields:=fields) tensor basis₀ chart tol := by
  obtain ⟨r,hr₁,book,weak,windows,rest⟩ :=
    FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling_with_pivot
      (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
      menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  exact ⟨r,hr₁,book,weak,windows.1,rest⟩

theorem FiniteGaussianChartRooms.original_weak_rank_recovery_and_sampling
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
      (∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
      ∃ tol>0,tol≤r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol ∧
      originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
        (fields:=fields) tensor basis₀ chart tol := by
  obtain ⟨r,hr₁,book,weak,_,rest⟩ :=
    FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling
      (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
      menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  exact ⟨r,hr₁,book,weak,rest⟩

theorem FiniteGaussianChartRooms.original_recovery_and_sampling
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ tol>0,tol≤r ∧
      originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart metric coords law support r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol := by
  obtain ⟨r,hr₁,tol,htol,le,book,allowance,_⟩ :=
    FiniteGaussianChartRooms.original_rank_recovery_and_sampling
      (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts menus
      geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  exact ⟨r,hr₁,tol,htol,le,book,allowance⟩

/-- A node uses the two null rows and the phase Hessian of the actual smoothed operator. -/
def OriginalMeasuredSignedNode (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (rowOp : Fibre→L[ℝ] ObsOut) (rowJet : Model→L[ℝ] Fibre→L[ℝ] ObsOut)
    (v : Fibre) (sg r : ℝ) : Prop :=
  ∃ angle : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ left : Fin 2→Fibre,
    ∃ H : Matrix (Fin n) (Fin n) ℂ,
      let samplePair := nativePhysicalPair tensor metric coords rowOp rowJet angle right left
      let rate := nativePhysicalRatio tensor metric coords rowOp rowJet angle right left H
      r<sg*mixedStressCovector tensor angle angle v ∧ finrank ℝ (mixedStressPencil tensor rowOp angle).ker=2 ∧
      NativePhysicalSampleAt tensor metric coords rowOp rowJet angle right left H ∧ (phaseImaginaryWeight H).PosDef ∧
      (phaseRowGram samplePair.1 samplePair.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection coords angle H samplePair.1 samplePair.2

/-- The nominal witness is recovered from the measured kernel. Both signed cells
refer to the same prescribed-unit stress, full shape, and spatial derivative. -/
def OriginalTrueKernelNodes (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (rowOp : Fibre→L[ℝ] ObsOut) (rowJet : Model→L[ℝ] Fibre→L[ℝ] ObsOut) : Prop :=
  ∀ v∈rowOp.ker,let original := (originalChartTensorEquiv tensor hx).symm v
    stressMetricForm g x original original=1 →
      ∃ old : Old x,stressMetricForm g x old old=1 ∧ old∈actualAngularKernel terminalWidth x ∧
      let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
      ‖v-w.2‖<r ∧ ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        ∃ room : outputRoom basis₀ chart i,w∈room.core ∧ r≤room.margin ∧
          room.sampled tensor metric coords (fun z₀ => nominalShape basis₀ (chart i) z₀.1)
            (fun z₀ => nominalJet basis₀ (chart i) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r ∧
          room.serves tensor metric coords (fun z₀ => nominalShape basis₀ (chart i) z₀.1)
            (fun z₀ => nominalJet basis₀ (chart i) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r w
            rowOp rowJet ∧ OriginalMeasuredSignedNode tensor metric coords rowOp rowJet v sg r ∧
          room.servesNear tensor metric coords (fun z₀ => nominalShape basis₀ (chart i) z₀.1)
            (fun z₀ => nominalJet basis₀ (chart i) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r w rowOp rowJet v

/-- Material tangent and stress slots of a measured node for an unnormalized tensor. -/
def OriginalMaterialConeNode (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    {c x : M} (hx : x∈(extChartAt IM c).source) (rowOp : Fibre→L[ℝ] ObsOut)
    (rowJet : Model→L[ℝ] Fibre→L[ℝ] ObsOut) (tested : Old x) (sg r : ℝ) : Prop :=
    ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ actual : Fin 2→Old x,∃ H : Matrix (Fin n) (Fin n) ℂ,
      let angle := a.comp (chart_tangent_equiv hx).choose.toContinuousLinearMap
      let left := fun k => (originalChartTensorEquiv tensor hx) (actual k)
      let tab := originalOpenedPair tensor hx metric coords rowOp rowJet a right actual
      let rate := nativePhysicalRatio tensor metric coords rowOp rowJet a right left H
      r*Real.sqrt (stressMetricForm g x tested tested)<sg*originalPolarRow x angle angle tested ∧
      (∀ k (P : Old x),(originalChartTensorEquiv tensor hx) P∈rowOp.ker → originalPolarRow x angle ((right k).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap) P=0) ∧
      (∀ k,(originalChartTensorEquiv tensor hx) (actual k)∈rowOp.ker ∧
        ∀ v : StrongDual ℝ (TangentSpace IM x),originalPolarRow x angle v (actual k)=0) ∧
      finrank ℝ (mixedStressPencil tensor rowOp a).ker=2 ∧ NativePhysicalSampleAt tensor metric coords rowOp rowJet a right left H ∧
      H.transpose=H ∧ H*tab.1=tab.2 ∧ (phaseImaginaryWeight H).PosDef ∧
      (phaseRowGram tab.1 tab.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection coords a H tab.1 tab.2

theorem OriginalTrueKernelNodes.on_original_cone (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (rowOp : Fibre→L[ℝ] ObsOut) (rowJet : Model→L[ℝ] Fibre→L[ℝ] ObsOut)
    (nodes : OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g)
      (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor basis₀ metric
      coords chart law support r i x hx rowOp rowJet)
    (tested : Old x) (nonzero : tested≠0) (null : originalChartTensorEquiv tensor hx tested∈rowOp.ker) :
    let scale := Real.sqrt (stressMetricForm g x tested tested)
    let v := originalChartTensorEquiv tensor hx (prescribedStressDirection g x tested)
    0<scale ∧ scale • v=originalChartTensorEquiv tensor hx tested ∧
    ∃ old : Old x,stressMetricForm g x old old=1 ∧ old∈actualAngularKernel terminalWidth x ∧
      let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
      ‖v-w.2‖<r ∧ ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        ∃ room : outputRoom basis₀ chart i,w∈room.core ∧ r≤room.margin ∧
          room.servesNear tensor metric coords (fun z₀ => nominalShape basis₀ (chart i) z₀.1)
            (fun z₀ => nominalJet basis₀ (chart i) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r w rowOp rowJet v ∧
          OriginalMaterialConeNode (g:=g) tensor metric coords hx rowOp rowJet tested sg r := by
  intro scale v
  obtain ⟨pos,scaled,mem,unit⟩ := prescribedStressDirection_kernel_unit tensor hx g tested nonzero rowOp null
  have unit' : stressMetricForm g x ((originalChartTensorEquiv tensor hx).symm v)
      ((originalChartTensorEquiv tensor hx).symm v)=1 := by
    simpa only [v,LinearEquiv.symm_apply_apply] using unit
  obtain ⟨old,unitOld,kernel,close,sgs⟩ := nodes v mem unit'
  refine ⟨pos,((originalChartTensorEquiv tensor hx).map_smul scale _).symm.trans
    (congrArg (originalChartTensorEquiv tensor hx) scaled),old,unitOld,kernel,close,?_⟩
  intro sg hsg
  obtain ⟨room,member,margin,_,_,named,stable⟩ := sgs sg hsg
  exact ⟨room,member,margin,stable,measured_signed_node_on_original_cone tensor hx g metric coords
    rowOp rowJet tested nonzero sg r named⟩

local notation:max "trueNodes" b₀:arg metric₀:arg coordinates:arg chart₀:arg sourceLaw:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg row₀:arg jet₀:arg =>
  OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coordinates chart₀
    sourceLaw supp₀ r₀ i₀ x₀ hx₀ row₀ jet₀

def rankedKernelData {S Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (requireRank : Bool) (rowOp : S→L[ℝ] Y) (nodes : Prop) : Prop :=
  match requireRank with
  | true => Surjective rowOp ∧ nodes
  | false => nodes

include hh in
/-- At the purchased widths, recover a stress from the measured kernel and sample both signs on the same full jet. -/
theorem funded_signed_kernel_data
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (requireRank : Bool)
    (rankBought : requireRank=true → originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas)
      (spray:=spray) (g:=g) (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k)) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∀ x : M,∃ a∈rooms.centers,atlas.chart (rooms.chart a) x∈roomBase a ∧
      ∀ centers : «ι»→Model,∃ y : Model,
      let i := rooms.chart a
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
      ∃ hx : x∈(extChartAt IM (chart i)).source,∀ (start : Local) (small : (terminalWidth:ℝ)≤1)
        (stage : ℕ) (state : State),shapeAt₀ terminalWidth a centers start small stage state tol →
        let measured := physicalShapeJetAt (smoothed₀ terminalWidth a centers start small stage state) y
        rankedKernelData requireRank measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured (originalModel₀ terminalWidth i a (centers i) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol := by
  intro validCutoff rates allFees x
  obtain ⟨a,ha,arrives⟩ := funded_polar_smoothed_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts x
  obtain ⟨_,_,_,_,originalInside,_⟩ := arrives (fun _ => 0)
  refine ⟨a,ha,originalInside,?_⟩
  intro centers
  obtain ⟨y,hy,coord,atPoint,inner,inRoom⟩ := arrives centers
  let i := rooms.chart a
  let body := materialBody chart i
  have inside : body⊆(extChartAt IM (chart i)).source := originalCutoffBody_source atlas chart i (validCutoff i)
  have hc : atlas.chart i x∈Metric.closedBall (atlas.chart i a) (rooms.radius a) := by
    have rr := rooms.positive a
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [rr]) inner)
  have mx : x∈body := by
    refine ⟨atlas.chart i x,subset_tsupport _ ((rooms.supported a _ hc).2.1.trans_ne one_ne_zero),?_⟩
    rw [←coord]
    exact atPoint
  refine ⟨y,coord,inside mx,?_⟩
  intro start small stage state hstate measured
  have «near» := inRoom start small stage state tol hstate (allFees a ha).le
  let fixedAt (p : M) := (completeObservationMap names (Nrm p) (seeds.basis a p)).comp
    (nominalShape basis₀ (chart i) ((extChartAt IM (chart i)) p,angleMark terminalWidth p,realPhase p))
  have frozen := original_polar_frozen_packet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) (centers i) y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  have zeroEq : originalModel₀ terminalWidth i a (centers i) y=fixedAt x :=
    frozen.1.trans (congrArg fixedAt atPoint)
  have close : ‖measured.1-fixedAt x‖≤tol := by
    rw [←zeroEq,←dist_eq_norm]
    exact (le_max_left _ (_root_.Dist.dist measured.2 (originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y))).trans «near».le
  refine ⟨?_,«near»⟩
  suffices proofNodes : trueNodes basis₀ metric coords chart law support r i x (inside mx) measured.1 measured.2 by
    cases requireRank with
    | false => exact proofNodes
    | true =>
      refine ⟨?_,proofNodes⟩
      apply original_terminal_full_rank_at
        (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength)
        (weight:=weight) (rp:=pulseWidth) (Radii:=fun _ _ => 1)
        (baseField:=B) (spray:=spray) (parameter:=q) (bounded:=fun h x => (fields.2.1 h x).2)
        (c:=chart i) (j:=tensor) g body inside rawSmooth solve.2.1 tol (rankBought rfl i)
        x mx (inside mx) terminalWidth names (seeds.basis a x) measured.1 close
  intro v null original unit
  have recovered := original_terminal_kernel_recovery_at
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth)
    (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door) (weak:=weak) (fields:=fields)
    (radii:=width) (slopes:=historyRatesₚ) (rp:=pulseWidth) (up:=αp) (gap:=doors) (Radii:=fun _ _ => 1)
    (baseField:=B) (spray:=spray) (parameter:=q) (bounded:=fun h x => (fields.2.1 h x).2)
    (c:=chart i) (j:=tensor) g body inside rawSmooth solve.2.1 tol r (allowance i)
    x mx (inside mx) terminalWidth names (seeds.basis a x) measured.1 close v null unit
  obtain ⟨tested,hu,oldKernel,inCore,stressNear⟩ := recovered
  let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested)
  refine ⟨tested,hu,oldKernel,stressNear,?_⟩
  intro sg hsg
  obtain ⟨J,cover,samplePair⟩ := book i sg hsg
  obtain ⟨room,member,hit⟩ := cover w inCore
  obtain ⟨margin,record⟩ := samplePair room member
  have serves := original_reference_cell_on_terminal_jet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords i (chart i) a (charts i) body inside (centers i) y hy solve hs rangeχ
    marked imm rad geom rot hd hflag hsite smooth x atPoint mx tested r sg (law i) (support i)
    room hit record measured.1 measured.2 («near».le.trans fits)
  have persists := original_reference_cell_on_terminal_jet_near (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords i (chart i) a (charts i) body inside (centers i) y hy solve hs rangeχ
    marked imm rad geom rot hd hflag hsite smooth x atPoint mx tested r sg (law i) (support i)
    room hit record measured.1 measured.2 v stressNear («near».trans_le fits)
  exact ⟨room,hit,margin,record,serves,serves.exists_signed_irrational_node (supports i) (mass i) v stressNear.le,persists⟩

include hh in
theorem funded_smoothed_signed_nodes
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k)) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∀ x : M,∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
      let i := rooms.chart a
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
      ∃ hx : x∈(extChartAt IM (chart i)).source,∀ (start : Local) (small : (terminalWidth:ℝ)≤1)
        (stage : ℕ) (state : State),shapeAt₀ terminalWidth a centers start small stage state tol →
        let measured := physicalShapeJetAt (smoothed₀ terminalWidth a centers start small stage state) y
        trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2 := by
  intro validCutoff rates allFees x
  obtain ⟨a,ha,_,serve⟩ := funded_signed_kernel_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
    (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance false (fun h => by cases h) supports mass allFees x
  refine ⟨a,ha,?_⟩
  intro centers
  obtain ⟨y,coord,hx,atState⟩ := serve centers
  exact ⟨y,coord,hx,fun start small stage state ready => (atState start small stage state ready).1⟩

end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
