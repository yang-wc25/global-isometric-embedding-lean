import CriticalEmbedding.Coefficients.Shape.IndexedStems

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

/-- The signed nodes use the same correction state, budget and smoothed
map as the physical transfer block. The polar chart is chosen once for
each material point, before the chart centers and the iteration state. -/
def OriginalSignedIteration (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ : ℝ) (requireRank : Bool := false) : Prop :=
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : State),
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) stage state →
          state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
          state.amplitude≤finiteExitCap atlas blocks budget guard positive stage →
          ‖state.low atlas centers terminalWidth‖≤guard →
          PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small stage state) y
          rankedKernelData requireRank measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2)

/-- The selected chart contains the original point in its paid inner room, on the same slot
that supplies all signed measurements at every observing center and state. -/
def OriginalRoomSignedIteration (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ) (requireRank : Bool := false) : Prop :=
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : State),
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) stage state →
          state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
          state.amplitude≤finiteExitCap atlas blocks budget guard positive stage →
          ‖state.low atlas centers terminalWidth‖≤guard →
          PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small stage state) y
          rankedKernelData requireRank measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured (originalModel₀ terminalWidth i a (centers i) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol

/-- The full source order, true kernel and distance to the frozen jet
are read on the same state and with the same initial amplitude. -/
def OriginalRoomQuarticIteration (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ) : Prop :=
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        y∈(funded i (centers i) (starts i (centers i))).point ⁻¹' roomBase a ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : State),
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) stage state →
          state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
          state.amplitude≤finiteExitCap atlas blocks budget guard positive stage →
          ‖state.low atlas centers terminalWidth‖≤guard →
          PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
            (quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small stage state) y
          rankedKernelData true measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured (originalModel₀ terminalWidth i a (centers i) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol

include hh in
/-- Evaluate the signed Gaussian iteration at the first state carried by the
same terminal doors. Every observing center and both physical signs retain
their selected material points, full jet, and quartic-order correction. -/
theorem OriginalRoomQuarticIteration.installed_first_state (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ) (requestPos:∀ k,0<requestCaps k)
    (installed:OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=requestCaps) (hα:=requestPos) (guard:=guard) (hg:=positive))
    (gaussian:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol) :
  let h₀:=installedQuarticAmplitude atlas blocks requestCaps guard positive
  let firstBounds:=installedQuarticAmplitude_spec atlas blocks requestCaps requestPos guard positive
  let state:=PhysicalIterationState.first (n:=n) (M:=M) h₀ firstBounds.1 firstBounds.2.1
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) 0 state ∧
      state.amplitude=h₀ ∧ state.amplitude≤finiteExitCap atlas blocks budget guard positive 0 ∧
      state.low atlas centers terminalWidth=0 ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        y∈(funded i (centers i) (starts i (centers i))).point ⁻¹' roomBase a ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,
          PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
            (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small 0 state) y
          rankedKernelData true measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured (originalModel₀ terminalWidth i a (centers i) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol := by
  intro h₀ firstBounds state
  obtain ⟨slot,material,atCenters⟩:=gaussian
  refine ⟨slot,material,?_⟩
  intro centers
  obtain ⟨small,budget,allows,zero,amount,table,atSite⟩:=atCenters centers
  obtain ⟨standard,height,exit,low,_,vanishes⟩:=
    OriginalInstalledCorrectionAt.first_state_arguments installed centers small budget zero
  refine ⟨small,budget,allows,zero,amount,table,standard,height,exit,vanishes,?_⟩
  intro x
  obtain ⟨y,point,inner,hx,rows⟩:=atSite x
  exact ⟨y,point,inner,hx,rows 0 state standard height.le exit low⟩

include hh in
theorem OriginalRoomSignedIteration.at_feedback_order
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ) (G₁:ℕ)
    (stageOrder:∀ j,firstMeasuredFeedbackOrder blocks G₁ j=
      quarticFeedbackOrder (blocks.block (j+1)).grade (nativeGridFeedbackDepth n j))
    (signed:OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol true)
    (feedback:OriginalMeasuredFeedbackAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=requestCaps) (guard:=guard) (hg:=positive) G₁ L α₀) :
    OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol := by
  obtain ⟨slot,material,atCenters⟩:=signed
  refine ⟨slot,material,?_⟩
  intro centers
  obtain ⟨small,q₁,paid₁,zero₁,_,table₁,atMaterial⟩:=atCenters centers
  obtain ⟨_,q₂,paid₂,zero₂,_,_,correction⟩:=feedback.2 centers
  let budget:=fun j=>min (q₁ j) (q₂ j)
  have left (j:ℕ):budget j≤q₁ j:=min_le_left _ _
  have right (j:ℕ):budget j≤q₂ j:=min_le_right _ _
  have zero:budget 0=requestCaps 0:=by simp only [budget,zero₁,zero₂,min_self]
  refine ⟨small,budget,fun j=>⟨lt_min (paid₁ j).1 (paid₂ j).1,(left j).trans (paid₁ j).2⟩,
    zero,installedQuarticAmplitude_initial_congr atlas blocks budget requestCaps guard positive zero,?_,?_⟩
  · intro stage amp w pos paid wp wone i k hk high y hy
    exact table₁ stage amp w pos (paid.trans
      (finiteExitCap_mono atlas blocks budget q₁ guard positive left (stage+1))) wp wone i k hk high y hy
  · intro x
    obtain ⟨y,arrives,hx,served⟩:=atMaterial x
    let a:=slot x
    let i:=rooms.chart a
    have interiorAt:y∈(funded i (centers i) (starts i (centers i))).point ⁻¹' roomBase a:=by
      change centers i+(terminalWidth:ℝ) • y∈roomBase a
      rw [arrives]
      exact (material x).2
    refine ⟨y,arrives,interiorAt,hx,?_⟩
    intro stage state standard amplitude paid low
    have data:=served stage state standard amplitude (paid.trans
      (finiteExitCap_mono atlas blocks budget q₁ guard positive left stage)) low
    have source:=correction stage state standard amplitude (paid.trans
      (finiteExitCap_mono atlas blocks budget q₂ guard positive right stage)) low
    exact ⟨stageOrder stage ▸ source,data.2⟩

include hh in
/-- Refine the positive-stage budgets after all charts and stage entry
thresholds are fixed. The first amplitude is the installed amplitude. -/
theorem OriginalRoomQuarticIteration.with_successor_entries
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ)
    (paid:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol)
    (entries:ℕ→ℝ) (entryPos:∀ k,0<entries k) :
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        y∈(funded i (centers i) (starts i (centers i))).point ⁻¹' roomBase a ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : State),
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) stage state →
          state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
          state.amplitude≤finiteExitCap atlas blocks budget guard positive stage →
          ‖state.low atlas centers terminalWidth‖≤guard →
          state.amplitude≤(if stage=0 then installedQuarticAmplitude atlas blocks requestCaps guard positive else entries stage) ∧
          PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
            (quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small stage state) y
          rankedKernelData true measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured (originalModel₀ terminalWidth i a (centers i) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol := by
  obtain ⟨slot,member,serve⟩:=paid
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨small,old,oldPos,atZero,_,oldTable,read⟩:=serve centers
  let budget:=fun k:ℕ=>if k=0 then old k else min (old k) (entries k)
  have below (k:ℕ):budget k≤old k:=by
    by_cases z:k=0
    · simp only [budget,if_pos z,le_refl]
    · simpa only [budget,if_neg z] using min_le_left (old k) (entries k)
  have pos (k:ℕ):0<budget k:=by
    by_cases z:k=0
    · simpa only [budget,if_pos z] using (oldPos k).1
    · simpa only [budget,if_neg z] using lt_min (oldPos k).1 (entryPos k)
  have zero:budget 0=requestCaps 0:=by simpa only [budget,if_pos rfl] using atZero
  refine ⟨small,budget,fun k=>⟨pos k,(below k).trans (oldPos k).2⟩,zero,
    installedQuarticAmplitude_initial_congr atlas blocks budget requestCaps guard positive zero,?_,?_⟩
  · intro stage amp w ha entry wp wone i k hk high y hy
    exact oldTable stage amp w ha (entry.trans
      (finiteExitCap_mono atlas blocks budget old guard positive below (stage+1))) wp wone i k hk high y hy
  · intro x
    obtain ⟨y,coord,yV,hx,atState⟩:=read x
    refine ⟨y,coord,yV,hx,?_⟩
    intro stage state standard amp entered low
    refine ⟨?_,atState stage state standard amp
      (entered.trans (finiteExitCap_mono atlas blocks budget old guard positive below stage)) low⟩
    by_cases z:stage=0
    · simpa only [if_pos z] using amp
    · have cap:budget stage≤entries stage:=by
        simpa only [budget,if_neg z] using min_le_right (old stage) (entries stage)
      simpa only [if_neg z] using (entered.trans
        ((finiteExitCap_le_uniform atlas blocks budget guard positive stage).trans
          ((min_le_left _ _).trans cap)))

include hh in
private theorem refined_signed_iteration_data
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
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local) (L α₀ : ℝ)
    (states : OriginalRefinedShapeStates (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      tensor blocks requestCaps guard positive starts L α₀ tol) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol requireRank := by
  classical
  intro validCutoff rates allFees
  have nodes := funded_signed_kernel_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance requireRank rankBought supports mass allFees
  choose slot member inRoom atSlot using nodes
  refine ⟨slot,fun x => ⟨member x,inRoom x⟩,?_⟩
  intro centers
  obtain ⟨small,budget,bound,zero,same,initialTable,atStage⟩ := states centers
  refine ⟨small,budget,bound,zero,same,initialTable,?_⟩
  intro x
  obtain ⟨y,coord,hx,applyNode⟩ := atSlot x centers
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amp₀ entered low
  obtain ⟨analyticHere,shapeHere⟩ := atStage stage state standard amp₀ entered low
  exact ⟨analyticHere,applyNode _ small stage state (shapeHere (slot x) (member x))⟩


include hh in
theorem OriginalRefinedShapeStates.funded_signed_iteration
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
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local) (L α₀ : ℝ)
    (states : OriginalRefinedShapeStates (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      tensor blocks requestCaps guard positive starts L α₀ tol) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    OriginalSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ := by
  intro validCutoff rates allFees
  obtain ⟨slot,member,serve⟩ := refined_signed_iteration_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
    (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance false (fun h => by cases h) supports mass
    requestCaps guard positive starts L α₀ states allFees
  refine ⟨slot,fun x => (member x).1,?_⟩
  intro centers
  obtain ⟨small,budget,paid,zero,same,table,atPoint⟩ := serve centers
  refine ⟨small,budget,paid,zero,same,table,?_⟩
  intro x
  obtain ⟨y,coord,hx,atState⟩ := atPoint x
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amp₀ entered low
  obtain ⟨analyticHere,nodes,_⟩ := atState stage state standard amp₀ entered low
  exact ⟨analyticHere,nodes⟩


section TerminalRun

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

include hh in
/-- Read the signed spectral nodes in the correction states of the given
terminal run, using its original projection doors, starts and analytic budget. -/
private theorem measured_signed_height_data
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
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Installation.FiniteInstallationFamily.Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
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
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol requireRank := by
  intro validCutoff rates allFees
  obtain ⟨_,runDoors,entrance,heightOk,first,analyticAt,_,_,_,_,savedCap,savedBound,_,starts,windows,atPolar⟩ := run
  have ready := original_refined_shape_states (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor blocks requestCaps initialCaps guard positive starts L α₀ tol cap₂ μpos μone guarded
    early heightOk entrance first analyticAt atPolar
  refine ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,fun a ha c => (atPolar a ha c).1,?_⟩
  exact refined_signed_iteration_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance requireRank rankBought supports mass requestCaps guard positive starts L α₀ ready allFees

include hh in
/-- Preserve the initial normal frame of each funded center along the same
full-rank signed trajectory, with its original doors, cap and starts. -/
theorem MeasuredTerminalRunFor.full_rank_signed_iteration_with_initial_normals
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Installation.FiniteInstallationFamily.Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRunFor (keepNormals:=true) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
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
        OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol true := by
  intro validCutoff rates allFees
  obtain ⟨_,runDoors,entrance,heightOk,first,analyticAt,_,_,_,_,savedCap,savedBound,_,starts,windows,atPolar⟩ := run
  have ready := original_refined_shape_states (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor blocks requestCaps initialCaps guard positive starts L α₀ tol cap₂ μpos μone guarded
    early heightOk entrance first analyticAt
    (fun a ha center => ⟨(atPolar a ha center).1.2,(atPolar a ha center).2⟩)
  refine ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,fun a ha c => (atPolar a ha c).1,?_⟩
  exact refined_signed_iteration_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance true (fun _ => rankBought) supports mass requestCaps guard positive starts L α₀ ready allFees

include hh in
/-- The first table, physical normal columns and complete quartic-order
source use the projection doors, amplitude and starts of this run. -/
theorem MeasuredQuarticTerminalRun.full_rank_quartic_iteration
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Installation.FiniteInstallationFamily.Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (stageOrder:∀ j,firstMeasuredFeedbackOrder blocks paidGrade j=
      quarticFeedbackOrder (blocks.block (j+1)).grade (nativeGridFeedbackDepth n j))
    (run : MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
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
        OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol := by
  intro validCutoff rates allFees
  obtain ⟨runDoors,entrance,heightData,first,savedCap,capBound,starts,windows,columns,signed⟩:=
    MeasuredTerminalRunFor.full_rank_signed_iteration_with_initial_normals
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
      (width:=width) (pulseWidth:=pulseWidth) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (names:=names) (rooms:=rooms) (charge:=charge) (fund:=fund) (τ:=τ)
      (blocks:=blocks) (terminalWidth:=terminalWidth)
      tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance rankBought supports mass requestCaps initialCaps
      guard positive L α₀ cap₂ axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost
      fixedCost history componentCaps base μpos μone guarded early run.1 allFees
  have feedback:=MeasuredQuarticTerminalRun.feedback_for_doors (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
    columnCost fixedCost history componentCaps strength τ schedule A price η u pl chosenSeeds
    base width pulseWidth terminalWidth run runDoors
  refine ⟨runDoors,entrance,heightData,first,savedCap,capBound,starts,windows,columns,?_⟩
  exact OriginalRoomSignedIteration.at_feedback_order
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol paidGrade
    stageOrder signed feedback

include hh in
/-- The two original column bounds, installed first table, height and signed nodes are
returned for the same run, projection doors, starts and selected inner polar rooms. -/
theorem MeasuredTerminalRun.full_rank_signed_iteration_with_columns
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Installation.FiniteInstallationFamily.Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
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
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol true := by
  exact measured_signed_height_data (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
    (width:=width) (pulseWidth:=pulseWidth)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms)
    (charge:=charge) (fund:=fund) (τ:=τ) (blocks:=blocks) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance true (fun _ => rankBought) supports mass requestCaps initialCaps guard positive L α₀ cap₂
    axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps base
    μpos μone guarded early run

include hh in
theorem MeasuredTerminalRun.full_rank_signed_iteration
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Installation.FiniteInstallationFamily.Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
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
        OriginalSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ true := by
  intro validCutoff rates allFees
  obtain ⟨runDoors,entry,heightData,first,savedCap,capBound,starts,windows,_,slot,member,serve⟩ :=
    measured_signed_height_data (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
    (width:=width) (pulseWidth:=pulseWidth)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms)
    (charge:=charge) (fund:=fund) (τ:=τ) (blocks:=blocks) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance true (fun _ => rankBought) supports mass requestCaps initialCaps guard positive L α₀ cap₂
    axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps base
    μpos μone guarded early run allFees
  refine ⟨runDoors,entry,heightData,first,savedCap,capBound,starts,windows,slot,fun x => (member x).1,?_⟩
  intro centers
  obtain ⟨small,budget,paid,zero,same,table,atPoint⟩ := serve centers
  refine ⟨small,budget,paid,zero,same,table,?_⟩
  intro x
  obtain ⟨y,coord,hx,atState⟩ := atPoint x
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amp₀ entered low
  obtain ⟨analyticHere,nodes,_⟩ := atState stage state standard amp₀ entered low
  exact ⟨analyticHere,nodes⟩

include hh in
theorem MeasuredTerminalRun.signed_iteration_with_height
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
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Installation.FiniteInstallationFamily.Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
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
        OriginalSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ := by
  intro validCutoff rates allFees
  obtain ⟨runDoors,entry,heightData,first,savedCap,capBound,starts,windows,_,slot,member,serve⟩ :=
    measured_signed_height_data (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
    (width:=width) (pulseWidth:=pulseWidth)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms)
    (charge:=charge) (fund:=fund) (τ:=τ) (blocks:=blocks) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance false (fun h => by cases h) supports mass requestCaps initialCaps guard positive L α₀ cap₂
    axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps base
    μpos μone guarded early run allFees
  refine ⟨runDoors,entry,heightData,first,savedCap,capBound,starts,windows,slot,fun x => (member x).1,?_⟩
  intro centers
  obtain ⟨small,budget,paid,zero,same,table,atPoint⟩ := serve centers
  refine ⟨small,budget,paid,zero,same,table,?_⟩
  intro x
  obtain ⟨y,coord,hx,atState⟩ := atPoint x
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amp₀ entered low
  obtain ⟨analyticHere,nodes,_⟩ := atState stage state standard amp₀ entered low
  exact ⟨analyticHere,nodes⟩

include hh in
/-- Read the signed spectral nodes in the correction states of the given
terminal run, using its original projection doors, starts and analytic budget. -/
theorem MeasuredTerminalRun.signed_iteration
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
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Installation.FiniteInstallationFamily.Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,
        OriginalSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ := by
  intro validCutoff rates allFees
  obtain ⟨runDoors,_,_,_,savedCap,bound,starts,_,nodes⟩ := MeasuredTerminalRun.signed_iteration_with_height
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
    (width:=width) (pulseWidth:=pulseWidth)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms)
    (charge:=charge) (fund:=fund) (τ:=τ) (blocks:=blocks) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance supports mass requestCaps initialCaps guard positive L α₀ cap₂
    axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps base
    μpos μone guarded early run allFees
  exact ⟨runDoors,savedCap,bound,starts,nodes⟩

/-- The receipts and quartic signed states of the selected doors and widths. -/
def FullRankQuarticRunAt
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (chart:«ι»→M)
    (law:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d))
    (r tol:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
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
        OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol

include hh in
/-- The seeds and last width are chosen before the requested base. The
quartic state, its signed tests and all width receipts then use that base. -/
theorem PricedQuarticTerminalHistory.full_rank_quartic_windows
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (stageOrder:∀ j,firstMeasuredFeedbackOrder blocks paidGrade j=
      quarticFeedbackOrder (blocks.block (j+1)).grade (nativeGridFeedbackDepth n j))
    (source:PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol tol L α₀ axisCost initialCost
      shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost history componentCaps
      strength τ schedule A price η u pl) :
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
        tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            tensor basis₀ metric coords chart law support r tol requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps := by
  obtain ⟨seeds₁,last,lastPos,buy⟩:=source
  refine ⟨seeds₁,last,lastPos,?_⟩
  intro requested pos
  obtain ⟨base,within,one,half,tables,widths,p,e,widthBounds,pulse,terminal,ratio,terminalLast,fees,run⟩:=
    buy requested pos
  refine ⟨base,within,one,half,tables,widths,p,e,widthBounds,pulse,terminal,ratio,terminalLast,run,?_⟩
  exact MeasuredQuarticTerminalRun.full_rank_quartic_iteration (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    chart charts law support r tol fits book allowance rankBought supports mass requestCaps initialCaps
    guard positive L α₀ cap₂ axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost
    fixedCost history componentCaps base μpos μone guarded early stageOrder run fees

/-- The original seed, the full range of requested widths and the signed
quartic measurements on every such funded run. -/
def FullRankQuarticWindows
    (basis₀ : Basis (Fin n) ℝ Model) (metric:Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords:Basis (Fin n) ℝ Model) (chart:«ι»→M)
    (law:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d))
    (r tol:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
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
        tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            tensor basis₀ metric coords chart law support r tol requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

end TerminalRun

end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
