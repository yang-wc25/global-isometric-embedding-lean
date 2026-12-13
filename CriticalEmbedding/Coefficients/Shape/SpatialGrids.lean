import CriticalEmbedding.Coefficients.Shape.ForcingPlates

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
section RealizedRowPart
open CriticalEmbedding.Endpoint
variable {F : M→(CriticalEmbedding.E (criticalDim n))} {eN : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σN : ℝ}
section PlacedSpatialTable
open CriticalEmbedding.Endpoint
variable {Jₛ Pₛ : Type*} [Fintype Jₛ] [NormedAddCommGroup Pₛ] [NormedSpace ℝ Pₛ]
  [FiniteDimensional ℝ Pₛ] [MeasurableSpace Pₛ] [BorelSpace Pₛ] {Kθ : Set Pₛ}
  {Lₛ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {iₛ : «ι»}

/-- The union uses the physical centers at the given lattice spacing and the
actual supports of all the center masks. It does not depend on the observer. -/
def finiteMaterialLatticeSites {L : Type*} [Fintype L] (χ : L→Model→ℝ)
    (compact : ∀ l,HasCompactSupport (χ l)) (r : {s:ℝ // 0<s}) : Finset (Fin n→ℤ) :=
  Finset.univ.biUnion fun l => physicalLatticeSites (tsupport (χ l)) (compact l) r

@[simp] theorem mem_finiteMaterialLatticeSites {L : Type*} [Fintype L] (χ : L→Model→ℝ)
    (compact : ∀ l,HasCompactSupport (χ l)) (r : {s:ℝ // 0<s}) (m : Fin n→ℤ) :
    m∈finiteMaterialLatticeSites χ compact r ↔ ∃ l,physicalLatticeSite (r:ℝ) m∈tsupport (χ l) := by
  classical
  simp [finiteMaterialLatticeSites,mem_physicalLatticeSites]

private theorem lattice_error_on_material_union {L Y : Type*} [Fintype L]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (χ : L→Model→ℝ) (compact : ∀ l,HasCompactSupport (χ l))
    (l : L) (H : Model×Model→Y) (off : ∀ z∉tsupport (χ l),∀ y,H (z,y)=0)
    (r : {s:ℝ // 0<s}) (d : ℝ) :
    physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) d H =
      physicalLatticeError (physicalLatticeSites (tsupport (χ l)) (compact l) r) (r:ℝ) d H := by
  classical
  let S := physicalLatticeSites (tsupport (χ l)) (compact l) r
  let U := finiteMaterialLatticeSites χ compact r
  have sub : S⊆U := fun m hm => (mem_finiteMaterialLatticeSites χ compact r m).2
    ⟨l,(mem_physicalLatticeSites _ _ _ _).1 hm⟩
  funext x
  let f := fun m : Fin n→ℤ => H (physicalLatticeSite (r:ℝ) m,siteOffset d x (physicalLatticeSite (r:ℝ) m))
  have same : ∑ m∈S,f m = ∑ m∈U,f m := by
    apply Finset.sum_subset sub
    intro m _ hm
    exact off _ (fun hz => hm ((mem_physicalLatticeSites _ _ _ _).2 hz)) _
  change (r.val/d)^n • (∑ m∈U,f m) - _ = (r.val/d)^n • (∑ m∈S,f m) - _
  rw [same]

private theorem material_mesh_limit (g J : ℕ) {B d V ε : ℝ}
    (hB : 0<B) (hd : 0<d) (hV : 0≤V) (he : 0<ε) :
    ∃ limit>0,limit≤d ∧ ∀ r,0 < r → r ≤ limit → ∀ v, 0 ≤ v → v ≤ V → ∀ q ≤ J,
      (v/d)^q*(r/d)^(g+1)*B<ε := by
  let H := (1+V/d)^J*B
  have one : (1:ℝ)≤1+V/d := le_add_of_nonneg_right (div_nonneg hV hd.le)
  have hH : 0<H := mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one one) _) hB
  let t := min 1 (ε/(2*H))
  have ht : 0<t := lt_min zero_lt_one (div_pos he (mul_pos two_pos hH))
  refine ⟨d*t,mul_pos hd ht,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le).trans_eq (mul_one _)
  intro r hr hrt v hv hvV q hq
  have rle : r/d≤t := (div_le_iff₀ hd).2 (by simpa [mul_comm] using hrt)
  have r1 := rle.trans (min_le_left _ _)
  have rn := div_nonneg hr.le hd.le
  have power : (r/d)^(g+1)≤r/d := by
    rw [pow_succ]
    exact mul_le_of_le_one_left rn (pow_le_one₀ rn r1)
  have vb : v/d≤1+V/d := (div_le_div_of_nonneg_right hvV hd.le).trans (by linarith)
  have vp : (v/d)^q≤(1+V/d)^J :=
    (pow_le_pow_left₀ (div_nonneg hv hd.le) vb q).trans (pow_le_pow_right₀ one hq)
  calc
    _ = (r/d)^(g+1)*((v/d)^q*B) := by ring
    _ ≤ (r/d)*H := mul_le_mul power (mul_le_mul_of_nonneg_right vp hB.le)
      (mul_nonneg (pow_nonneg (div_nonneg hv hd.le) _) hB.le) rn
    _ ≤ (ε/(2*H))*H := mul_le_mul_of_nonneg_right (rle.trans (min_le_right _ _)) hH.le
    _ = ε/2 := by field_simp [hH.ne'] <;> ring
    _ < ε := by linarith

/-- The whole covector error is smooth for the specified finite set of physical sites.
Both the original center integral and the finite sum differentiate at fixed sites. -/
theorem material_lattice_error_smooth {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : Jₛ) (t : MeanIntensityField A) (E₀ : G.Coefficients a t) (j : ℕ)
    (χ : Model→ℝ) (reg : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ⊆N.domain) (grid : Finset (Fin n→ℤ)) (r d : ℝ) :
    ContDiff ℝ ∞ (physicalLatticeError grid r d (G.windowedOriginalTensor pol a t j χ)) := by
  let H := fun p : Model×Model => G.windowedOriginalTensor pol a t j χ (p.1,siteOffset d p.2 p.1)
  obtain ⟨sj,off,_⟩ := G.exists_windowedOriginalTensor_mixed_rows pol a t E₀ j 0 χ reg compact inside
  have sh : ContDiff ℝ ∞ H := sj.comp
    (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul d⁻¹))
  have integralSmooth := (compact_center_integral_jet (tsupport χ) compact
    H sh (fun z hz y => off z hz _)).1
  have sumSmooth : ContDiff ℝ ∞ (fun z => ∑ m∈grid,H (physicalLatticeSite r m,z)) :=
    ContDiff.sum fun _ _ => sh.comp (contDiff_const.prodMk contDiff_id)
  exact (sumSmooth.const_smul ((r/d)^n)).sub (integralSmooth.const_smul ((d^n)⁻¹))

/-- All terms of a finite selection of stages and labels use one union of
original spatial sites. Their complete covector errors are summable with a
common mixed-order price, fixed before the lattice, packet and observing
widths. Any prescribed mesh below the returned cutoff attains the tolerance. -/
theorem finite_material_lattice_window {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {L : Type*} [Fintype L]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (label : L→Jₛ) (stage : L→MeanIntensityField A) (grade : L→ℕ)
    (coeff : ∀ l,G.Coefficients (label l) (stage l))
    (χ : L→Model→ℝ) (reg : ∀ l,ContDiff ℝ ∞ (χ l))
    (compact : ∀ l,HasCompactSupport (χ l)) (inside : ∀ l,tsupport (χ l)⊆N.domain)
    (g J : ℕ) :
    let row := fun l => G.windowedOriginalTensor pol (label l) (stage l) (grade l) (χ l)
    let err := fun (r d : {s:ℝ // 0<s}) l =>
      physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l)
    let read := fun r d (v:ℝ) (q:ℕ) (x:Model) => ∑ l:L,v^q*‖iteratedFDeriv ℝ q (err r d l) x‖
    ∃ B>0,(∀ r d,(r:ℝ)≤(d:ℝ)→(d:ℝ)≤1→∀ v:ℝ,0≤v→∀ q≤J,∀ x,
      read r d v q x≤(v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B) ∧
      (∀ r d,∀ v:ℝ,0≤v→∀ q x,
        v^q*‖iteratedFDeriv ℝ q (fun z => ∑ l:L,err r d l z) x‖≤read r d v q x) ∧
      ∀ d : {s:ℝ // 0<s},(d:ℝ)≤1→∀ V:ℝ,0≤V→∀ ε>0,∃ limit>0,limit≤(d:ℝ) ∧
        ∀ r : {s:ℝ // 0<s},(r:ℝ)≤limit→∀ v:ℝ,0≤v→v≤V→∀ q≤J,∀ x,read r d v q x<ε := by
  classical
  intro row err read
  obtain ⟨C,hC,buy⟩ := G.exists_original_tensor_lattice_error pol (g+1) J
  choose c hc M₁ hM₁ paid using fun l => buy (label l) (stage l) (coeff l) (grade l)
    (χ l) (reg l) (compact l) (inside l)
  let fee := fun l => C*((g+1+n+1+1:ℕ):ℝ)*
    (M₁ l*∫ y:Model,Real.exp (-(c l)*‖y‖^2))
  let B := (∑ l:L,|fee l|)+1
  have hB : 0<B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have bound (r d : {s:ℝ // 0<s}) (rd : (r:ℝ)≤(d:ℝ)) (d1 : (d:ℝ)≤1)
      (v : ℝ) (hv : 0≤v) (q : ℕ) (hq : q≤J) (x : Model) :
      read r d v q x≤(v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B := by
    let factor := (v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)
    have fnn : 0≤factor := mul_nonneg (pow_nonneg (div_nonneg hv d.property.le) _)
      (pow_nonneg (div_nonneg r.property.le d.property.le) _)
    have term (l : L) : v^q*‖iteratedFDeriv ℝ q (err r d l) x‖ ≤ factor*|fee l| := by
      have same := lattice_error_on_material_union χ compact l (row l)
        (fun z hz y => by simp [row,SpatialGaussianFamily.windowedOriginalTensor,image_eq_zero_of_notMem_tsupport hz])
        r (d:ℝ)
      change v^q*‖iteratedFDeriv ℝ q
          (physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l)) x‖ ≤ _
      rw [same]
      calc
        _ ≤ _ := paid l r d rd d1 v hv q hq x
        _ = factor*fee l := by dsimp [factor,fee]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) fnn
    calc
      _ ≤ ∑ l:L,factor*|fee l| := Finset.sum_le_sum fun l _ => term l
      _ = factor*(∑ l:L,|fee l|) := by rw [Finset.mul_sum]
      _ ≤ factor*B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) fnn
  have combined (r d : {s:ℝ // 0<s}) (v : ℝ) (hv : 0≤v) (q : ℕ) (x : Model) :
      v^q*‖iteratedFDeriv ℝ q (fun z => ∑ l:L,err r d l z) x‖ ≤ read r d v q x := by
    have smoothTerm (l : L) : ContDiff ℝ ∞ (err r d l) :=
      material_lattice_error_smooth N A G pol (label l) (stage l) (coeff l) (grade l)
        (χ l) (reg l) (compact l) (inside l) (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ)
    rw [iteratedFDeriv_fun_sum_apply (fun l _ => (smoothTerm l).contDiffAt.of_le (by simp))]
    calc
      _ ≤ v^q*(∑ l:L,‖iteratedFDeriv ℝ q (err r d l) x‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hv _)
      _ = read r d v q x := by dsimp only [read]; rw [Finset.mul_sum]
  refine ⟨B,hB,bound,combined,?_⟩
  intro d hd V hV ε he
  obtain ⟨limit,pos,le,small⟩ := material_mesh_limit g J hB d.property hV he
  refine ⟨limit,pos,le,?_⟩
  intro r hr v hv hV' q hq x
  exact (bound r d (hr.trans le) hd v hv q hq x).trans_lt (small (r:ℝ) r.property hr v hv hV' q hq)


/-- Pull back a complete error covector along an actual coordinate change. The
compact price contains its derivatives through order J and the derivatives of
the two-slot stress transformation, hence the derivatives of the Jacobian
through order J. It is fixed before the error field is chosen. -/
theorem compact_material_observer_error_price {S₀ : Type*} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (own obs : OpenPartialHomeomorph M Model)
    (he : own∈IsManifold.maximalAtlas IM ∞ M) (ho : obs∈IsManifold.maximalAtlas IM ∞ M)
    (jOwn jObs : S₀≃ₗ[ℝ] SymmetricSquare Model) (K : Set Model) (compact : IsCompact K)
    (overlap : ∀ x∈K,x∈obs.target ∧ obs.symm x∈own.source) (J : ℕ) :
    let R := (own:M→Model) ∘ (obs.symm:Model→M)
    let back := fun z => meanObserverStressMap jObs jOwn (fderiv ℝ R z)
    ∃ C>0,∀ h : Model→StrongDual ℝ S₀,ContDiff ℝ ∞ h → ∀ q≤J,∀ x∈K,∀ b≥0,
      (∀ i≤q,‖iteratedFDeriv ℝ i h (R x)‖≤b) →
      ‖iteratedFDeriv ℝ q (fun z => (h (R z)).comp (back z)) x‖≤C*b := by
  classical
  intro R back
  let U := obs.target ∩ (obs.symm:Model→M) ⁻¹' own.source
  have oU : IsOpen U := obs.symm.continuousOn.isOpen_inter_preimage obs.open_target own.open_source
  have KU : K⊆U := fun x hx => overlap x hx
  have sr : ContDiffOn ℝ ∞ R U := by
    intro x hx
    exact (((contMDiffAt_of_mem_maximalAtlas he hx.2).comp x
      (contMDiffAt_symm_of_mem_maximalAtlas ho hx.1)).contDiffAt).contDiffWithinAt
  have sq := (smooth_symmetric_square_transport (E:=Model) (F:=Model) (n:=∞)).comp_contDiffOn
    (sr.fderiv_of_isOpen oU (m:=∞) (by simp))
  have sb : ContDiffOn ℝ ∞ back U := by
    change ContDiffOn ℝ ∞ (fun x => jOwn.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((symmetricSquareMapL (fderiv ℝ R x)).comp jObs.toContinuousLinearEquiv.toContinuousLinearMap)) U
    exact contDiffOn_const.clm_comp (sq.clm_comp contDiffOn_const)
  obtain ⟨C₁,c₁,base⟩ := compactChartFiniteOrders (I:=Unit) J (fun _=>R) (fun _=>K)
    (fun _=>U) (fun _=>compact) (fun _=>oU) (fun _=>KU) (fun _=>sr.of_le (by simp))
  obtain ⟨C₂,c₂,hback⟩ := compactChartFiniteOrders (I:=Unit) J (fun _=>back) (fun _=>K)
    (fun _=>U) (fun _=>compact) (fun _=>oU) (fun _=>KU) (fun _=>sb.of_le (by simp))
  let T := max 1 (((J+1:ℕ):ℝ)*C₁)
  have scale (x:Model) (hx:x∈K) : spatialRowJetScale R x J≤T := by
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ ∑ _i∈Finset.range (J+1),C₁ :=
        Finset.sum_le_sum fun i hi => base () i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x hx
      _ = _ := by simp [nsmul_eq_mul]
  let lift := ContinuousLinearMap.compL ℝ S₀ S₀ ℝ
  let cost := fun q : ℕ => ∑ i∈Finset.range (q+1),(q.choose i:ℝ)*
    ((i.factorial:ℝ)*‖lift‖*T^i)*C₂
  have nn (q : ℕ) : 0≤cost q := by
    have tnn : 0≤T := zero_le_one.trans (le_max_left _ _)
    exact Finset.sum_nonneg fun i _ => by dsimp only; positivity
  let C := (∑ i∈Finset.range (J+1),cost i)+1
  have cpos : 0<C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _=>nn i) zero_lt_one
  refine ⟨C,cpos,?_⟩
  intro h sh q hq x hx b hb jets
  let H := lift ∘ h
  have sH : ContDiff ℝ ∞ H := lift.contDiff.comp sh
  have fixed (i : ℕ) (hi : i≤q) : ‖iteratedFDeriv ℝ i H (R x)‖≤‖lift‖*b :=
    (lift.norm_iteratedFDeriv_comp_left (sh.contDiffAt (x:=R x)) (by simp : (i:ℕ∞ω)≤∞)).trans
      (mul_le_mul_of_nonneg_left (jets i hi) (norm_nonneg _))
  have composed (i : ℕ) (hi : i≤q) :
      ‖iteratedFDeriv ℝ i (H ∘ R) x‖≤((i.factorial:ℝ)*‖lift‖*T^i)*b := by
    have bound := spatial_operator_comp_price R H oU isOpen_univ sr sH.contDiffOn x (KU hx)
      (mem_univ _) J i (hi.trans hq) (‖lift‖*b) (fun j hj => fixed j (hj.trans hi))
    apply bound.trans
    have nonneg : 0≤spatialRowJetScale R x J := zero_le_one.trans (le_max_left _ _)
    calc
      _ ≤ (i.factorial:ℝ)*(‖lift‖*b)*T^i := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ nonneg (scale x hx) _) (by positivity)
      _ = _ := by ring
  have prod := norm_iteratedFDerivWithin_clm_apply (sH.comp_contDiffOn sr) sb oU.uniqueDiffOn (KU hx)
    (by simp : (q:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen q oU (KU hx)] at prod
  change ‖iteratedFDeriv ℝ q (fun z => (H (R z)) (back z)) x‖≤C*b
  apply prod.trans
  calc
    _ ≤ ∑ i∈Finset.range (q+1),((q.choose i:ℝ)*((i.factorial:ℝ)*‖lift‖*T^i)*C₂)*b := by
      apply Finset.sum_le_sum
      intro i hi
      have iq := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i oU (KU hx),
        iteratedFDerivWithin_of_isOpen (q-i) oU (KU hx)]
      calc
        _ ≤ ((q.choose i:ℝ)*(((i.factorial:ℝ)*‖lift‖*T^i)*b))*C₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (composed i iq) (by positivity))
            (hback () (q-i) ((Nat.sub_le q i).trans hq) x hx) (norm_nonneg _)
            (mul_nonneg (by positivity) ((norm_nonneg _).trans (composed i iq)))
        _ = _ := by ring
    _ = cost q*b := by dsimp only [cost]; rw [Finset.sum_mul]
    _ ≤ C*b := mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun i (_:i∈Finset.range (J+1))=>nn i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))).trans (le_add_of_nonneg_right zero_le_one)) hb

private theorem weighted_material_sum_jet {L Y : Type*} [Fintype L]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : L→Model→Y) (reg : ∀ l,ContDiff ℝ ∞ (H l))
    (gain : L→ℝ) (cap : ∀ l,‖gain l‖≤1) (q : ℕ) (x : Model) :
    ‖iteratedFDeriv ℝ q (fun z => ∑ l:L,gain l • H l z) x‖ ≤
      ∑ l:L,‖iteratedFDeriv ℝ q (H l) x‖ := by
  classical
  rw [iteratedFDeriv_fun_sum_apply (fun l _ =>
    ((reg l).const_smul (gain l)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [iteratedFDeriv_const_smul_apply' (a:=gain l) ((reg l).contDiffAt.of_le (by simp)),norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (cap l)

/-- Spatially constant coefficients may be set after the mesh is chosen. This keeps
all signed stage combinations with coefficient norm at most one on the same sites,
including powers of the positive packet width in the unit interval. -/
theorem finite_material_weighted_observer_lattice_window {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {L : Type*} [Fintype L]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (label : L→Jₛ) (stage : L→MeanIntensityField A) (grade : L→ℕ)
    (coeff : ∀ l,G.Coefficients (label l) (stage l))
    (χ : L→Model→ℝ) (reg : ∀ l,ContDiff ℝ ∞ (χ l))
    (compact : ∀ l,HasCompactSupport (χ l)) (inside : ∀ l,tsupport (χ l)⊆N.domain)
    (g J : ℕ) (obs : OpenPartialHomeomorph M Model)
    (he : Lₛ.chart iₛ∈IsManifold.maximalAtlas IM ∞ M)
    (ho : obs∈IsManifold.maximalAtlas IM ∞ M) (jObs : S₀≃ₗ[ℝ] SymmetricSquare Model)
    (K : Set Model) (compactK : IsCompact K)
    (overlap : ∀ x∈K,x∈obs.target ∧ obs.symm x∈(Lₛ.chart iₛ).source) :
    let R := (Lₛ.chart iₛ:M→Model) ∘ (obs.symm:Model→M)
    let back := fun z => meanObserverStressMap jObs N.stress (fderiv ℝ R z)
    let row := fun l => G.windowedOriginalTensor pol (label l) (stage l) (grade l) (χ l)
    let own := fun (gain : L→ℝ) (r d : {s:ℝ // 0<s}) x =>
      ∑ l:L,gain l • physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l) x
    let actual := fun gain r d z => (own gain r d (R z)).comp (back z)
    ∃ B>0,(∀ gain r d z (u w : Model),
      actual gain r d z (jObs.symm (symmetricSquareProduct Model u w)) =
        own gain r d (R z) (N.stress.symm (symmetricSquareProduct Model (fderiv ℝ R z u) (fderiv ℝ R z w)))) ∧
      (∀ gain:L→ℝ,(∀ l,‖gain l‖≤1) → ∀ r d,(r:ℝ)≤(d:ℝ)→(d:ℝ)≤1→∀ v:ℝ,0≤v→∀ q≤J,∀ x∈K,
      v^q*‖iteratedFDeriv ℝ q (actual gain r d) x‖≤(v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B) ∧
      ∀ d : {s:ℝ // 0<s},(d:ℝ)≤1→∀ V:ℝ,0≤V→∀ ε>0,∃ limit>0,limit≤(d:ℝ) ∧
        ∀ r : {s:ℝ // 0<s},(r:ℝ)≤limit→∀ gain:L→ℝ,(∀ l,‖gain l‖≤1) → ∀ v:ℝ,0≤v→v≤V→∀ q≤J,∀ x∈K,
          v^q*‖iteratedFDeriv ℝ q (actual gain r d) x‖<ε := by
  classical
  intro R back row own actual
  obtain ⟨C,cpos,price⟩ := compact_material_observer_error_price
    (Lₛ.chart iₛ) obs he ho N.stress jObs K compactK overlap J
  obtain ⟨D₀,dpos,each,_,_⟩ := finite_material_lattice_window N A G pol label stage grade
    coeff χ reg compact inside g J
  let B := C*D₀
  have bpos : 0<B := mul_pos cpos dpos
  have bound (gain : L→ℝ) (hgain : ∀ l,‖gain l‖≤1) (r d : {s:ℝ // 0<s}) (rd : (r:ℝ)≤(d:ℝ)) (d1 : (d:ℝ)≤1)
      (v : ℝ) (hv : 0≤v) (q : ℕ) (hq : q≤J) (x : Model) (hx : x∈K) :
      v^q*‖iteratedFDeriv ℝ q (actual gain r d) x‖ ≤ (v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B := by
    let b := (1/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*D₀
    have bn : 0≤b := mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg zero_le_one d.property.le) _)
      (pow_nonneg (div_nonneg r.property.le d.property.le) _)) dpos.le
    let H := fun l => physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l)
    have sh₀ (l : L) : ContDiff ℝ ∞ (H l) := material_lattice_error_smooth N A G pol
      (label l) (stage l) (coeff l) (grade l) (χ l) (reg l) (compact l) (inside l)
      (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ)
    have sh : ContDiff ℝ ∞ (own gain r d) :=
      ContDiff.sum fun l _ => (sh₀ l).const_smul (gain l)
    have src (i : ℕ) (hi : i≤q) : ‖iteratedFDeriv ℝ i (own gain r d) (R x)‖≤b := by
      have point := each r d rd d1 1 zero_le_one i (hi.trans hq) (R x)
      simp only [one_pow,one_mul] at point
      apply (weighted_material_sum_jet H sh₀ gain hgain i (R x)).trans
      apply point.trans
      have scale : (1:ℝ)≤1/(d:ℝ) := (le_div_iff₀ d.property).2 (by simpa only [one_mul] using d1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ scale hi)
        (pow_nonneg (div_nonneg r.property.le d.property.le) _)) dpos.le
    have obsBound := price (own gain r d) sh q hq x hx b bn src
    calc
      _ ≤ v^q*(C*b) := mul_le_mul_of_nonneg_left obsBound (pow_nonneg hv _)
      _ = _ := by dsimp only [B,b]; rw [div_eq_mul_inv v,one_div,mul_pow]; ring
  refine ⟨B,bpos,?_,bound,?_⟩
  · intro gain r d z u w
    exact congrArg (own gain r d (R z)) (mean_observer_stress_product jObs N.stress (fderiv ℝ R z) u w)
  intro d d1 V hV ε heps
  obtain ⟨limit,pos,le,small⟩ := material_mesh_limit g J bpos d.property hV heps
  refine ⟨limit,pos,le,?_⟩
  intro r hr gain hgain v hv hvV q hq x hx
  exact (bound gain hgain r d (hr.trans le) d1 v hv q hq x hx).trans_lt (small _ r.property hr v hv hvV q hq)


/-- The same finite lattice approximates the entire material tensor in another chart.
The coordinate cost is uniform on its actual compact overlap and is bought before
any lattice spacing. No identification of the two chart Jacobians is assumed. -/
theorem finite_material_observer_lattice_window {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {L : Type*} [Fintype L]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (label : L→Jₛ) (stage : L→MeanIntensityField A) (grade : L→ℕ)
    (coeff : ∀ l,G.Coefficients (label l) (stage l))
    (χ : L→Model→ℝ) (reg : ∀ l,ContDiff ℝ ∞ (χ l))
    (compact : ∀ l,HasCompactSupport (χ l)) (inside : ∀ l,tsupport (χ l)⊆N.domain)
    (g J : ℕ) (obs : OpenPartialHomeomorph M Model)
    (he : Lₛ.chart iₛ∈IsManifold.maximalAtlas IM ∞ M)
    (ho : obs∈IsManifold.maximalAtlas IM ∞ M) (jObs : S₀≃ₗ[ℝ] SymmetricSquare Model)
    (K : Set Model) (compactK : IsCompact K)
    (overlap : ∀ x∈K,x∈obs.target ∧ obs.symm x∈(Lₛ.chart iₛ).source) :
    let R := (Lₛ.chart iₛ:M→Model) ∘ (obs.symm:Model→M)
    let back := fun z => meanObserverStressMap jObs N.stress (fderiv ℝ R z)
    let row := fun l => G.windowedOriginalTensor pol (label l) (stage l) (grade l) (χ l)
    let own := fun (r d : {s:ℝ // 0<s}) x =>
      ∑ l:L,physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l) x
    let actual := fun r d z => (own r d (R z)).comp (back z)
    ∃ B>0,(∀ r d z (u w : Model),
      actual r d z (jObs.symm (symmetricSquareProduct Model u w)) =
        own r d (R z) (N.stress.symm (symmetricSquareProduct Model (fderiv ℝ R z u) (fderiv ℝ R z w)))) ∧
      (∀ r d,(r:ℝ)≤(d:ℝ)→(d:ℝ)≤1→∀ v:ℝ,0≤v→∀ q≤J,∀ x∈K,
      v^q*‖iteratedFDeriv ℝ q (actual r d) x‖≤(v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B) ∧
      ∀ d : {s:ℝ // 0<s},(d:ℝ)≤1→∀ V:ℝ,0≤V→∀ ε>0,∃ limit>0,limit≤(d:ℝ) ∧
        ∀ r : {s:ℝ // 0<s},(r:ℝ)≤limit→∀ v:ℝ,0≤v→v≤V→∀ q≤J,∀ x∈K,
          v^q*‖iteratedFDeriv ℝ q (actual r d) x‖<ε := by
  classical
  intro R back row own actual
  obtain ⟨B,positive,value,price,select⟩ := finite_material_weighted_observer_lattice_window
    N A G pol label stage grade coeff χ reg compact inside g J obs he ho jObs K compactK overlap
  let gain : L→ℝ := fun _ => 1
  have cap (l:L) : ‖gain l‖≤1 := by simp [gain]
  refine ⟨B,positive,?_,?_,?_⟩
  · intro r d z u w
    simpa only [gain,one_smul] using value gain r d z u w
  · intro r d rd d1 v hv q hq x hx
    simpa only [gain,one_smul] using price gain cap r d rd d1 v hv q hq x hx
  · intro d d1 V hV ε heps
    obtain ⟨limit,pos,le,all⟩ := select d d1 V hV ε heps
    refine ⟨limit,pos,le,?_⟩
    intro r hr v hv hvV q hq x hx
    simpa only [gain,one_smul] using all r hr gain cap v hv hvV q hq x hx


end PlacedSpatialTable

end RealizedRowPart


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

section RadialField

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [MeasurableSpace Z₀] [BorelSpace Z₀]
  {eb₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {dRow : (CriticalEmbedding.E n) → (CriticalEmbedding.E n) →L[ℝ] Vg →L[ℝ] (CriticalEmbedding.E qFrame)}
  {ξ₀ : (CriticalEmbedding.E n) × Z₀ → StrongDual ℝ (CriticalEmbedding.E n)} {o₀ : (CriticalEmbedding.E n) × Z₀}

private abbrev radialBasePoint (p : Model × (Z₀ × ℝ)) : Model × Z₀ := (p.1,p.2.1)

private abbrev radialFactor (p : Model × (Z₀ × ℝ)) : ℝ := 1+p.2.2

/-- The native physical pencil on the product of its angular chart and
one independent positive radial coordinate. The Hessian dilates with
the phase. A reciprocal change of the two real kernel frames keeps the
position matrix fixed. -/
def radialAngularField (G : NativeAngularField N eb₀ dRow ξ₀ o₀)
    (coeff : Model × (Z₀ × ℝ) → ℝ)
    (reg : ContDiffOn ℝ ∞ coeff (radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p}))
    (nz : ∀ p ∈ radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p},coeff p ≠ 0) :
    NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
      (o₀.1,(o₀.2,0)) := by
  let base := fun p : Model × (Z₀ × ℝ) => radialBasePoint p
  let a := fun p : Model × (Z₀ × ℝ) => radialFactor p
  let O := base ⁻¹' G.guard ∩ {p | 0 < a p}
  have bs : ContDiff ℝ ∞ base := by dsimp [base,radialBasePoint]; fun_prop
  have asmo : ContDiff ℝ ∞ a := by dsimp [a,radialFactor]; fun_prop
  have maps : MapsTo base O G.guard := fun _ hp => hp.1
  refine
    { guard := O
      isOpen_guard := (G.isOpen_guard.preimage bs.continuous).inter (isOpen_lt continuous_const asmo.continuous)
      anchor := ⟨G.anchor,by simp [a,radialFactor]⟩
      inDomain := fun _ hp => G.inDomain _ hp.1
      right := fun p l => coeff p • G.right (base p) l
      left := fun p l => (coeff p)⁻¹ • G.left (base p) l
      hessian := fun p => a p • G.hessian (base p)
      face := asmo.contDiffOn.smul (G.face.comp bs.contDiffOn maps)
      smoothRight := fun l => reg.smul ((G.smoothRight l).comp bs.contDiffOn maps)
      smoothLeft := fun l => (reg.inv nz).smul ((G.smoothLeft l).comp bs.contDiffOn maps)
      smoothHessian := asmo.contDiffOn.smul (G.smoothHessian.comp bs.contDiffOn maps)
      physical := fun p hp => (native_sample_radial N.stress (N.metric p.1) eb₀ (N.row p.1)
        (dRow p.1) _ _ _ _ (G.physical _ hp.1) (a p) (coeff p) hp.2 (nz p hp)).1 }

/-- Common real and imaginary ground-amplitude change under a positive
radial dilation. The fourth root comes from the determinant of the
actual imaginary Hessian in the Gaussian mass. -/
def radialGroundGain (n:ℕ) (α:ℝ) : ℝ := Real.sqrt (Real.sqrt (α^n))/α

theorem radialGroundGain_pos (n:ℕ) {α:ℝ} (pos:0<α) : 0<radialGroundGain n α :=
  div_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (pow_pos pos n))) pos

theorem radialGroundGain_smooth (n:ℕ) : ContDiffOn ℝ ∞ (radialGroundGain n) (Ioi 0) := by
  exact (((contDiffOn_id.pow n).sqrt (fun x hx=>(pow_pos hx n).ne')).sqrt
    (fun x hx=>(Real.sqrt_pos.mpr (pow_pos hx n)).ne')).div contDiffOn_id (fun _ hx=>hx.ne')

/-- Joint angular-radial source with the original full covector as its
pointwise unit mean. The rescaling uses the two actual Gaussian masses,
so the radial law may be any fixed probability on the admitted interval. -/
theorem exists_balanced_radial_field_with_frames (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      (∀ p,let gain:=radialGroundGain n (radialFactor p)/(radialFactor p)
        R.right p=(fun i=>gain • G.right (radialBasePoint p) i) ∧
        R.left p=(fun i=>gain⁻¹ • G.left (radialBasePoint p) i)) ∧
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      (∀ p,0<radialFactor p → ∀l:Fin 2,R.realGround l p =
        radialGroundGain n (radialFactor p) • G.realGround l (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  classical
  let base := fun p : Model × (Z₀ × ℝ) => radialBasePoint p
  let a := fun p : Model × (Z₀ × ℝ) => radialFactor p
  let O := base ⁻¹' G.guard ∩ {p | 0 < a p}
  have bs : ContDiff ℝ ∞ base := by dsimp [base,radialBasePoint]; fun_prop
  have asmo : ContDiff ℝ ∞ a := by dsimp [a,radialFactor]; fun_prop
  have maps : MapsTo base O G.guard := fun _ hp => hp.1
  let plain := radialAngularField N G (fun _ => 1) contDiffOn_const (fun _ _ => one_ne_zero)
  have op : plain.guard = O := rfl
  let m := fun p => G.gaussianMass (base p)
  let m' := plain.gaussianMass
  have hmass (p) (hp : p ∈ O) : 0 < m p :=
    nativeGaussianMass_pos _ (G.damping_definite _ hp.1)
  have hmass' (p) (hp : p ∈ O) : 0 < m' p :=
    nativeGaussianMass_pos _ (plain.damping_definite _ (op.symm ▸ hp))
  let c := fun p => radialGroundGain n (a p)/(a p)
  have cpos (p) (hp:p∈O) : 0<c p := div_pos (radialGroundGain_pos n hp.2) hp.2
  have reg : ContDiffOn ℝ ∞ c O :=
    ((radialGroundGain_smooth n).comp asmo.contDiffOn (fun p hp=>hp.2)).div
      asmo.contDiffOn (fun p hp=>hp.2.ne')
  let R := radialAngularField N G c reg (fun p hp => (cpos p hp).ne')
  refine ⟨R,fun _=>⟨rfl,rfl⟩,rfl,fun _ => rfl,?_,?_⟩
  · intro p pos l
    change N.groundVector p.1 (a p • ξ₀ (base p)) (c p • G.right (base p) l)=_
    have gain : a p*c p=radialGroundGain n (a p) := by dsimp only [c]; field_simp [pos.ne']
    rw [←gain]
    simp [NativeAngularField.realGround,NormalMeanChart.groundVector,NormalMeanChart.primaryVector,
      metricRowCoefficient,mixedStressCovector,ContinuousLinearMap.smul_comp,smul_smul,mul_comm]
  intro p hp
  have hpO : p ∈ O := hp
  have ht := hpO.2
  have hc := cpos p hpO
  let orig := ξ₀ (base p)
  let b := G.right (base p)
  have mixed (t s : ℝ) (ξ β : StrongDual ℝ Model) :
      mixedStressCovector N.stress (t • ξ) (s • β) = (t*s) • mixedStressCovector N.stress ξ β := by
    ext q
    simp [mixedStressCovector,ContinuousLinearMap.comp_apply,mul_assoc]
  have ground (l : Fin 2) : N.groundVector p.1 (a p • orig) (c p • b l) =
      (a p*c p) • N.groundVector p.1 orig (b l) := by
    simp only [NormalMeanChart.groundVector,NormalMeanChart.primaryVector,mixed,metricRowCoefficient,
      ContinuousLinearMap.smul_comp,map_smul]
  have energy : N.groundEnergy p.1 (a p • orig) (c p • b 0) (c p • b 1) =
      (a p*c p)^2 * N.groundEnergy p.1 orig (b 0) (b 1) := by
    simp only [NormalMeanChart.groundEnergy,ground,norm_smul,Real.norm_eq_abs,
      abs_of_pos (mul_pos ht hc)]
    ring
  have balance : m' p * ((a p)^2 * c p)^2 = m p := by
    let H₀:=G.hessian (base p)
    have mass := nativeHessian_standard_mass H₀ (G.physical _ hpO.1).2.2.1
      (G.physical _ hpO.1).2.2.2.2.1
    have mass' := nativeHessian_standard_mass (plain.hessian p) (plain.physical p hp).2.2.1
      (plain.physical p hp).2.2.2.2.1
    change m p = _ at mass
    change m' p = _ at mass'
    have matrix : realDampingMatrix (plain.hessian p) = a p • realDampingMatrix H₀ := by
      ext i j
      change ((a p) • H₀ i j).im=a p*(H₀ i j).im
      simp [Complex.real_smul]
    have scaled : m' p * Real.sqrt ((a p)^n)=m p := by
      rw [mass,mass',matrix,Matrix.det_smul,Fintype.card_fin,Real.sqrt_mul (pow_nonneg ht.le n)]
      have hdet := (realDampingMatrix_pos H₀ (G.physical _ hpO.1).2.2.1
        (G.physical _ hpO.1).2.2.2.2.1).det_pos
      field_simp [(Real.sqrt_pos.mpr (pow_pos ht n)).ne',(Real.sqrt_pos.mpr hdet).ne']
    have gain : (a p)^2*c p=Real.sqrt (Real.sqrt ((a p)^n)) := by
      dsimp [c,radialGroundGain]
      field_simp [ht.ne']
    rw [gain,Real.sq_sqrt (Real.sqrt_nonneg _),scaled]
  constructor
  · change (m' p*(1/2:ℝ)*N.groundEnergy p.1 (a p • orig) (c p • b 0) (c p • b 1)) •
        mixedStressCovector N.stress (a p • orig) (a p • orig) =
      (m p*(1/2:ℝ)*N.groundEnergy p.1 orig (b 0) (b 1)) • mixedStressCovector N.stress orig orig
    rw [energy,mixed,smul_smul,← balance]
    congr 1
    ring
  · exact (native_sample_radial N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
      _ _ _ _ (G.physical _ hpO.1) (a p) (c p) ht hc.ne').2

theorem exists_balanced_radial_field_with_ground (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      (∀ p,0<radialFactor p → ∀l:Fin 2,R.realGround l p =
        radialGroundGain n (radialFactor p) • G.realGround l (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  obtain ⟨R,_,ground⟩:=exists_balanced_radial_field_with_frames N G
  exact ⟨R,ground⟩

/-- Forget only the explicit formula for the two ground polarizations. -/
theorem exists_balanced_radial_field (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  obtain ⟨R,guard,hessian,_,law⟩:=exists_balanced_radial_field_with_ground N G
  exact ⟨R,guard,hessian,law⟩

end RadialField

/-- Retain the original phase chart, complex Hessian, both ground polarizations
and the translated angular support which produced one physical Haar column. -/
structure MaterialHaarField (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
    (eb : Basis (Fin n) ℝ Model) (k : ℕ) (body : Set (NativeMarkSource 96 k))
    (O : Set Model) (r : ℝ) (mark : Model→body→MeanAngularMark n) where
  anchor : Model × NativeMarkSource 96 k
  frequency : Model × NativeMarkSource 96 k → StrongDual ℝ Model
  angular : NativeAngularField N eb (fderiv ℝ N.row) frequency anchor
  offset : Model→NativeMarkSource 96 k
  offsetSmooth : ContDiffOn ℝ ∞ offset O
  inside : ∀ z∈O,∀ t : body,(z,offset z+r • t.val)∈angular.guard
  realizes : ∀ z∈O,∀ t : body,let p := (z,offset z+r • t.val)
    mark z t=N.complexColumnMark z (frequency p) (angular.right p 0) (angular.right p 1) (angular.gaussianMass p)

/-- Read the two Hessian forms and both ground vectors before angular integration. -/
def MaterialHaarField.gaussianParameters {eb : Basis (Fin n) ℝ Model} {k:ℕ}
    {B₀:Set (NativeMarkSource 96 k)} {O:Set Model} {radius:ℝ} {mark:Model→B₀→MeanAngularMark n}
    {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (shader:MaterialHaarField N eb k B₀ O radius mark) (z:Model) (shift:NativeMarkSource 96 k) :=
  let p:=(z,shader.offset z+shift)
  let coord:=EuclideanSpace.equiv (Fin n) ℝ
  (shader.frequency p,(markHessianForm (shader.angular.hessian p) coord Complex.imCLM,
    (markHessianForm (shader.angular.hessian p) coord Complex.reCLM,
      (shader.angular.realGround 0 p,shader.angular.realGround 1 p))))


/-- The ordinary spectral ratio uses the two actual kernel frames of the field. -/
def MaterialHaarField.ratioAtShift {eb:Basis (Fin n) ℝ Model} {k:ℕ}
    {B₀:Set (NativeMarkSource 96 k)} {O:Set Model} {radius:ℝ} {mark:Model→B₀→MeanAngularMark n}
    {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (field:MaterialHaarField N eb k B₀ O radius mark) (z:Model) (shift:NativeMarkSource 96 k) : ℝ :=
  let p:=(z,field.offset z+shift)
  nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
    (field.frequency p) (field.angular.right p) (field.angular.left p) (field.angular.hessian p)

def MaterialHaarField.physicalPairAtShift {eb:Basis (Fin n) ℝ Model} {k:ℕ}
    {B₀:Set (NativeMarkSource 96 k)} {O:Set Model} {radius:ℝ} {mark:Model→B₀→MeanAngularMark n}
    {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (field:MaterialHaarField N eb k B₀ O radius mark) (z:Model) (shift:NativeMarkSource 96 k) :=
  let p:=(z,field.offset z+shift)
  (nativePhysicalPair N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
    (field.frequency p) (field.angular.right p) (field.angular.left p),field.angular.hessian p)

abbrev RadialGaussianTuple (m:ℕ) :=
  StrongDual ℝ (CriticalEmbedding.E m) ×
    (ChartForm (CriticalEmbedding.E m) × (ChartForm (CriticalEmbedding.E m) ×
      (CriticalEmbedding.E (criticalDim m) × CriticalEmbedding.E (criticalDim m))))

def radialGaussianParameters (n:ℕ) (α:ℝ) (v:RadialGaussianTuple n) : RadialGaussianTuple n :=
  (α • v.1,(α • v.2.1,(α • v.2.2.1,
    (radialGroundGain n α • v.2.2.2.1,radialGroundGain n α • v.2.2.2.2))))

theorem radialGaussianParameters_smooth (n:ℕ) :
    ContDiffOn ℝ ∞ (fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2)
      ((Ioi 0)×ˢuniv) := by
  have smooth := (radialGroundGain_smooth n).comp contDiff_fst.contDiffOn (fun _ h=>h.1)
  exact (contDiffOn_fst.smul (contDiff_fst.comp contDiff_snd).contDiffOn).prodMk
    ((contDiffOn_fst.smul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).prodMk
      ((contDiffOn_fst.smul (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn).prodMk
        ((smooth.smul (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn).prodMk
          (smooth.smul (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn))))

private theorem radialHessianForm_smul (α:ℝ) (H:Matrix (Fin n) (Fin n) ℂ)
    (part:ℂ→L[ℝ]ℝ) :
    markHessianForm (α • H) (EuclideanSpace.equiv (Fin n) ℝ) part =
      α • markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part := by
  ext u v
  simp [markHessianForm,materialPhaseBilinear,Matrix.smul_apply,map_smul,Finset.mul_sum,
    smul_eq_mul,mul_left_comm,mul_assoc,mul_comm]

/-- Reserve the last ordinary free coordinate for an independent radial
draw. The rectangular pivot coordinates stay in the original sheet. -/
def nativeRadialSourceSplit (k : ℕ) :
    NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p.1,fun i => p.2 i.succ),p.2 0)
      invFun := fun p => (p.1.1,Fin.cons p.2 p.1.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        apply Prod.ext rfl
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨w,t⟩,s⟩
        rfl }

def nativeRadialInterval : Set ℝ := Icc (-(1/2:ℝ)) (1/2:ℝ)

theorem nativeRadialInterval_mass : (volume : Measure ℝ) nativeRadialInterval = 1 := by
  norm_num [nativeRadialInterval,Real.volume_Icc]

def nativeRadialBody {k : ℕ} (K : Set (NativeMarkSource 96 k)) : Set (NativeMarkSource 96 (k+1)) :=
  nativeRadialSourceSplit k ⁻¹' (K ×ˢ nativeRadialInterval)

def nativeRadialLaw {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) : Measure (NativeMarkSource 96 (k+1)) :=
  (μ.prod (volume : Measure ℝ)).map (nativeRadialSourceSplit k).symm

theorem nativeRadialLaw_haar {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure] :
    (nativeRadialLaw μ).IsAddHaarMeasure := by unfold nativeRadialLaw; infer_instance

theorem nativeRadialBody_compact {k : ℕ} {K : Set (NativeMarkSource 96 k)} (hK : IsCompact K) :
    IsCompact (nativeRadialBody K) := by
  exact (nativeRadialSourceSplit k).toHomeomorph.isCompact_preimage.mpr (hK.prod isCompact_Icc)

def nativeRadialAngularKey {k : ℕ} (K : Set (NativeMarkSource 96 k)) (t : nativeRadialBody K) : K :=
  ⟨(nativeRadialSourceSplit k t.val).1,t.property.1⟩

theorem nativeRadialAngularKey_continuous {k : ℕ} (K : Set (NativeMarkSource 96 k)) :
    Continuous (nativeRadialAngularKey K) :=
  (continuous_fst.comp ((nativeRadialSourceSplit k).continuous.comp continuous_subtype_val)).subtype_mk _

/-- The newly elected sheet has precisely the product of the original
angular Haar measure and Lebesgue measure on the fixed radial interval.
In particular its angular marginal has the original unnormalised mass. -/
theorem nativeRadialLaw_joint {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (K : Set (NativeMarkSource 96 k)) (hK : IsCompact K) :
    (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)).map
      (fun t : nativeRadialBody K => nativeRadialSourceSplit k t.val) =
      (μ.restrict K).prod ((volume : Measure ℝ).restrict nativeRadialInterval) := by
  letI := nativeRadialLaw_haar μ
  let L := nativeRadialSourceSplit k
  have whole := (compactMaterialHaar_spec (nativeRadialBody K) (nativeRadialLaw μ)
    (nativeRadialBody_compact hK)).2
  have pre : L.symm ⁻¹' nativeRadialBody K = K ×ˢ nativeRadialInterval := by
    ext p
    simp [nativeRadialBody,L]
  rw [show (fun t : nativeRadialBody K => nativeRadialSourceSplit k t.val) =
      (L : _ → _) ∘ Subtype.val from rfl,
    ←Measure.map_map L.continuous.measurable measurable_subtype_coe,whole]
  change ((Measure.map L.symm (μ.prod volume)).restrict (nativeRadialBody K)).map L = _
  rw [Measure.restrict_map L.symm.continuous.measurable (nativeRadialBody_compact hK).measurableSet,
    pre,Measure.map_map L.continuous.measurable L.symm.continuous.measurable,
    show (L : _ → _) ∘ L.symm = id from funext L.apply_symm_apply,Measure.map_id,
    Measure.prod_restrict]

theorem nativeRadialLaw_angular {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (K : Set (NativeMarkSource 96 k)) (hK : IsCompact K) :
    (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)).map (nativeRadialAngularKey K) =
      compactMaterialHaar K μ := by
  have embed := MeasurableEmbedding.subtypeVal hK.measurableSet
  apply embed.map_injective
  rw [Measure.map_map embed.measurable (nativeRadialAngularKey_continuous K).measurable,
    (compactMaterialHaar_spec K μ hK).2]
  change Measure.map (Prod.fst ∘ (fun t : nativeRadialBody K => nativeRadialSourceSplit k t.val)) _ = _
  rw [←Measure.map_map measurable_fst ((nativeRadialSourceSplit k).continuous.measurable.comp measurable_subtype_coe),
    nativeRadialLaw_joint μ K hK,Measure.map_fst_prod,Measure.restrict_apply_univ,
    nativeRadialInterval_mass,one_smul]

/-- Early bounds for the dilation map itself. Its argument contains all
five Gaussian coefficients and the positive radial factor. -/
theorem radialGaussianParameters_compact_price (n J:ℕ) (r value:ℝ) :
    ∃price>0,∀α∈Icc 1 (1+r),∀q:RadialGaussianTuple n,‖q‖≤value→∀l≤J,
      ‖iteratedFDeriv ℝ l (fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2)
        (α,q)‖≤price := by
  let K:=Icc 1 (1+r) ×ˢ Metric.closedBall (0:RadialGaussianTuple n) value
  let Ω:=(Ioi 0: Set ℝ) ×ˢ (univ:Set (RadialGaussianTuple n))
  have inside : K⊆Ω := fun _ h=>⟨zero_lt_one.trans_le h.1.1,mem_univ _⟩
  obtain ⟨price,pos,bound⟩:=compactChartFiniteOrders J
    (fun _:Unit=>(fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2)) (fun _=>K) (fun _=>Ω)
    (fun _=>isCompact_Icc.prod (isCompact_closedBall _ _)) (fun _=>isOpen_Ioi.prod isOpen_univ)
    (fun _=>inside) (fun _=>(radialGaussianParameters_smooth n).of_le (by simp))
  exact ⟨price,pos,fun α ha q hq l hl=>bound () l hl (α,q) ⟨ha,by simpa using hq⟩⟩

theorem nativeRadialSourceSplit_contracts (k:ℕ) (t:NativeMarkSource 96 (k+1)) :
    ‖nativeRadialSourceSplit k t‖≤‖t‖ := by
  change max (max ‖t.1‖ ‖fun i:Fin k=>t.2 i.succ‖) ‖t.2 0‖≤max ‖t.1‖ ‖t.2‖
  have drop : ‖fun i:Fin k=>t.2 i.succ‖≤‖t.2‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i=>norm_le_pi_norm t.2 i.succ
  exact max_le (max_le (le_max_left _ _) (drop.trans (le_max_right _ _)))
    ((norm_le_pi_norm t.2 0).trans (le_max_right _ _))

/-- The real radial coordinate is affine on the full material source.
Its first derivative is bounded independently of the number of marks;
every higher derivative is zero. -/
theorem radial_affine_price {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l:X→L[ℝ]ℝ) {a b:ℝ} (Z:Set X) (v:{w:ℝ//0<w}) (hv:(v:ℝ)≤1) (J:ℕ)
    (slope:‖l‖≤b) (value:∀x∈Z,‖a+l x‖≤b) (positive:0≤b) :
    WeightedJetBound J v Z (fun x=>a+l x) b := by
  refine ⟨positive,?_⟩
  intro k hk x hx
  rcases k with _|k
  · simpa using value x hx
  have df:fderiv ℝ (fun z=>a+l z)=fun _=>l := funext fun z=>(l.hasFDerivAt.const_add a).fderiv
  rcases k with _|k
  · rw [pow_one,norm_iteratedFDeriv_one,df]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans slope
  · rw [←norm_iteratedFDeriv_fderiv,df,iteratedFDeriv_succ_const]
    simp [positive]

/-- Elect the joint sheet before the spatial Gaussian plans are selected.
Its column descends pointwise to the old angular mark, while its phase
runs over an actual interval of length `r` on every directional fiber. -/
theorem MaterialHaarField.radial_parameters_with_pair {eb : Basis (Fin n) ℝ Model} {k : ℕ}
    {K : Set (NativeMarkSource 96 k)} {O : Set Model} {r : ℝ} (hr : 0<r)
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {mark : Model→K→MeanAngularMark n}
    (shader : MaterialHaarField N eb k K O r mark) :
    ∃ mark' : Model→nativeRadialBody K→MeanAngularMark n,
      ∃ shader' : MaterialHaarField N eb (k+1) (nativeRadialBody K) O r mark',
        (∀z:Model,∀shift:NativeMarkSource 96 (k+1),
          let read:=nativeRadialSourceSplit k shift
          let α:=1+r/2+read.2
          0<α → shader'.gaussianParameters z shift =
            radialGaussianParameters n α (shader.gaussianParameters z read.1) ∧
            let oldPair:=shader.physicalPairAtShift z read.1
            shader'.physicalPairAtShift z shift=((oldPair.1.1,α • oldPair.1.2),α • oldPair.2)) ∧
        ∀z∈O,∀t:nativeRadialBody K,
          let key := nativeRadialAngularKey K t
          let old := (z,shader.offset z+r • key.val)
          let node := (z,shader'.offset z+r • t.val)
          let α := 1+r*((nativeRadialSourceSplit k t.val).2+1/2)
          shader'.frequency node=α • shader.frequency old ∧
          shader'.angular.hessian node=α • shader.angular.hessian old ∧
          N.primaryIntegrand z (mark' z t)=N.primaryIntegrand z (mark z key) ∧
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader'.frequency node) (shader'.angular.right node) (shader'.angular.left node)
            (shader'.angular.hessian node) =
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader.frequency old) (shader.angular.right old) (shader.angular.left old)
            (shader.angular.hessian old) := by
  classical
  let L := nativeRadialSourceSplit k
  let point := fun p : Model × NativeMarkSource 96 (k+1) => (p.1,L p.2)
  have sPoint : ContDiff ℝ ∞ point := contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
  obtain ⟨R,frames,guard,hessian,ground,column⟩ := exists_balanced_radial_field_with_frames N shader.angular
  let anchor := (shader.anchor.1,L.symm (shader.anchor.2,0))
  let frequency := fun p => radialFactor (point p) • shader.frequency (radialBasePoint (point p))
  have atAnchor : point anchor = (shader.anchor.1,(shader.anchor.2,0)) := by simp [point,anchor]
  let field : NativeAngularField N eb (fderiv ℝ N.row) frequency anchor :=
    { guard := point ⁻¹' R.guard
      isOpen_guard := R.isOpen_guard.preimage sPoint.continuous
      anchor := atAnchor.symm ▸ R.anchor
      inDomain := fun _ hp => R.inDomain _ hp
      right := fun p => R.right (point p)
      left := fun p => R.left (point p)
      hessian := fun p => R.hessian (point p)
      face := R.face.comp sPoint.contDiffOn (fun _ hp => hp)
      smoothRight := fun j => (R.smoothRight j).comp sPoint.contDiffOn (fun _ hp => hp)
      smoothLeft := fun j => (R.smoothLeft j).comp sPoint.contDiffOn (fun _ hp => hp)
      smoothHessian := R.smoothHessian.comp sPoint.contDiffOn (fun _ hp => hp)
      physical := fun _ hp => R.physical _ hp }
  let off := fun z => L.symm (shader.offset z,r/2)
  let eval := fun z (t:nativeRadialBody K) => (z,off z+r • t.val)
  let val := fun z (t:nativeRadialBody K) => (z,shader.offset z+r • (nativeRadialAngularKey K t).val)
  let α := fun (t:nativeRadialBody K) => 1+r*((L t.val).2+1/2)
  have base (z : Model) (t:nativeRadialBody K) : radialBasePoint (point (eval z t))=val z t := by
    simp [radialBasePoint,point,eval,val,off,nativeRadialAngularKey,L]
  have factor (z : Model) (t:nativeRadialBody K) : radialFactor (point (eval z t))=α t := by
    simp [radialFactor,point,eval,off,α]
    ring
  have inside z (hz:z∈O) (t:nativeRadialBody K) : point (eval z t)∈R.guard := by
    rw [guard]
    refine ⟨base z t ▸ shader.inside z hz _,?_⟩
    change 0<radialFactor (point (eval z t))
    rw [factor]
    have low : -(1/2:ℝ)≤(L t.val).2 := t.property.2.1
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le (by linarith))
  let mark' := fun z t => N.complexColumnMark z (frequency (eval z t)) (field.right (eval z t) 0)
    (field.right (eval z t) 1) (field.gaussianMass (eval z t))
  let shader' : MaterialHaarField N eb (k+1) (nativeRadialBody K) O r mark' :=
    { anchor := anchor,frequency := frequency,angular := field,offset := off
      offsetSmooth := L.symm.contDiff.comp_contDiffOn (shader.offsetSmooth.prodMk contDiffOn_const)
      inside := inside,realizes := fun _ _ _ => rfl }
  refine ⟨mark',shader',?_,?_⟩
  · intro z shift read α pos
    let p := (z,off z+shift)
    have old : radialBasePoint (point p)=(z,shader.offset z+read.1) := by
      simp [p,radialBasePoint,point,off,read,L]
    have radial : radialFactor (point p)=α := by
      dsimp only [radialFactor,point,p,off,α,read]
      rw [_root_.map_add,L.apply_symm_apply]
      simp; ring
    have hess := hessian (point p)
    have gvec (l:Fin 2) := ground (point p) (radial.symm ▸ pos) l
    constructor
    · change (frequency p,(markHessianForm (R.hessian (point p)) _ Complex.imCLM,
        (markHessianForm (R.hessian (point p)) _ Complex.reCLM,
        (R.realGround 0 (point p),R.realGround 1 (point p)))))=_
      simp only [frequency,hess,gvec,radial,old,radialHessianForm_smul]
      rfl
    · let x:=(z,shader.offset z+read.1)
      let c:=radialGroundGain n α/α
      have prim : R.right (point p)=(fun i=>c • shader.angular.right x i) ∧
          R.left (point p)=(fun i=>c⁻¹ • shader.angular.left x i) := by
        simpa only [radial,old] using frames (point p)
      have phase : frequency p=α • shader.frequency x := by simp only [frequency,radial,old,x]
      have hess' : R.hessian (point p)=α • shader.angular.hessian x := by
        simpa only [radial,old] using hess
      have symmPair:=native_pair_radial N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
        (shader.frequency x) (shader.angular.right x) (shader.angular.left x) α c
        (div_pos (radialGroundGain_pos n pos) pos).ne'
      change (nativePhysicalPair N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
        (frequency p) (R.right (point p)) (R.left (point p)),R.hessian (point p))=_
      rw [phase,prim.1,prim.2,symmPair,hess']
      rfl
  intro z hz t
  have hit := column (point (eval z t)) (inside z hz t)
  refine ⟨?_,?_,?_,?_⟩
  · change radialFactor (point (eval z t)) • shader.frequency (radialBasePoint (point (eval z t))) = _
    rw [factor,base]
  · change R.hessian (point (eval z t))=_
    rw [hessian,factor,base]
  · rw [shader.realizes z hz (nativeRadialAngularKey K t)]
    change N.primaryIntegrand z (N.complexColumnMark _ _ _ _ _) =
      N.primaryIntegrand z (N.complexColumnMark _ _ _ _ _)
    rw [N.complexColumnMark_value,N.complexColumnMark_value]
    change R.unitColumn (point (eval z t))=shader.angular.unitColumn (val z t)
    rw [hit.1,base]
  · simpa only [base] using hit.2

theorem MaterialHaarField.radial_parameters {eb : Basis (Fin n) ℝ Model} {k : ℕ}
    {K : Set (NativeMarkSource 96 k)} {O : Set Model} {r : ℝ} (hr : 0<r)
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {mark : Model→K→MeanAngularMark n}
    (shader : MaterialHaarField N eb k K O r mark) :
    ∃ mark' : Model→nativeRadialBody K→MeanAngularMark n,
      ∃ shader' : MaterialHaarField N eb (k+1) (nativeRadialBody K) O r mark',
        (∀z:Model,∀shift:NativeMarkSource 96 (k+1),
          let read:=nativeRadialSourceSplit k shift
          let α:=1+r/2+read.2
          0<α → shader'.gaussianParameters z shift =
            radialGaussianParameters n α (shader.gaussianParameters z read.1)) ∧
        ∀z∈O,∀t:nativeRadialBody K,
          let key := nativeRadialAngularKey K t
          let old := (z,shader.offset z+r • key.val)
          let node := (z,shader'.offset z+r • t.val)
          let α := 1+r*((nativeRadialSourceSplit k t.val).2+1/2)
          shader'.frequency node=α • shader.frequency old ∧
          shader'.angular.hessian node=α • shader.angular.hessian old ∧
          N.primaryIntegrand z (mark' z t)=N.primaryIntegrand z (mark z key) ∧
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader'.frequency node) (shader'.angular.right node) (shader'.angular.left node)
            (shader'.angular.hessian node) =
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader.frequency old) (shader.angular.right old) (shader.angular.left old)
            (shader.angular.hessian old) := by
  obtain ⟨mark',field,formula,realized⟩:=shader.radial_parameters_with_pair hr
  exact ⟨mark',field,fun z shift h=>(formula z shift h).1,realized⟩

/-- The same elected radial shader, retaining just the physical source,
its mass-balanced column, spectrum and Hessian. -/
theorem MaterialHaarField.radial {eb : Basis (Fin n) ℝ Model} {k : ℕ}
    {K : Set (NativeMarkSource 96 k)} {O : Set Model} {r : ℝ} (hr : 0<r)
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {mark : Model→K→MeanAngularMark n}
    (shader : MaterialHaarField N eb k K O r mark) :
    ∃ mark' : Model→nativeRadialBody K→MeanAngularMark n,
      ∃ shader' : MaterialHaarField N eb (k+1) (nativeRadialBody K) O r mark',
        ∀z∈O,∀t:nativeRadialBody K,
          let key := nativeRadialAngularKey K t
          let old := (z,shader.offset z+r • key.val)
          let node := (z,shader'.offset z+r • t.val)
          let α := 1+r*((nativeRadialSourceSplit k t.val).2+1/2)
          shader'.frequency node=α • shader.frequency old ∧
          shader'.angular.hessian node=α • shader.angular.hessian old ∧
          N.primaryIntegrand z (mark' z t)=N.primaryIntegrand z (mark z key) ∧
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader'.frequency node) (shader'.angular.right node) (shader'.angular.left node)
            (shader'.angular.hessian node) =
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader.frequency old) (shader.angular.right old) (shader.angular.left old)
            (shader.angular.hessian old) := by
  obtain ⟨mark',shader',_,read⟩:=shader.radial_parameters hr
  exact ⟨mark',shader',read⟩

/-- One selected normal box yields the same Haar law and full physical
column throughout its material ball. A sign bound for a stress changes
neither the cell nor the angular radius used in the integral. -/
theorem ActualNormalBox.haar_column_with_field
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(law l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (support l k)) (mass : ∀ l k,0<law l k (support l k))
    (r sg : ℝ) (y : Model) (v : Vg) (rad : ℝ)
    (box : ActualNormalBox (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      j₀ basis₀ met eb chart i law support r sg N y v rad) :
    0<rad ∧ ∃ l : pencilShell,∃ k : ℕ,∃ mark : Model→support l k→MeanAngularMark n,
      let ν := compactMaterialHaar (support l k) (law l k)
      0<ν univ ∧ Nonempty (MaterialHaarField N eb k (support l k) (Metric.ball y rad) r mark) ∧ ContDiffOn ℝ ∞ (fun z => N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
      ∀ z∈Metric.ball y rad,
        Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
        ∀ w∈Metric.ball v rad, (∀ t,0<sg*N.primaryIntegrand z (mark z t) w) ∧
          0<sg*N.primaryColumn z ν (mark z) w := by
  classical
  let Shell := pencilShell
  subst j₀
  obtain ⟨w,R,wR,reserve⟩ := box
  obtain ⟨margin,T,hT,x,pivot,source,cell,atStress,sign,hr,hscale,constant,
    op,sm,hrad,dom,price⟩ := reserve
  let l : Shell := ⟨x.val.1,R.subset x.property.1⟩
  let Bdy := support l cell.d
  let ν := compactMaterialHaar Bdy (law l cell.d)
  letI : (law l cell.d).IsAddHaarMeasure := isHaar l cell.d
  letI : CompactSpace Bdy := isCompact_iff_compactSpace.mp (compact l cell.d)
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec Bdy (law l cell.d) (compact l cell.d)).1
  let stem := (w,T)
  let jet := frozen_mean_jet N stem
  let offset := fun z => cell.sectionPoint (jet z)
  let markPoint := fun (z : Model) (t : Bdy) => (jet z,offset z+r • t.val)
  let ξ := fun z (t : Bdy) => source.chart (1,cell.angle (markPoint z t))
  let geom := EuclideanSpace.equiv (Fin n) ℝ
  let damp := fun z (t : Bdy) => markHessianForm (cell.hessian (markPoint z t)) geom Complex.imCLM
  let mark := fun z (t : Bdy) => N.complexColumnMark z (ξ z t) (cell.right (markPoint z t) 0)
    (cell.right (markPoint z t) 1) (1*nativeGaussianMass (damp z t)*1)
  have one (z : Model) (hz : z∈Metric.ball y rad) :
      Integrable (fun t : Bdy => N.primaryIntegrand z (mark z t)) ν ∧ 0<ν univ ∧
      ∀ w'∈Metric.ball v rad,(∀ t : Bdy,0<sg*N.primaryIntegrand z (mark z t) w') ∧
        0<sg*N.primaryColumn z ν (mark z) w' := by
    obtain ⟨works,read⟩ := price z hz
    let co := (stdOrthonormalBasis ℝ (N.row z).ker).repr.toContinuousLinearEquiv
    obtain ⟨int,mass',col⟩ := purchased_angular_column (N:=N) (hy:=dom hz)
      (metric:=met) (basis:=eb) (source:=source) (cell:=cell) (stem:=stem)
      (opened:=op) (smooth:=sm) (works:=works) metricPos (compact l cell.d)
      (mass l cell.d) geom co r hr hscale 1 zero_lt_one (fun _ => 1) continuous_const (fun _ => zero_lt_one)
    refine ⟨int,mass',?_⟩
    intro w' hw'
    exact col sg w' (fun t => hr.trans (read w' hw' r hr.le le_rfl t.val t.property))
  have yc : y∈Metric.ball y rad := Metric.mem_ball_self hrad
  let O := Metric.ball y rad
  let G := frozen_purchased_angular_field (N:=N) (hy:=dom yc) (metric:=met) (basis:=eb)
    (source:=source) (cell:=cell) (stem:=stem) (opened:=op) (smooth:=sm) (works:=(price y yc).1) metricPos
  let Z := NativeMarkSource 96 cell.d
  let site : Z × Model → Model × Z := fun p => (p.2,offset p.2+r • p.1)
  let W := Prod.snd ⁻¹' O ∩ site ⁻¹' G.guard
  have offsetSmooth : ContDiffOn ℝ ∞ offset O := by
    intro z hz
    exact ((price z hz).1.2.1.comp z
      ((frozen_mean_jet_smooth N stem).contDiffAt (N.openDomain.mem_nhds (dom hz)))).contDiffWithinAt
  have reg : ContDiffOn ℝ ∞ site (Prod.snd ⁻¹' O) :=
    contDiffOn_snd.prodMk ((offsetSmooth.comp contDiffOn_snd (fun _ h => h)).add (contDiffOn_fst.const_smul r))
  have openD : IsOpen (Prod.snd ⁻¹' O : Set (Z×Model)) := Metric.isOpen_ball.preimage continuous_snd
  have openW : IsOpen W := reg.continuousOn.isOpen_inter_preimage openD G.isOpen_guard
  have mj := G.unitColumn_smooth.comp (reg.mono (show W⊆Prod.snd ⁻¹' O from inter_subset_left))
    (show MapsTo site W G.guard from fun _ h => h.2)
  have joint (z : Model) (hz : z∈O) (t : Bdy) : (t.val,z)∈W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := (price z hz).1
    exact ⟨hz,dom hz,(fiber r hr hscale).1 t.property⟩
  let shader : MaterialHaarField N eb cell.d Bdy O r mark :=
    { anchor:=(y,offset y), frequency:=fun p => source.chart (1,cell.angle (frozen_mean_point (N:=N) cell stem p)),
      angular:=G, offset:=offset, offsetSmooth:=offsetSmooth, inside:=fun z hz t => (joint z hz t).2,
      realizes:=by
        intro z hz t
        change N.complexColumnMark z (ξ z t) _ _ (1*nativeGaussianMass (damp z t)*1)=
          N.complexColumnMark z (ξ z t) _ _ (nativeGaussianMass (damp z t))
        simp only [one_mul,mul_one] }
  refine ⟨hrad,l,cell.d,mark,(one y yc).2.1,⟨shader⟩,?_,fun z hz => ⟨(one z hz).1,(one z hz).2.2⟩⟩
  apply (compact_parameter_integral_smoothOn ν W openW O Metric.isOpen_ball
    (fun p => G.unitColumn (site p)) mj ((↑) : Bdy→Z) continuous_subtype_val joint).congr
  intro z hz
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    have same := G.unitColumn_same (site (t.val,z)) 1 1
    simpa only [one_mul,one_smul] using same

section FixedHaarColumns

variable {rr:ℝ}
variable (laws : (t:«ι»)→(nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart t) j₀ g
    (originalCutoffBody atlas chart t))→∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (t:«ι»)→(nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart t) j₀ g
    (originalCutoffBody atlas chart t))→∀ k,Set (NativeMarkSource 96 k))
  (registry : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g)
    (fields:=fields) (spray:=spray) j₀ basis₀ chart met eb laws bodies rr)
  {side:Bool} (addr:registry.Address i side)

variable {names j₀ basis₀ met eb chart i N laws bodies registry}

local notation "issued" => registry.template i side addr.room
local notation "birth" => (issued).source addr.center.val
local notation "tile" => (issued).cell addr.center
local notation "baseₗ" => (⟨addr.center.val.val.1,addr.room.val.subset addr.center.val.property.1⟩:
  pencilShellAt i)
local notation "rawStem" => (addr.mark,addr.action)


def OriginalTerminalTemplates.Address.haarSheet : pencilShellAt i := baseₗ

def OriginalTerminalTemplates.Address.haarArity : ℕ := (tile).d

theorem OriginalTerminalTemplates.Address.actualNormalBox (y:Model) (v:Vg) (d₁:ℝ)
    (box:addr.Box registry N y v d₁) :
    ActualNormalBox (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      j₀ basis₀ met eb chart i (laws i) (bodies i) rr (if side then 1 else -1) N y v d₁ := by
  obtain ⟨_,_,scale,fee,openCell,smoothCell,_⟩ := (issued).paid addr.center
  exact ⟨addr.mark,addr.room.val,addr.inCore,registry.margin i side addr.room,addr.action,
    addr.orthogonal,addr.center.val,(issued).covector addr.center.val,birth,tile,
    (issued).source_stress addr.center.val,(issued).source_sign addr.center.val,
    (issued).positive,scale,fee,openCell,smoothCell,box⟩

/-- The angular mark is determined on the whole model by the early indexed
source and cell and the actual material stem. Its translated angular argument
uses the unchanged row and full derivative of the reached chart. -/
def OriginalTerminalTemplates.Address.haarMark (z:Model) (t:bodies i baseₗ (tile).d) : MeanAngularMark n :=
  let jet := frozen_mean_jet N rawStem z
  let node := (jet,(tile).sectionPoint jet+rr • t.val)
  let angle := (birth).chart (1,(tile).angle node)
  let damp := markHessianForm ((tile).hessian node) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  N.complexColumnMark z angle ((tile).right node 0) ((tile).right node 1) (1*nativeGaussianMass damp*1)

/-- Vary only the angular dilation inside the same selected cell. The
sheet, source measure, section and full material jet remain fixed. -/
def OriginalTerminalTemplates.Address.haarMarkAtScale (scale:ℝ) (z:Model)
    (t:bodies i baseₗ (tile).d) : MeanAngularMark n :=
  let jet := frozen_mean_jet N rawStem z
  let node := (jet,(tile).sectionPoint jet+scale • t.val)
  let angle := (birth).chart (1,(tile).angle node)
  let damp := markHessianForm ((tile).hessian node) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  N.complexColumnMark z angle ((tile).right node 0) ((tile).right node 1) (1*nativeGaussianMass damp*1)

def OriginalTerminalTemplates.Address.sheetRatioAtShift (z:Model)
    (shift:NativeMarkSource 96 (tile).d) : ℝ :=
  let w:=frozen_mean_jet N rawStem z
  let p:=(w,(tile).sectionPoint w+shift)
  nativePhysicalRatio j₀ met eb (N.row z) (fderiv ℝ N.row z)
    ((birth).chart (1,(tile).angle p)) ((tile).right p) ((tile).left p) ((tile).hessian p)

def OriginalTerminalTemplates.Address.physicalPairAtShift (z:Model)
    (shift:NativeMarkSource 96 (tile).d) :=
  let w:=frozen_mean_jet N rawStem z
  let p:=(w,(tile).sectionPoint w+shift)
  (nativePhysicalPair j₀ met eb (N.row z) (fderiv ℝ N.row z)
    ((birth).chart (1,(tile).angle p)) ((tile).right p) ((tile).left p),(tile).hessian p)

theorem OriginalTerminalTemplates.Address.haar_gaussian_field_with_pair_at_scale
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) (amp:ℝ) (positiveAmp:0<amp) (within:amp≤rr) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMarkAtScale (registry:=registry) (addr:=addr) (N:=N) amp
    0<ν univ ∧ (∃ field:MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) amp mark,
      (∀ z:Model,N.metric z=met → ∀ shift:NativeMarkSource 96 (tile).d,
        field.gaussianParameters z shift=
          jointPhysicalGaussianRaw j₀ met eb birth tile (shift,frozen_mean_host N rawStem z)) ∧
      (∀ z:Model,N.metric z=met → ∀shift:NativeMarkSource 96 (tile).d,
        field.ratioAtShift z shift=addr.sheetRatioAtShift (registry:=registry) (N:=N) z shift) ∧
      ∀ z:Model,N.metric z=met → ∀shift:NativeMarkSource 96 (tile).d,
        field.physicalPairAtShift z shift=addr.physicalPairAtShift (registry:=registry) (N:=N) z shift) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  classical
  subst j₀
  intro ν₀ mark₀
  let source := (issued).source addr.center.val
  let cell := (issued).cell addr.center
  let l : pencilShellAt i := baseₗ
  let r := amp
  let sg : ℝ := if side then 1 else -1
  let w := addr.mark
  let T := addr.action
  let law := laws i
  let support := bodies i
  have hr := positiveAmp
  obtain ⟨_,_,paidScale,_,op,sm,_⟩ := (issued).paid addr.center
  have hscale:=within.trans paidScale
  obtain ⟨hrad,dom,price⟩ := box
  let Bdy := support l cell.d
  let ν := compactMaterialHaar Bdy (law l cell.d)
  letI : (law l cell.d).IsAddHaarMeasure := isHaar l cell.d
  letI : CompactSpace Bdy := isCompact_iff_compactSpace.mp (compact l cell.d)
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec Bdy (law l cell.d) (compact l cell.d)).1
  let stem := (w,T)
  let jet := frozen_mean_jet N stem
  let offset := fun z => cell.sectionPoint (jet z)
  let markPoint := fun (z : Model) (t : Bdy) => (jet z,offset z+r • t.val)
  let ξ := fun z (t : Bdy) => source.chart (1,cell.angle (markPoint z t))
  let geom := EuclideanSpace.equiv (Fin n) ℝ
  let damp := fun z (t : Bdy) => markHessianForm (cell.hessian (markPoint z t)) geom Complex.imCLM
  let mark := fun z (t : Bdy) => N.complexColumnMark z (ξ z t) (cell.right (markPoint z t) 0)
    (cell.right (markPoint z t) 1) (1*nativeGaussianMass (damp z t)*1)
  have one (z : Model) (hz : z∈Metric.ball y rad) :
      Integrable (fun t : Bdy => N.primaryIntegrand z (mark z t)) ν ∧ 0<ν univ ∧
      ∀ w'∈Metric.ball v rad,(∀ t : Bdy,0<sg*N.primaryIntegrand z (mark z t) w') ∧
        0<sg*N.primaryColumn z ν (mark z) w' := by
    obtain ⟨works,read⟩ := price z hz
    let co := (stdOrthonormalBasis ℝ (N.row z).ker).repr.toContinuousLinearEquiv
    obtain ⟨int,mass',col⟩ := purchased_angular_column (N:=N) (hy:=dom hz)
      (metric:=met) (basis:=eb) (source:=source) (cell:=cell) (stem:=stem)
      (opened:=op) (smooth:=sm) (works:=works) metricPos (compact l cell.d)
      (mass l cell.d) geom co r hr hscale 1 zero_lt_one (fun _ => 1) continuous_const (fun _ => zero_lt_one)
    refine ⟨int,mass',?_⟩
    intro w' hw'
    exact col sg w' (fun t => (issued).positive.trans (read w' hw' r hr.le within t.val t.property))
  have yc : y∈Metric.ball y rad := Metric.mem_ball_self hrad
  let O := Metric.ball y rad
  let G := frozen_purchased_angular_field (N:=N) (hy:=dom yc) (metric:=met) (basis:=eb)
    (source:=source) (cell:=cell) (stem:=stem) (opened:=op) (smooth:=sm) (works:=(price y yc).1) metricPos
  let Z := NativeMarkSource 96 cell.d
  let site : Z × Model → Model × Z := fun p => (p.2,offset p.2+r • p.1)
  let W := Prod.snd ⁻¹' O ∩ site ⁻¹' G.guard
  have offsetSmooth : ContDiffOn ℝ ∞ offset O := by
    intro z hz
    exact ((price z hz).1.2.1.comp z
      ((frozen_mean_jet_smooth N stem).contDiffAt (N.openDomain.mem_nhds (dom hz)))).contDiffWithinAt
  have reg : ContDiffOn ℝ ∞ site (Prod.snd ⁻¹' O) :=
    contDiffOn_snd.prodMk ((offsetSmooth.comp contDiffOn_snd (fun _ h => h)).add (contDiffOn_fst.const_smul r))
  have openD : IsOpen (Prod.snd ⁻¹' O : Set (Z×Model)) := Metric.isOpen_ball.preimage continuous_snd
  have openW : IsOpen W := reg.continuousOn.isOpen_inter_preimage openD G.isOpen_guard
  have mj := G.unitColumn_smooth.comp (reg.mono (show W⊆Prod.snd ⁻¹' O from inter_subset_left))
    (show MapsTo site W G.guard from fun _ h => h.2)
  have joint (z : Model) (hz : z∈O) (t : Bdy) : (t.val,z)∈W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := (price z hz).1
    exact ⟨hz,dom hz,(fiber r hr hscale).1 t.property⟩
  let shader : MaterialHaarField N eb cell.d Bdy O r mark :=
    { anchor:=(y,offset y), frequency:=fun p => source.chart (1,cell.angle (frozen_mean_point (N:=N) cell stem p)),
      angular:=G, offset:=offset, offsetSmooth:=offsetSmooth, inside:=fun z hz t => (joint z hz t).2,
      realizes:=by
        intro z hz t
        change N.complexColumnMark z (ξ z t) _ _ (1*nativeGaussianMass (damp z t)*1)=
          N.complexColumnMark z (ξ z t) _ _ (nativeGaussianMass (damp z t))
        simp only [one_mul,mul_one] }
  have reads (z:Model) (hm:N.metric z=met) (shift:NativeMarkSource 96 (tile).d) :
      shader.gaussianParameters z shift=
        jointPhysicalGaussianRaw N.stress met eb birth tile (shift,frozen_mean_host N rawStem z) := by
    simpa only [one_smul] using
      (jointPhysicalGaussianRaw_at_chart N.stress met eb birth tile N z rawStem 1 shift rfl hm).symm
  have ratios (z:Model) (hm:N.metric z=met) (shift:NativeMarkSource 96 (tile).d) :
      shader.ratioAtShift z shift=addr.sheetRatioAtShift (registry:=registry) (N:=N) z shift := by
    unfold MaterialHaarField.ratioAtShift OriginalTerminalTemplates.Address.sheetRatioAtShift
    dsimp only
    rw [hm] <;> rfl
  have pairs (z:Model) (hm:N.metric z=met) (shift:NativeMarkSource 96 (tile).d) :
      shader.physicalPairAtShift z shift=addr.physicalPairAtShift (registry:=registry) (N:=N) z shift := by
    unfold MaterialHaarField.physicalPairAtShift OriginalTerminalTemplates.Address.physicalPairAtShift
    dsimp only
    rw [hm] <;> rfl
  refine ⟨(one y yc).2.1,⟨shader,reads,ratios,pairs⟩,?_,fun z hz => ⟨(one z hz).1,(one z hz).2.2⟩⟩
  apply (compact_parameter_integral_smoothOn ν W openW O Metric.isOpen_ball
    (fun p => G.unitColumn (site p)) mj ((↑) : Bdy→Z) continuous_subtype_val joint).congr
  intro z hz
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    have same := G.unitColumn_same (site (t.val,z)) 1 1
    simpa only [one_mul,one_smul] using same

theorem OriginalTerminalTemplates.Address.haar_gaussian_field_and_ratio_at_scale
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) (amp:ℝ) (positiveAmp:0<amp) (within:amp≤rr) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMarkAtScale (registry:=registry) (addr:=addr) (N:=N) amp
    0<ν univ ∧ (∃ field:MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) amp mark,
      (∀ z:Model,N.metric z=met → ∀ shift:NativeMarkSource 96 (tile).d,
        field.gaussianParameters z shift=
          jointPhysicalGaussianRaw j₀ met eb birth tile (shift,frozen_mean_host N rawStem z)) ∧
      ∀ z:Model,N.metric z=met → ∀shift:NativeMarkSource 96 (tile).d,
        field.ratioAtShift z shift=addr.sheetRatioAtShift (registry:=registry) (N:=N) z shift) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  obtain ⟨mass',⟨field,reads,ratios,_⟩,smooth,signed⟩:=addr.haar_gaussian_field_with_pair_at_scale
    (registry:=registry) (N:=N) metricPos stressEq isHaar compact mass y v rad box amp positiveAmp within
  exact ⟨mass',⟨field,reads,ratios⟩,smooth,signed⟩

theorem OriginalTerminalTemplates.Address.haar_gaussian_field_at_scale
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) (amp:ℝ) (positiveAmp:0<amp) (within:amp≤rr) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMarkAtScale (registry:=registry) (addr:=addr) (N:=N) amp
    0<ν univ ∧ (∃ field:MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) amp mark,
      ∀ z:Model,N.metric z=met → ∀ shift:NativeMarkSource 96 (tile).d,
        field.gaussianParameters z shift=
          jointPhysicalGaussianRaw j₀ met eb birth tile (shift,frozen_mean_host N rawStem z)) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  obtain ⟨mass',⟨field,reads,_⟩,smooth,signed⟩:=addr.haar_gaussian_field_and_ratio_at_scale
    (registry:=registry) (N:=N) metricPos stressEq isHaar compact mass y v rad box amp positiveAmp within
  exact ⟨mass',⟨field,reads⟩,smooth,signed⟩

theorem OriginalTerminalTemplates.Address.haar_gaussian_field
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMark (registry:=registry) (addr:=addr) (N:=N)
    0<ν univ ∧ (∃ field:MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) rr mark,
      ∀ z:Model,N.metric z=met → ∀ shift:NativeMarkSource 96 (tile).d,
        field.gaussianParameters z shift=
          jointPhysicalGaussianRaw j₀ met eb birth tile (shift,frozen_mean_host N rawStem z)) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  exact addr.haar_gaussian_field_at_scale (registry:=registry) (N:=N) metricPos stressEq
    isHaar compact mass y v rad box rr (issued).positive le_rfl

theorem OriginalTerminalTemplates.Address.haar_field
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMark (registry:=registry) (addr:=addr) (N:=N)
    0<ν univ ∧ Nonempty (MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) rr mark) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  obtain ⟨mass₀,⟨field,_⟩,smooth,positive⟩:=addr.haar_gaussian_field (registry:=registry) (N:=N)
    metricPos stressEq isHaar compact mass y v rad box
  exact ⟨mass₀,⟨field⟩,smooth,positive⟩

/-- The unintegrated parameters are the complete stem, row, derivative
and ambient frame. The law and support are fixed at the earlier center. -/
def OriginalTerminalTemplates.Address.jointColumn :=
  jointPhysicalHaarColumn j₀ met eb birth tile rr (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)

theorem OriginalTerminalTemplates.Address.jointColumn_at (z:Model)
    (stress:N.stress=j₀) (metric:N.metric z=met) :
    addr.jointColumn (registry:=registry) ((rawStem,(N.row z,fderiv ℝ N.row z)),N.frame z)=
      N.primaryColumn z (compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d))
        (addr.haarMark (registry:=registry) (N:=N) z) :=
  jointPhysicalHaarColumn_at_chart j₀ met eb birth tile rr (bodies i baseₗ (tile).d)
    (laws i baseₗ (tile).d) N z rawStem stress metric

def OriginalTerminalTemplates.Address.jointColumnAtScale (scale:ℝ) :=
  jointPhysicalHaarColumn j₀ met eb birth tile scale (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)

theorem OriginalTerminalTemplates.Address.jointColumnAtScale_at (scale:ℝ) (z:Model)
    (stress:N.stress=j₀) (metric:N.metric z=met) :
    addr.jointColumnAtScale (registry:=registry) scale ((rawStem,(N.row z,fderiv ℝ N.row z)),N.frame z)=
      N.primaryColumn z (compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d))
        (addr.haarMarkAtScale (registry:=registry) (N:=N) scale z) :=
  jointPhysicalHaarColumn_at_chart j₀ met eb birth tile scale (bodies i baseₗ (tile).d)
    (laws i baseₗ (tile).d) N z rawStem stress metric

end FixedHaarColumns

theorem ActualNormalBox.haar_column
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(law l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (support l k)) (mass : ∀ l k,0<law l k (support l k))
    (r sg : ℝ) (y : Model) (v : Vg) (rad : ℝ)
    (box : ActualNormalBox (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      j₀ basis₀ met eb chart i law support r sg N y v rad) :
    0<rad ∧ ∃ l : pencilShell,∃ k : ℕ,∃ mark : Model→support l k→MeanAngularMark n,
      let ν := compactMaterialHaar (support l k) (law l k)
      0<ν univ ∧ ContDiffOn ℝ ∞ (fun z => N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
      ∀ z∈Metric.ball y rad,
        Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
        ∀ w∈Metric.ball v rad, (∀ t,0<sg*N.primaryIntegrand z (mark z t) w) ∧
          0<sg*N.primaryColumn z ν (mark z) w := by
  obtain ⟨pos,l,k,mark,mass',_,sm,paid⟩ := ActualNormalBox.haar_column_with_field
    (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
    j₀ basis₀ met eb chart i law support N metricPos stressEq isHaar compact mass r sg y v rad box
  exact ⟨pos,l,k,mark,mass',sm,paid⟩

/-- A common domain of whole covector columns from actual selected Haar sheets. -/
structure MaterialHaarRoom {H : Type*} (μ : H → ∀ k,Measure (NativeMarkSource 96 k))
    (body : H → ∀ k,Set (NativeMarkSource 96 k)) (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
    (y : Model) where
  count : ℕ
  positiveCount : 0<count
  sheet : Fin count→H
  arity : Fin count→ℕ
  mark : ∀ j,Model→body (sheet j) (arity j)→MeanAngularMark n
  graph : KernelAtlasChart N.row (N.row y).ker y
  coordinates : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E n
  window : Set Model
  openWindow : IsOpen window
  atCenter : y∈window
  basis : Basis (Fin n) ℝ Model
  samplingRadius : ℝ
  radius_pos : 0<samplingRadius
  original : ∀ j,MaterialHaarField N basis (arity j) (body (sheet j) (arity j))
    window samplingRadius (mark j)
  inGraph : window⊆graph.domain
  inDomain : window⊆N.domain
  mass : ∀ j,0<compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j)) univ
  integrable : ∀ z∈window,∀ j,Integrable (fun t => N.primaryIntegrand z (mark j z t))
    (compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j)))
  regular : ∀ j,ContDiffOn ℝ ∞ (fun z => N.primaryColumn z
    (compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j))) (mark j z)) window

end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
