import CriticalEmbedding.Coefficients.Shape.NormalRows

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

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_mtj_forcing_plateau_with_motion (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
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
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=originalModel₀ terminalWidth i a (centers i) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 := by
  exact reached_mtj_forcing_plateau_on_sampled_band (flight:=false) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout metric positive coords

/-- The normal mean decomposition, true mixed-stress readers, and both matrices of
one physical node, evaluated with the forcing of its realized chart. -/
def NormalMeanNodeReadings {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (coords : Basis (Fin n) ℝ Model)
    {x c : M} (hx : x∈(extChartAt IM c).source) (y : Model) (v : Fibre) (sg r : ℝ) : Prop :=
  ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ left : Fin 2→Fibre,
    ∃ H : Matrix (Fin n) (Fin n) ℂ,
      let j := N.stress
      let met := N.metric y
      let C₀ := N.row y
      let first := fderiv ℝ N.row y
      let Qmap := originalChartTensorEquiv j hx
      let pullCov := fun b : StrongDual ℝ Model => b.comp (chart_tangent_equiv hx).choose.toContinuousLinearMap
      let force := N.forcing y
      let mean := namedMeanRow met C₀ force
      let left₀ := fun l => Qmap.symm (left l)
      let eqrow := fun k => namedMixedStressRow j met C₀ a (right k)
      let tables := fun k => namedOriginalJetTable j hx coords first (right k) left₀ (eqrow k)
      let pair := (openedRightTable (fun k => (tables k).1),openedRightTable (fun k => (tables k).2))
      r<sg*mixedStressCovector j a a v ∧ finrank ℝ (mixedStressPencil j C₀ a).ker=2 ∧
      NativePhysicalSampleAt j met coords C₀ first a right left H ∧
      (phaseImaginaryWeight H).PosDef ∧ (phaseRowGram pair.1 pair.2).PosDef ∧
      Irrational (nativePhysicalRatio j met coords C₀ first a right left H) ∧
      OpenedScalarCorrection coords a H pair.1 pair.2 ∧
      (∀ A : Old x,let Q₀ := Qmap A
        force Q₀= -2*(∑ l,mean l*(C₀ Q₀) l)+force (N.kernelPart y Q₀)) ∧
      (∀ k (A : Old x),originalPolarRow x (pullCov a) (pullCov (right k)) (Qmap.symm (N.kernelPart y (Qmap A)))=0) ∧
      (∀ k (coeff : Fin qFrame→ℝ),
        (∀ A : Old x,∑ l,coeff l*(C₀ (Qmap A)) l=originalPolarRow x (pullCov a) (pullCov (right k)) A) ↔
          coeff=eqrow k) ∧
      (∀ k i l,(tables k).2 i l= -originalPolarRow x (pullCov a) (pullCov (right k))
        (Qmap.symm (fderiv ℝ (fun z₀ => metricKernelProjection (N.metric z₀) (N.row z₀)) y (coords i) (left l)))) ∧
      nativePhysicalPair j met coords C₀ first a right left=pair ∧ H*pair.1=pair.2

theorem OriginalMeasuredSignedNode.normal_mean_readings {F : M→Target} {e : OpenPartialHomeomorph M Model}
    {σ : ℝ} (N : NormalMeanChart Fibre qFrame F e σ) (coords : Basis (Fin n) ℝ Model)
    {x c : M} (hx : x∈(extChartAt IM c).source) (y : Model) (hy : y∈N.domain)
    (v : Fibre) (sg r : ℝ)
    (node : OriginalMeasuredSignedNode N.stress (N.metric y) coords (N.row y) (fderiv ℝ N.row y) v sg r) :
    NormalMeanNodeReadings N coords hx y v sg r := by
  obtain ⟨a,right,left,H,sign,corank,phys,imag,gram,irr,correction⟩ := node
  obtain ⟨mean,kills,unique,velocity,pairEq,interpolates⟩ :=
    original_normal_mean_sample_readings N.stress hx N.domain N.openDomain N.metric N.row
      (N.metricSmooth.of_le (by simp)) (N.rowSmooth.of_le (by simp)) N.positive N.onto hy (N.forcing y)
      coords a right left H phys
  refine ⟨a,right,left,H,sign,corank,phys,imag,?_,irr,?_,mean,kills,unique,velocity,pairEq,interpolates⟩
  · simpa only [pairEq] using gram
  · simpa only [pairEq] using correction

/-- Both signs on all prescribed-unit kernel stresses use the same realized normal
chart. Each signed room retains the neighborhood of its full jet and tested stress. -/
def OriginalNormalMeanRooms (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) : Prop :=
  ∀ v∈(N.row y).ker,let original := (originalChartTensorEquiv tensor hx).symm v
    stressMetricForm g x original original=1 →
    ∃ old : Old x,stressMetricForm g x old old=1 ∧ old∈actualAngularKernel terminalWidth x ∧
      let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
      ‖v-w.2‖<r ∧ ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        ∃ R : outputRoom basis₀ chart i,w∈R.core ∧ r≤R.margin ∧
          R.servesNear tensor metric coords (fun z₀ => nominalShape basis₀ (chart i) z₀.1)
            (fun z₀ => nominalJet basis₀ (chart i) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r w
              (N.row y) (fderiv ℝ N.row y) v ∧ NormalMeanNodeReadings N coords hx y v sg r

local notation:max "meanRooms" b₀:arg metric₀:arg coords₀:arg chart₀:arg law₀:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg chartN:arg y₀:arg =>
  OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coords₀ chart₀
    law₀ supp₀ r₀ i₀ x₀ hx₀ chartN y₀

/-- The reached signed nodes use the full center row and its derivative.
They therefore provide all the original rooms on the same chart after
the forcing cutoff has been chosen. -/
theorem OriginalTrueKernelNodes.normal_mean_rooms_at
    (basis₀:Basis (Fin n) ℝ Model) (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (coords:Basis (Fin n) ℝ Model) (chart:«ι»→M)
    (law:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d))
    (r:ℝ) (i:«ι») (x:M) (hx:x∈(extChartAt IM (chart i)).source)
    {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ}
    (N:NormalMeanChart Fibre qFrame F e σ) (y:Model) (inside:y∈N.domain)
    (field:Model→Fibre→L[ℝ]ObsOut) (stress:N.stress=tensor) (met:N.metric y=metric)
    (row:N.row y=field y) (jet:fderiv ℝ N.row y=fderiv ℝ field y)
    (nodes:trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y)) :
    meanRooms basis₀ metric coords chart law support r i x hx N y := by
  intro v null₁ unit₁
  have null : v∈(field y).ker := row ▸ null₁
  obtain ⟨old,unit,kernel,close,both⟩ := nodes v null unit₁
  refine ⟨old,unit,kernel,close,?_⟩
  intro sg sign
  obtain ⟨R,mem,margin,_,_,node,guard⟩ := both sg sign
  refine ⟨R,mem,margin,?_,?_⟩
  · simpa only [row,jet] using guard
  · apply OriginalMeasuredSignedNode.normal_mean_readings N coords hx y inside v sg r
    simpa only [stress,met,row,jet] using node

include hh in
/-- At a reached center choose one chart from a true unit kernel stress. The
same chart then gives the physical matrix and full-jet room for every unit
stress and sign, with the forcing of the original smoothed correction pair. -/
theorem reached_signed_normal_mean_rooms_affine (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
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
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y∈e.target,Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        (let w₀ := funded i (centers i) start
         let w := workingShapeWindow w₀ (w₀.point ⁻¹' roomBase a) (w₀.point ⁻¹' roomBase a)
         let frame := actualFrame a i (w.point)
         let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
         let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
         let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
         AffineMeasuredShapeChart tensor Fbar e σ y (fun z=>(moved z).comp ((terminalHeldStrength frame w.C) z)) N) ∧
        y∈N.domain ∧ N.domain⊆e.target ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y hy epi nodes
  obtain ⟨w₀,kw₀,unit₀⟩ := (actual_full_row_unit_stress basis₀ «D» tensor g x hx names (field y) epi).2
  obtain ⟨old₀,_,_,_,both₀⟩ := nodes w₀ kw₀ unit₀
  obtain ⟨_,_,_,_,_,node₀,_⟩ := both₀ 1 (Or.inl rfl)
  obtain ⟨N,affine,inside,domain,stress,met,row,jet,force⟩ :=
    reached_normal_mean_chart_affine (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (doors:=doors)
      (blocks:=blocks) (tensor:=tensor) metric positive coords a centers start small stage state L α₀ low
      smoothFout analytic y hy epi w₀ 1 r node₀
  refine ⟨N,affine,inside,domain,stress,met,row,jet,force,?_⟩
  exact OriginalTrueKernelNodes.normal_mean_rooms_at (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor basis₀ metric
    coords chart law support r i x hx N y inside field stress (congrFun met y) row jet nodes

include hh in
theorem reached_signed_normal_mean_rooms (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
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
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y∈e.target,Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        y∈N.domain ∧ N.domain⊆e.target ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y hy epi nodes
  obtain ⟨N,_,rest⟩ := reached_signed_normal_mean_rooms_affine
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (doors:=doors) (blocks:=blocks) (tensor:=tensor)
    basis₀ metric positive coords chart law support r a centers start small stage state L α₀ low
    smoothFout analytic x hx y hy epi nodes
  exact ⟨N,rest⟩


/-- A room from a physical normal-mean chart supplies a single cell on a
neighborhood of the material center. The stress, sign and material input
may move continuously through their original center values. -/
theorem normal_mean_room_open_patch
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M) (i : «ι»)
    (law : (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r sg : ℝ)
    (R : outputRoom basis₀ chart i) {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (p : Model→ObsHost) (tested : Model→Fibre) (polarity : Model→ℝ)
    (hp : ContinuousAt p y) (ht : ContinuousAt tested y) (hsg : ContinuousAt polarity y) (sign : polarity y=sg)
    (room : R.servesNear tensor metric coords (fun z₀ => nominalShape basis₀ (chart i) z₀.1)
      (fun z₀ => nominalJet basis₀ (chart i) z₀.1) Prod.snd (fun _=>sg) law support r (p y)
      (N.row y) (fderiv ℝ N.row y) (tested y)) :
    let packet := fun z₀ : ObsHost => nominalShape basis₀ (chart i) z₀.1
    let angular := fun z₀ : ObsHost => nominalJet basis₀ (chart i) z₀.1
    let marks := R.core ×ˢ orthogonalOutputActions ObsOut
    ∃ T∈orthogonalOutputActions ObsOut,∃ x : marks,∃ pivot : StrongDual ℝ (StrongDual ℝ Model),
    ∃ source : NativeCubicCenter 96 tensor metric coords (outputOrbitShape (R.shape packet) x)
      (outputOrbitJet (R.jet angular) x) pivot.ker pivot.ker (Fin 96),
    ∃ cell : NativeMarkedCell 96 (ObsHost × (ObsOut→L[ℝ] ObsOut)) pivot.ker Model Fibre ObsOut (Fin n),
      let here : roomShell basis₀ chart i := ⟨x.val.1,R.subset x.property.1⟩
      (source.stress:Fibre)=x.val.1.2 ∧ source.sign=sg ∧ 0<r ∧ r≤cell.scale ∧ 0<cell.constant ∧
      IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      ∃ V : Set Model,IsOpen V ∧ y∈V ∧ V⊆N.domain ∧
        ∀ z₀∈V,let sample := ((p z₀,T),(N.row z₀,fderiv ℝ N.row z₀))
          cell.works tensor metric coords source (law here cell.d) (support here cell.d) sample ∧
          ∀ a : ℝ,0≤a → a≤r → ∀ t∈support here cell.d,
            r<cell.sampledStress tensor source.chart sample (tested z₀) (polarity z₀) a t := by
  have rows := (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds hy)).continuousAt
  have jets := ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
    (N.openDomain.mem_nhds hy)).continuousAt
  exact ReferenceOutputRoom.servesNear.open_patch y N.domain N.openDomain hy p N.row (fderiv ℝ N.row)
    tested polarity sign ((hp.prodMk (rows.prodMk jets)).prodMk (ht.prodMk hsg)) room

/-- The point supplied by the funded material slot is in the native chart and pulls
back to the same physical material point. -/
theorem reached_preferred_material_coordinate (chart : «ι»→M)
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (centers : «ι»→Model) (s₀ : Installation.FiniteInstallationFamily.Scale) (small : (s₀:ℝ)≤1) (i : «ι») (x : M)
    (hx : x∈(extChartAt IM (chart i)).source) (y : Model)
    (atPoint : centers i+(s₀:ℝ) • y=atlas.chart i x) :
    let localAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    y∈(localAtlas.chart i).target ∧ (localAtlas.chart i).symm y=x := by
  have inside : x∈(atlas.chart i).source := by simpa only [←preferred i] using hx
  constructor
  · change centers i+(s₀:ℝ) • y∈(atlas.chart i).target
    rw [atPoint]
    exact (atlas.chart i).map_source inside
  · change (atlas.chart i).symm (centers i+(s₀:ℝ) • y)=x
    rw [atPoint,(atlas.chart i).left_inv inside]

/-- A signed cell controls a product neighborhood of the material center
and the tested stress. This includes every true kernel direction in that
neighborhood, and the Haar and sign bounds use the original cell. -/
theorem normal_mean_room_open_box
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M) (i : «ι»)
    (law : (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r sg : ℝ)
    (R : outputRoom basis₀ chart i) {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (p : Model→ObsHost) (hp : ContinuousAt p y) (v : Fibre)
    (room : R.servesNear tensor metric coords (fun z₀ => nominalShape basis₀ (chart i) z₀.1)
      (fun z₀ => nominalJet basis₀ (chart i) z₀.1) Prod.snd (fun _=>sg) law support r (p y)
      (N.row y) (fderiv ℝ N.row y) v) :
    let packet := fun z₀ : ObsHost => nominalShape basis₀ (chart i) z₀.1
    let angular := fun z₀ : ObsHost => nominalJet basis₀ (chart i) z₀.1
    let marks := R.core ×ˢ orthogonalOutputActions ObsOut
    ∃ T∈orthogonalOutputActions ObsOut,∃ x : marks,∃ pivot : StrongDual ℝ (StrongDual ℝ Model),
    ∃ source : NativeCubicCenter 96 tensor metric coords (outputOrbitShape (R.shape packet) x)
      (outputOrbitJet (R.jet angular) x) pivot.ker pivot.ker (Fin 96),
    ∃ cell : NativeMarkedCell 96 (ObsHost × (ObsOut→L[ℝ] ObsOut)) pivot.ker Model Fibre ObsOut (Fin n),
      let here : roomShell basis₀ chart i := ⟨x.val.1,R.subset x.property.1⟩
      (source.stress:Fibre)=x.val.1.2 ∧ source.sign=sg ∧ 0<r ∧ r≤cell.scale ∧ 0<cell.constant ∧
      IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      ∃ d : ℝ,0<d ∧ Metric.ball y d⊆N.domain ∧
        ∀ z₀∈Metric.ball y d,let sample := ((p z₀,T),(N.row z₀,fderiv ℝ N.row z₀))
          cell.works tensor metric coords source (law here cell.d) (support here cell.d) sample ∧
          ∀ v'∈Metric.ball v d,∀ a : ℝ,0≤a → a≤r → ∀ t∈support here cell.d,
            r<cell.sampledStress tensor source.chart sample v' sg a t := by
  let dom := N.domain ×ˢ (univ : Set Fibre)
  have rows := (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds hy)).continuousAt
  have jets := ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
    (N.openDomain.mem_nhds hy)).continuousAt
  have stable := ReferenceOutputRoom.servesNear.open_patch (y,v) dom (N.openDomain.prod isOpen_univ)
    (show (y,v)∈dom from ⟨hy,mem_univ _⟩)
    (fun z₀ : Model×Fibre => p z₀.1) (fun z₀ => N.row z₀.1) (fun z₀ => fderiv ℝ N.row z₀.1)
    Prod.snd (fun _=>sg) rfl
    (((hp.comp continuousAt_fst).prodMk ((rows.comp continuousAt_fst).prodMk (jets.comp continuousAt_fst))).prodMk
      (continuousAt_snd.prodMk continuousAt_const)) room
  obtain ⟨T,hT,x,l,s,c,stress,sign,pos,scale,fee,opened,smooth,V,hV,here,inDom,works⟩ := stable
  obtain ⟨d,hd,sub⟩ := Metric.isOpen_iff.mp hV (y,v) here
  have both {z₀ : Model} {v' : Fibre} (hz : z₀∈Metric.ball y d) (hv : v'∈Metric.ball v d) : (z₀,v')∈V := by
    apply sub
    exact max_lt (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hv)
  refine ⟨T,hT,x,l,s,c,stress,sign,pos,scale,fee,opened,smooth,d,hd,?_,?_⟩
  · intro z₀ hz
    exact (inDom (both hz (Metric.mem_ball_self hd))).1
  · intro z₀ hz
    refine ⟨(works (z₀,v) (both hz (Metric.mem_ball_self hd))).1,?_⟩
    intro v' hv
    exact (works (z₀,v') (both hz hv)).2

private theorem finite_cells_on_compact_fiber {X S J : Type*} [TopologicalSpace X] [TopologicalSpace S]
    (x : X) (K : Set S) (compact : IsCompact K) (discard : Set (X×S)) (opened : IsOpen discard)
    (box : J→Set (X×S)) (openBox : ∀ i,IsOpen (box i))
    (cover : ∀ v∈K,(x,v)∈discard ∨ ∃ j,(x,v)∈box j) :
    ∃ I : Finset J,∃ O : Set X,IsOpen O ∧ x∈O ∧
      ∀ z∈O,∀ v∈K,(z,v)∉discard → ∃ j∈I,(z,v)∈box j := by
  classical
  let A : Option J→Set (X×S) := fun i => i.elim discard box
  have openedA : ∀ i,IsOpen (A i) := by
    intro i
    cases i with
    | none => exact opened
    | some j => exact openBox j
  have holds : ({x} : Set X) ×ˢ K ⊆ ⋃ i,A i := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    have eq : z=x := hz
    subst z
    rcases cover v hv with h|⟨j,h⟩
    · exact mem_iUnion.mpr ⟨none,h⟩
    · exact mem_iUnion.mpr ⟨some j,h⟩
  obtain ⟨I,sub⟩ := (isCompact_singleton.prod compact).elim_finite_subcover A openedA holds
  have openU : IsOpen (⋃ i∈I,A i) := isOpen_iUnion fun i => isOpen_iUnion fun _ => openedA i
  obtain ⟨O,V,oO,_,xO,KV,incl⟩ := generalized_tube_lemma isCompact_singleton compact openU sub
  refine ⟨Finset.eraseNone I,O,oO,xO (mem_singleton _),?_⟩
  intro z hz v hv good
  obtain ⟨i,hi⟩ := mem_iUnion.mp (incl (show (z,v)∈O ×ˢ V from ⟨hz,KV hv⟩))
  obtain ⟨m,h⟩ := mem_iUnion.mp hi
  cases i with
  | none => exact (good h).elim
  | some j => exact ⟨j,Finset.mem_eraseNone.mpr m,h⟩

/-- One fixed signed center, measure, and cell on a material by stress ball. -/
def ActualNormalBox (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M) (i : «ι»)
    (law : (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r sg : ℝ)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (v : Fibre) (d : ℝ) : Prop :=
    ∃ w : ObsHost,∃ R : outputRoom basis₀ chart i,w∈R.core ∧ r≤R.margin ∧
    let packet := fun z₀ : ObsHost => nominalShape basis₀ (chart i) z₀.1
    let angular := fun z₀ : ObsHost => nominalJet basis₀ (chart i) z₀.1
    let marks := R.core ×ˢ orthogonalOutputActions ObsOut
    ∃ T∈orthogonalOutputActions ObsOut,∃ x : marks,∃ pivot : StrongDual ℝ (StrongDual ℝ Model),
    ∃ source : NativeCubicCenter 96 tensor metric coords (outputOrbitShape (R.shape packet) x)
      (outputOrbitJet (R.jet angular) x) pivot.ker pivot.ker (Fin 96),
    ∃ cell : NativeMarkedCell 96 (ObsHost × (ObsOut→L[ℝ] ObsOut)) pivot.ker Model Fibre ObsOut (Fin n),
      let here : roomShell basis₀ chart i := ⟨x.val.1,R.subset x.property.1⟩
      (source.stress:Fibre)=x.val.1.2 ∧ source.sign=sg ∧ 0<r ∧ r≤cell.scale ∧ 0<cell.constant ∧
      IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      0<d ∧ Metric.ball y d⊆N.domain ∧
        ∀ z₀∈Metric.ball y d,let sample := ((w,T),(N.row z₀,fderiv ℝ N.row z₀))
          cell.works tensor metric coords source (law here cell.d) (support here cell.d) sample ∧
          ∀ v'∈Metric.ball v d,∀ a : ℝ,0≤a → a≤r → ∀ t∈support here cell.d,
            r<cell.sampledStress tensor source.chart sample v' sg a t

/-- A local compact fibre bound on a chart neighborhood of an arbitrary
material point. The material chart is unmodified by the cutoff restriction. -/
theorem local_chart_unit_bound (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (i : «ι»)
    (U : Set Model) (opened : IsOpen U) (point : Model→Model) (hp : ContinuousOn point U)
    (inside : MapsTo point U (extChartAt IM (chart i)).target) (y : Model) (hy : y∈U) :
    ∃ K : Set Fibre,IsCompact K ∧ ∃ V : Set Model,IsOpen V ∧ y∈V ∧ V⊆U ∧
      ∀ z∈V,∀ v : Fibre,nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 → v∈K := by
  let e := atlas.chart i
  let ref := extChartAt IM (chart i)
  have target : e.target=ref.target := congrArg PartialEquiv.target (charts i)
  have source : e.source=ref.source := congrArg PartialEquiv.source (charts i)
  have inv : (e.symm : Model→M)=ref.symm := congrArg
    (fun E : PartialEquiv M Model => (E.symm : Model→M)) (charts i)
  have atY : point y∈e.target := target.symm ▸ inside hy
  obtain ⟨r,hr,fit⟩ := Metric.isOpen_iff.mp e.open_target (point y) atY
  let t := r/2
  have pos : 0<t := half_pos hr
  let K₀ := Metric.closedBall (point y) t
  have sub : K₀⊆e.target := (Metric.closedBall_subset_ball (half_lt_self hr)).trans fit
  let body := e.symm '' K₀
  have compact : IsCompact body := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono sub)
  have into : body⊆ref.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact source ▸ e.map_target (sub hz)
  obtain ⟨low,lowPos,_,_,bounds⟩ := chart_stress_bounds (g:=g) basis₀ tensor (chart i) body compact into
  let top : ℝ := max 1 (1/low)
  let V := U ∩ point ⁻¹' Metric.ball (point y) t
  refine ⟨Metric.closedBall 0 top,isCompact_closedBall _ _,V,hp.isOpen_inter_preimage opened Metric.isOpen_ball,
    ⟨hy,Metric.mem_ball_self pos⟩,inter_subset_left,?_⟩
  intro z hz v unit
  have old : e.symm (point z)∈body := ⟨point z,Metric.ball_subset_closedBall hz.2,rfl⟩
  have incident := sub (Metric.ball_subset_closedBall hz.2)
  have hx := into old
  have energy := nominalChartEnergy_original basis₀ (chart i) tensor g (e.symm (point z)) hx v
  have back : ref (e.symm (point z))=point z := by rw [inv,ref.right_inv (target ▸ incident)]
  rw [show (extChartAt IM (chart i)) (e.symm (point z))=point z from back] at energy
  have b := (bounds _ old v).1
  rw [←energy,unit] at b
  change _root_.Dist.dist v 0≤top
  rw [dist_zero_right]
  by_cases small : ‖v‖≤1
  · exact small.trans (le_max_left _ _)
  · have sq : ‖v‖≤‖v‖^2 := by
      rw [sq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge small) (norm_nonneg v)
    have mul : ‖v‖*low≤1 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left sq lowPos.le).trans b
    exact ((le_div_iff₀ lowPos).2 mul).trans (le_max_right _ _)

/-- At a material point a finite collection of the original signed cells
covers every true unit stress above nearby chart-core points. The open
set belongs to this reached state and the derivative is the full row jet. -/
theorem finite_normal_mean_kernel_cells_all
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (point : Model→Model) (hpoint : ContinuousOn point N.domain)
    (hdom : MapsTo point N.domain (extChartAt IM (chart i)).target)
    (atPoint : point y=(extChartAt IM (chart i)) x)
    (hits : meanRooms basis₀ metric coords chart law support r i x hx N y) (sg : ℝ) (sign : sg=1 ∨ sg= -1) :
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧
      nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    ∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r sg N y v.val (size v)) ∧
      ∃ O : Set Model,IsOpen O ∧ y∈O ∧ O⊆N.domain ∧
        ∀ z∈O,∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j) := by
  classical
  intro ref S
  obtain ⟨K,compactK,V,openV,inV,Vsub,cap⟩ :=
    local_chart_unit_bound (g:=g) (atlas:=atlas) (tensor:=tensor) basis₀ chart charts i N.domain N.openDomain point hpoint hdom y hy
  let energy (u : Model×Fibre) := nominalChartEnergy basis₀ (chart i) tensor g (point u.1,u.2)
  let data (u : Model×Fibre) := (N.row u.1 u.2,energy u)
  let domain := N.domain ×ˢ (univ : Set Fibre)
  have opened : IsOpen domain := N.openDomain.prod isOpen_univ
  have pointCont : ContinuousOn (fun u : Model×Fibre => (point u.1,u.2)) domain :=
    (hpoint.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd
  have energyCont : ContinuousOn energy domain :=
    (nominalChartEnergy_continuousOn basis₀ (chart i) tensor g).comp pointCont
      (fun _ h => ⟨hdom h.1,mem_univ _⟩)
  have rowCont : ContinuousOn (fun u : Model×Fibre => N.row u.1 u.2) domain :=
    (N.rowSmooth.continuousOn.comp continuousOn_fst (fun _ h => h.1)).clm_apply continuousOn_snd
  have dataCont : ContinuousOn data domain := rowCont.prodMk energyCont
  let discard := domain ∩ data ⁻¹' ({((0:ObsOut),(1:ℝ))}ᶜ)
  have openD : IsOpen discard := dataCont.isOpen_inter_preimage opened isClosed_singleton.isOpen_compl
  have one (v : S) : ∃ d>0,ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields)
      (spray:=spray) (g:=g) tensor basis₀ metric coords chart i (law i) (support i) r sg N y v.val d := by
    have unit : stressMetricForm g x ((originalChartTensorEquiv tensor hx).symm v.val)
        ((originalChartTensorEquiv tensor hx).symm v.val)=1 := by
      have val := v.property.2
      rw [atPoint,nominalChartEnergy_original basis₀ (chart i) tensor g x hx] at val
      exact val
    obtain ⟨old,_,_,_,both⟩ := hits v.val v.property.1 unit
    obtain ⟨R,inR,margin,«near»,_⟩ := both sg sign
    let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
    obtain ⟨T,hT,z,l,source,cell,stress,pol,pos,scale,fee,openCell,smooth,d,hd,dom,works⟩ :=
      normal_mean_room_open_box (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray)
        (g:=g) tensor basis₀ metric coords chart i (law i) (support i) r sg R N y hy
        (fun _=>w) continuousAt_const v.val «near»
    exact ⟨d,hd,w,R,inR,margin,T,hT,z,l,source,cell,stress,pol,pos,scale,fee,openCell,smooth,hd,dom,works⟩
  choose size pos cells using one
  let box (j : S) := Metric.ball y (size j) ×ˢ Metric.ball j.val (size j)
  have cover (v : Fibre) (_ : v∈K) : (y,v)∈discard ∨ ∃ j,(y,v)∈box j := by
    by_cases good : v∈S
    · exact Or.inr ⟨⟨v,good⟩,Metric.mem_ball_self (pos _),Metric.mem_ball_self (pos _)⟩
    · apply Or.inl
      refine ⟨⟨hy,mem_univ _⟩,?_⟩
      intro eq
      have eq₁ : data (y,v)=((0:ObsOut),(1:ℝ)) := eq
      exact good ⟨congrArg Prod.fst eq₁,congrArg Prod.snd eq₁⟩
  obtain ⟨I,O,openO,yO,covered⟩ := finite_cells_on_compact_fiber y K compactK discard openD box
    (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball) cover
  refine ⟨I,size,fun v _ => cells v,O∩V,openO.inter openV,⟨yO,inV⟩,inter_subset_right.trans Vsub,?_⟩
  intro z hz v null unit
  have vK : v∈K := cap z hz.2 v unit
  have value : data (z,v)=((0:ObsOut),(1:ℝ)) := Prod.ext null unit
  exact covered z hz.1 v vK (fun outside => outside.2 value)

/-- At a material point a finite collection of the original signed cells
covers every true unit stress above nearby chart-core points. The open
set belongs to this reached state and the derivative is the full row jet. -/
theorem finite_normal_mean_kernel_cells
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (point : Model→Model) (hpoint : ContinuousOn point N.domain)
    (hdom : MapsTo point N.domain (extChartAt IM (chart i)).target)
    (atPoint : point y=(extChartAt IM (chart i)) x)
    (hits : meanRooms basis₀ metric coords chart law support r i x hx N y) (sg : ℝ) (sign : sg=1 ∨ sg= -1) :
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧
      nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    ∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r sg N y v.val (size v)) ∧
      ∃ O : Set Model,IsOpen O ∧ y∈O ∧ O⊆N.domain ∧
        ∀ z∈O,ref.symm (point z)∈originalCutoffBody atlas chart i → ∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j) := by
  obtain ⟨I,size,cells,O,oO,atO,sub,all⟩ := finite_normal_mean_kernel_cells_all
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh)
    (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    tensor basis₀ metric coords chart charts law support r i x hx N y hy point hpoint hdom atPoint hits sg sign
  exact ⟨I,size,cells,O,oO,atO,sub,fun z hz _ => all z hz⟩

private theorem price_normal_field_on_ball {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Model→W) (y : Model) (radius : ℝ) {O : Set Model} (openO : IsOpen O)
    (inside : Metric.closedBall y radius⊆O) (hf : ContDiffOn ℝ ∞ f O) (m : ℕ) :
    ∃ C≥0,∀ z∈Metric.closedBall y radius,∀ k≤m,‖iteratedFDeriv ℝ k f z‖≤C := by
  obtain ⟨C,hC,ok⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => Metric.closedBall y radius)
    (fun _ => isCompact_closedBall _ _) (fun _ => f)
    (fun _ z hz => hf.contDiffAt (openO.mem_nhds (inside hz))) 0 m
  exact ⟨C,hC,fun z hz k hk => by simpa only [Nat.add_zero] using ok () k hk z hz⟩

private theorem priced_normal_chart_on_closed_ball {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (d : ℝ)
    (inside : Metric.closedBall y d⊆N.domain) (m : ℕ) :
    ∃ C≥0,∀ z∈Metric.closedBall y d,∀ k≤m,
      ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
      ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C := by
  obtain ⟨a,ha,A⟩ := price_normal_field_on_ball N.frame y d N.openDomain inside N.frameSmooth m
  obtain ⟨b,hb,B⟩ := price_normal_field_on_ball N.row y d N.openDomain inside N.rowSmooth m
  obtain ⟨c,hc,C⟩ := price_normal_field_on_ball N.forcing y d N.openDomain inside N.forcingSmooth m
  obtain ⟨d,hd,«D»⟩ := price_normal_field_on_ball N.position y d N.openDomain inside N.smooth_position m
  refine ⟨max (max a b) (max c d),ha.trans ((le_max_left a b).trans (le_max_left _ _)),?_⟩
  intro z hz k hk
  exact ⟨(A z hz k hk).trans ((le_max_left a b).trans (le_max_left _ _)),
    (B z hz k hk).trans ((le_max_right a b).trans (le_max_left _ _)),
    (C z hz k hk).trans ((le_max_left c d).trans (le_max_right _ _)),
    («D» z hz k hk).trans ((le_max_right c d).trans (le_max_right _ _))⟩

/-- Both signed finite menus and the jet prices of the reached chart on a
single closed material ball, inside the original forcing germ. The norm
prices are chosen after the chart, for an arbitrary subsequent order. -/
theorem finite_signed_normal_mean_prices_all
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (point : Model→Model) (hpoint : ContinuousOn point N.domain)
    (hdom : MapsTo point N.domain (extChartAt IM (chart i)).target)
    (atPoint : point y=(extChartAt IM (chart i)) x)
    (hits : meanRooms basis₀ metric coords chart law support r i x hx N y)
    (demand : Model→StrongDual ℝ Fibre) (forcing : N.forcing=ᶠ[𝓝 y] demand) :
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    let polarity := fun b : Bool => if b then (1:ℝ) else -1
    ∃ d>0,let ball := Metric.closedBall y d
      ball⊆N.domain ∧ EqOn N.forcing demand ball ∧
      (∀ m : ℕ,∃ C≥0,∀ z∈ball,∀ k≤m,
          ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
          ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C) ∧
      ∀ b : Bool,∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r (polarity b) N y v.val (size v)) ∧
        ∀ z∈ball,∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j) := by
  classical
  intro ref S polarity
  have both (b : Bool) : polarity b=1 ∨ polarity b= -1 := by cases b <;> simp [polarity]
  have one (b : Bool) := finite_normal_mean_kernel_cells_all (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors)
    (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    tensor basis₀ metric coords chart charts law support r i x hx N y hy point hpoint hdom atPoint hits
    (polarity b) (both b)
  choose indices size cells O opened atO inDomain covers using one
  have localEq : {z : Model | N.forcing z=demand z}∈𝓝 y := forcing
  have area := ((opened true).mem_nhds (atO true)).inter (((opened false).mem_nhds (atO false)).inter localEq)
  obtain ⟨ε,he,within⟩ := Metric.mem_nhds_iff.mp area
  let d := ε/2
  have hd : 0<d := half_pos he
  have fit := (Metric.closedBall_subset_ball (half_lt_self he)).trans within
  have domain : Metric.closedBall y d⊆N.domain := fun _ hz => inDomain true (fit hz).1
  refine ⟨d,hd,domain,(fun z hz => (fit hz).2.2),?_,?_⟩
  · exact priced_normal_chart_on_closed_ball N y d domain
  · intro b
    refine ⟨indices b,size b,cells b,?_⟩
    intro z hz
    have zO : z∈O b := by
      cases b with
      | false => exact (fit hz).2.1
      | true => exact (fit hz).1
    exact covers b z zO

/-- Both signed finite menus and the jet prices of the reached chart on a
single closed material ball, inside the original forcing germ. The norm
prices are chosen after the chart, for an arbitrary subsequent order. -/
theorem finite_signed_normal_mean_prices
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (point : Model→Model) (hpoint : ContinuousOn point N.domain)
    (hdom : MapsTo point N.domain (extChartAt IM (chart i)).target)
    (atPoint : point y=(extChartAt IM (chart i)) x)
    (hits : meanRooms basis₀ metric coords chart law support r i x hx N y)
    (demand : Model→StrongDual ℝ Fibre) (forcing : N.forcing=ᶠ[𝓝 y] demand) :
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    let polarity := fun b : Bool => if b then (1:ℝ) else -1
    ∃ d>0,let ball := Metric.closedBall y d
      ball⊆N.domain ∧ EqOn N.forcing demand ball ∧
      (∀ m : ℕ,∃ C≥0,∀ z∈ball,∀ k≤m,
          ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
          ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C) ∧
      ∀ b : Bool,∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r (polarity b) N y v.val (size v)) ∧
        ∀ z∈ball,ref.symm (point z)∈originalCutoffBody atlas chart i → ∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j) := by
  obtain ⟨d,hd,domain,force,prices,menus⟩ := finite_signed_normal_mean_prices_all
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh)
    (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    tensor basis₀ metric coords chart charts law support r i x hx N y hy point hpoint hdom atPoint hits demand forcing
  refine ⟨d,hd,domain,force,prices,?_⟩
  intro b
  obtain ⟨J,size,cells,covers⟩ := menus b
  exact ⟨J,size,cells,fun z hz _ => covers z hz⟩

/-- The realized closed ball, full spatial jet bounds, and finite signed cell
menus of a given normal chart. -/
def NormalMeanLocalPayment
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (point : Model→Model)
    (demand : Model→StrongDual ℝ Fibre) : Prop :=
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    let polarity := fun b : Bool => if b then (1:ℝ) else -1
    ∃ d>0,let ball := Metric.closedBall y d
      ball⊆N.domain ∧ EqOn N.forcing demand ball ∧
      (∀ m : ℕ,∃ C≥0,∀ z∈ball,∀ k≤m,
          ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
          ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C) ∧
      ∀ b : Bool,∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r (polarity b) N y v.val (size v)) ∧
        ∀ z∈ball,ref.symm (point z)∈originalCutoffBody atlas chart i → ∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j)

/-- The realized closed ball, full spatial jet bounds, and finite signed cell
menus of a given normal chart. -/
def FullNormalMeanLocalPayment
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (point : Model→Model)
    (demand : Model→StrongDual ℝ Fibre) : Prop :=
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    let polarity := fun b : Bool => if b then (1:ℝ) else -1
    ∃ d>0,let ball := Metric.closedBall y d
      ball⊆N.domain ∧ EqOn N.forcing demand ball ∧
      (∀ m : ℕ,∃ C≥0,∀ z∈ball,∀ k≤m,
          ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
          ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C) ∧
      ∀ b : Bool,∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r (polarity b) N y v.val (size v)) ∧
        ∀ z∈ball,∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j)

/-- Restrict the full paid neighborhood to points of the original cutoff body. -/
theorem FullNormalMeanLocalPayment.on_cutoff
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (point : Model→Model)
    (demand : Model→StrongDual ℝ Fibre)
    (paid : FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i N y point demand) :
    NormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i N y point demand := by
  obtain ⟨d,hd,domain,same,prices,both⟩ := paid
  refine ⟨d,hd,domain,same,prices,?_⟩
  intro b
  obtain ⟨I,size,cells,covers⟩ := both b
  exact ⟨I,size,cells,fun z hz _ => covers z hz⟩

include hh in
/-- The reached transfer state provides one normal chart, genuine forcing germ
and paid finite menus for both signs on a closed material neighborhood.
The material coordinate and the full measured jet are those of the same slot. -/
theorem reached_finite_normal_mean_prices_all_affine (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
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
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y : Model,
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x →
      Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        (let w₀ := funded i (centers i) start
         let w := workingShapeWindow w₀ (w₀.point ⁻¹' roomBase a) (w₀.point ⁻¹' roomBase a)
         let frame := actualFrame a i (w.point)
         let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
         let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
         let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
         AffineMeasuredShapeChart tensor Fbar e σ y (fun z=>(moved z).comp ((terminalHeldStrength frame w.C) z)) N) ∧
        e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y ∧
        FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
          tensor basis₀ metric coords chart law support r i N y (fun z₀ => centers i+(terminalWidth:ℝ) • z₀) forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y atPoint epi nodes
  obtain ⟨inside,pullEq⟩ := reached_preferred_material_coordinate (atlas:=atlas)
    chart preferred centers terminalWidth small i x hx y atPoint
  obtain ⟨N,affine,atN,sub,stress,met,row,jet,force,hits⟩ := reached_signed_normal_mean_rooms_affine
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (doors:=doors) (blocks:=blocks) (tensor:=tensor) basis₀ metric positive coords chart law support r a centers
    start small stage state L α₀ low smoothFout analytic x hx y inside epi nodes
  let coord (z₀ : Model) := centers i+(terminalWidth:ℝ) • z₀
  have changes : (atlas.chart i : M→Model)=extChartAt IM (chart i) := by
    funext p
    exact congrArg (fun t : PartialEquiv M Model => t p) (preferred i)
  have maps : MapsTo coord N.domain (extChartAt IM (chart i)).target := by
    intro z₀ hz
    have ht := sub hz
    change centers i+(terminalWidth:ℝ) • z₀∈(atlas.chart i).target at ht
    simpa only [←preferred i] using ht
  refine ⟨N,affine,pullEq,atN,stress,met,row,jet,force,hits,?_⟩
  exact finite_signed_normal_mean_prices_all (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors)
    (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    tensor basis₀ metric coords chart preferred law support r i x hx N y atN coord
    (continuous_const.add (continuous_const.smul continuous_id)).continuousOn maps
    (atPoint.trans (congrFun changes x)) hits forcing force

include hh in
/-- The measured outer map, signed Haar rooms and normal row budget share a positive
closed observation buffer at the selected physical point. The forcing agrees throughout
each smaller closed ball and the native source is observed only inside its paid room. -/
theorem reached_priced_normal_mean_buffer (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (order : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 order
    let P := max L 1
    ∃ Cproj>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ),
      ContMDiff IM 𝓘(ℝ,Target) ∞ Fout →
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
      m₁+1≤(blocks.block (stage+1)).grade →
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
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    let w₀ := funded i (centers i) start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let frame := actualFrame a i (w.point)
    let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
    let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let actual := fun z => (moved z).comp ((terminalHeldStrength frame w.C) z)
    OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
      (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y:Model,
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x → atlas.chart i x∈roomBase a →
      Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∀ tol:ℝ,let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (originalModel₀ terminalWidth i a (centers i) y,fast)<tol →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
        e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y ∧
        FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
          tensor basis₀ metric coords chart law support r i N y (fun z => centers i+(terminalWidth:ℝ) • z) forcing ∧
        ∃ gap>0,gap≤1 ∧ gap≤β ∧ ∀ v:{t:ℝ // 0<t},(v:ℝ)≤gap →
          let S := Metric.closedBall y (v:ℝ)
          S⊆V∩e.target ∧ S⊆N.domain ∧ EqOn N.forcing forcing S ∧
          ∀ K:ℝ,FullMetricRowJetPrice metric order K (field y) →
          let R := ∑ k:Fin qFrame,‖materialRowInsertion tensor k‖*
            (2^m₁*(((qFrame:ℝ)*2)*Cproj)*(|αt⁻¹| *P))
          WeightedJetBound order v S N.row ((1+((order:ℝ)+1)*((tol+‖fast‖+R)*K))*R) := by
  intro m₁ P
  obtain ⟨Cproj,pos,price⟩ := reached_affine_normal_row_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (tensor:=tensor)
    order L α₀ hα
  refine ⟨Cproj,pos,?_⟩
  intro a centers start small stage state low smoothFout analytic grade
    i native e β σ Fn Din pair Fbar field forcing w₀ V w frame f₀ f₁ moved actual
    columns x hx y coord inner epi nodes tol fast «near»
  obtain ⟨N,affine,pullEq,atN,stress,met,row,jet,force,roomsAt,payment⟩ :=
    reached_finite_normal_mean_prices_all_affine (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (tensor:=tensor)
      basis₀ metric positive coords chart preferred law support r a centers start small stage state L α₀ low
      smoothFout analytic x hx y coord epi nodes
  have yV : y∈V := by
    change centers i+(terminalWidth:ℝ) • y∈roomBase a
    rw [coord]
    exact inner
  have opV : IsOpen V := Metric.isOpen_ball.preimage
    (continuous_const.add (continuous_const.smul continuous_id))
  have ye := (reached_preferred_material_coordinate (atlas:=atlas) chart preferred centers
    terminalWidth small i x hx y coord).1
  let O := (V∩e.target)∩(N.domain∩{z | N.forcing z=forcing z})
  have openAt : O∈𝓝 y := inter_mem
    (inter_mem (opV.mem_nhds yV) (e.open_target.mem_nhds ye)) (inter_mem (N.openDomain.mem_nhds atN) force)
  obtain ⟨δ₁,hδ₁,buffer⟩ := Metric.mem_nhds_iff.mp openAt
  have βpos : 0<β := mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  let gap := min (δ₁/2) (min 1 β)
  have toOne : gap≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have toWidth : gap≤β := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨N,affine,pullEq,atN,stress,met,row,jet,roomsAt,payment,gap,
    lt_min (half_pos hδ₁) (lt_min zero_lt_one βpos),toOne,toWidth,?_⟩
  intro v hv S
  have covered : S⊆O := (Metric.closedBall_subset_ball
    ((hv.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁))).trans buffer
  refine ⟨fun _ hz=>(covered hz).1,fun _ hz=>(covered hz).2.1,fun _ hz=>(covered hz).2.2,?_⟩
  intro K early R
  exact price a centers start small stage state low analytic grade columns v (hv.trans toOne)
    (hv.trans toWidth) S y (Metric.mem_closedBall_self v.property.le) (fun _ hz=>(covered hz).1)
    Subset.rfl N affine row jet metric K early basis₀ chart tol «near»

include hh in
theorem reached_finite_normal_mean_prices_all (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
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
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y : Model,
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x →
      Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y ∧
        FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
          tensor basis₀ metric coords chart law support r i N y (fun z₀ => centers i+(terminalWidth:ℝ) • z₀) forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y atPoint epi nodes
  obtain ⟨N,_,rest⟩ := reached_finite_normal_mean_prices_all_affine
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (doors:=doors) (blocks:=blocks) (tensor:=tensor)
    basis₀ metric positive coords chart preferred law support r a centers start small stage state L α₀ low
    smoothFout analytic x hx y atPoint epi nodes
  exact ⟨N,rest⟩

include hh in
/-- The reached transfer state provides one normal chart, genuine forcing germ
and paid finite menus for both signs on a closed material neighborhood.
The material coordinate and the full measured jet are those of the same slot. -/
theorem reached_finite_normal_mean_prices (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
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
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y : Model,
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x →
      Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y ∧
        NormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
          tensor basis₀ metric coords chart law support r i N y (fun z₀ => centers i+(terminalWidth:ℝ) • z₀) forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y atPoint epi nodes
  obtain ⟨N,pullEq,atN,stress,met,row,jet,force,hits,paid⟩ := reached_finite_normal_mean_prices_all
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (doors:=doors) (blocks:=blocks) (tensor:=tensor)
    basis₀ metric positive coords chart preferred law support r a centers start small stage state L α₀ low
    smoothFout analytic x hx y atPoint epi nodes
  exact ⟨N,pullEq,atN,stress,met,row,jet,force,hits,
    FullNormalMeanLocalPayment.on_cutoff (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i N y _ forcing paid⟩

/-- The single-radius form retains the elected cell menus when a finite material cover is chosen. -/
def FullNormalMeanPaymentAt
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (point : Model→Model)
    (demand : Model→StrongDual ℝ Fibre) (d : ℝ) : Prop :=
    let S := {v : Fibre | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    let polarity := fun b : Bool => if b then (1:ℝ) else -1
    let ball := Metric.closedBall y d
    ball⊆N.domain ∧ EqOn N.forcing demand ball ∧
    (∀ m : ℕ,∃ C≥0,∀ z∈ball,∀ k≤m,
        ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
        ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C) ∧
    ∀ b : Bool,∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
      ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
        tensor basis₀ metric coords chart i (law i) (support i) r (polarity b) N y v.val (size v)) ∧
      ∀ z∈ball,∀ v∈(N.row z).ker,
        nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
        ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j)

/-- The physical material patch of a native coordinate ball. -/
def nativeNormalMaterialPatch (e : OpenPartialHomeomorph M Model) (z : Model) (d : ℝ) : Set M :=
  e.source ∩ e ⁻¹' Metric.ball z d

private theorem native_normal_patch_open (e : OpenPartialHomeomorph M Model) (z : Model) (d : ℝ) :
    IsOpen (nativeNormalMaterialPatch e z d) :=
  e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball

/-- For one reached global position and one transfer state, take a finite
cover of the physical manifold by the measured normal charts. Each inner
ball retains a compact collar in its original full paid ball. Spatial
prices are uniform across this finite family at every subsequent order. -/
theorem finite_reached_normal_mean_cover
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (centers : «ι»→Model) (terminal : Installation.FiniteInstallationFamily.Scale) (small : (terminal:ℝ)≤1)
    (F : M→Target) (σ : ℝ) (slot : M→«ι») (z₀ : M→Model)
    (N : ∀ x : M,NormalMeanChart Fibre qFrame F ((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)) σ)
    (demand : «ι»→Model→StrongDual ℝ Fibre)
    (material : ∀ x,((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)).symm (z₀ x)=x)
    (inside : ∀ x,z₀ x∈(N x).domain)
    (paid : ∀ x,FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r (slot x) (N x) (z₀ x)
      (fun z => centers (slot x)+(terminal:ℝ) • z) (demand (slot x))) :
    let e := fun x => (TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)
    ∃ I : Finset M,∃ width : M→ℝ,∃ gap>0,
      (∀ x∈I,gap≤width x/2 ∧ FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
        (fields:=fields) (spray:=spray) tensor basis₀ metric coords chart law support r (slot x)
        (N x) (z₀ x) (fun z => centers (slot x)+(terminal:ℝ) • z) (demand (slot x)) (width x)) ∧
      (∀ p : M,∃ x∈I,p∈nativeNormalMaterialPatch (e x) (z₀ x) (width x/2)) ∧
      (∀ x∈I,let core := (e x).symm '' Metric.closedBall (z₀ x) (width x/2)
        IsCompact core ∧ nativeNormalMaterialPatch (e x) (z₀ x) (width x/2)⊆core ∧
        core⊆nativeNormalMaterialPatch (e x) (z₀ x) (width x)) ∧
      ∀ m : ℕ,∃ C≥0,∀ x∈I,∀ z∈Metric.closedBall (z₀ x) (width x),∀ k≤m,
        ‖iteratedFDeriv ℝ k (N x).frame z‖≤C ∧ ‖iteratedFDeriv ℝ k (N x).row z‖≤C ∧
        ‖iteratedFDeriv ℝ k (N x).forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k (N x).position z‖≤C := by
  classical
  intro e
  have each (x : M) : ∃ d>0,FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) tensor basis₀ metric coords chart law support r (slot x)
      (N x) (z₀ x) (fun z => centers (slot x)+(terminal:ℝ) • z) (demand (slot x)) d := paid x
  choose width positive ok using each
  let U (x : M) := nativeNormalMaterialPatch (e x) (z₀ x) (width x/2)
  have target (x : M) : z₀ x∈(e x).target := (N x).inside (inside x)
  have covers : (univ : Set M)⊆⋃ x,U x := by
    intro x _
    refine mem_iUnion.mpr ⟨x,?_⟩
    have hx : x∈(e x).source := by simpa only [material x] using (e x).map_target (target x)
    have here : (e x) x=z₀ x := by
      calc
        (e x) x=(e x) ((e x).symm (z₀ x)) := congrArg (fun m => (e x) m) (material x).symm
        _=z₀ x := (e x).right_inv (target x)
    refine ⟨hx,?_⟩
    rw [here]
    exact Metric.mem_ball_self (half_pos (positive x))
  obtain ⟨I,sub⟩ := isCompact_univ.elim_finite_subcover U (fun x => native_normal_patch_open _ _ _) covers
  obtain ⟨gap,hgap,le⟩ := positive_floor_on_finset (fun x => width x/2) (fun x => half_pos (positive x)) I
  refine ⟨I,width,gap,hgap,fun x hx => ⟨le x hx,ok x⟩,?_,?_,?_⟩
  · intro x
    exact mem_iUnion₂.mp (sub (mem_univ x))
  · intro x _
    have inBall : Metric.closedBall (z₀ x) (width x/2)⊆Metric.ball (z₀ x) (width x) :=
      Metric.closedBall_subset_ball (half_lt_self (positive x))
    have inChart : Metric.closedBall (z₀ x) (width x/2)⊆(e x).target :=
      inBall.trans (Metric.ball_subset_closedBall.trans ((ok x).1.trans (N x).inside))
    refine ⟨(isCompact_closedBall _ _).image_of_continuousOn ((e x).continuousOn_symm.mono inChart),?_,?_⟩
    · intro p hp
      exact ⟨(e x) p,Metric.ball_subset_closedBall hp.2,(e x).left_inv hp.1⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨(e x).map_target (inChart hz),?_⟩
      simpa only [(e x).right_inv (inChart hz)] using inBall hz
  · intro m
    have bounds (x : M) := (ok x).2.2.1 m
    choose C nonneg bound using bounds
    let total := ∑ x∈I,C x
    have nn : 0≤total := Finset.sum_nonneg (fun x _ => nonneg x)
    refine ⟨total,nn,?_⟩
    intro x hx z hz k hk
    have leC : C x≤total := Finset.single_le_sum (fun w (_ : w∈I) => nonneg w) hx
    obtain ⟨a,b,c,d⟩ := bound x z hz k hk
    exact ⟨a.trans leC,b.trans leC,c.trans leC,d.trans leC⟩

section RealizedRowPart

open CriticalEmbedding.Endpoint

variable {F : M→(CriticalEmbedding.E (criticalDim n))} {eN : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σN : ℝ}

/-- The compactly supported normal chart for the weighted row part of the
demand. Its frame, metric, shape and absolute scale are those of the
original chart. -/
def measuredRowPartChart (N : NormalMeanChart Fibre qFrame F eN σN)
    (weight : Model→ℝ) (smooth : ContDiffOn ℝ ∞ weight N.domain) : NormalMeanChart Fibre qFrame F eN σN :=
  { N with
    support := N.support ∩ tsupport weight
    compact := N.compact.inter_right (isClosed_tsupport weight)
    buffered := fun _ hz => N.buffered hz.1
    forcing := fun z => weight z • ((metricRowCoefficient (N.metric z) (N.row z) (N.forcing z)).comp (N.row z))
    forcingSmooth := by
      have inv : ContDiffOn ℝ ∞ (fun z => metricRowRightInverse (N.metric z) (N.row z)) N.domain :=
        (contMDiffOn_metricRowRightInverse N.metric N.row N.metricSmooth.contMDiffOn N.rowSmooth.contMDiffOn
          N.positive N.onto).contDiffOn
      exact smooth.smul ((N.forcingSmooth.clm_comp inv).clm_comp N.rowSmooth)
    vanishes := by
      intro z hz off
      by_cases inSupport : z∈N.support
      · have zero : weight z=0 := by
          by_contra nz
          exact off ⟨inSupport,subset_tsupport weight nz⟩
        simp [zero]
      · simp [N.vanishes z hz inSupport,metricRowCoefficient] }

/-- The projected demand kills the whole true kernel. The ambient normal
position is exactly the original position times the same weight, and the
unrepresented part is the weighted demand on the metric kernel projection. -/
theorem measured_row_part_spec (N : NormalMeanChart Fibre qFrame F eN σN)
    (weight : Model→ℝ) (smooth : ContDiffOn ℝ ∞ weight N.domain) :
    let R := measuredRowPartChart N weight smooth
    let residual := fun z => weight z • (N.forcing z).comp (metricKernelProjection (N.metric z) (N.row z))
    ∀ z∈N.domain,
      (∀ Q∈(N.row z).ker,R.forcing z Q=0) ∧
      R.coefficient z=weight z • N.coefficient z ∧ R.position z=weight z • N.position z ∧
      (∀ Q : Fibre,R.forcing z Q+residual z Q=weight z*(N.forcing z Q)) ∧
      (∀ Q∈(N.row z).ker,residual z Q=weight z*(N.forcing z Q)) := by
  intro R residual z hz
  obtain ⟨whole,ker,coef,_⟩ :=
    fullDemandParts_weighted (N.metric z) (N.positive z hz) (N.row z) (N.onto z hz)
      (N.forcing z) (weight z)
  have coefficients : R.coefficient z=weight z • N.coefficient z := by
    change (-1/2:ℝ) • metricRowCoefficient (N.metric z) (N.row z)
      (weight z • fullRowDemand (N.metric z) (N.row z) (N.forcing z)) =
      weight z • ((-1/2:ℝ) • metricRowCoefficient (N.metric z) (N.row z) (N.forcing z))
    rw [coef,smul_comm]
  have placed : R.position z=weight z • N.position z := by
    change N.frame z ((InnerProductSpace.toDual ℝ ObsOut).symm (R.coefficient z))=_
    rw [coefficients,_root_.map_smul,_root_.map_smul] <;> rfl
  exact ⟨fun Q h => (ker Q h).1,coefficients,placed,
    fun Q => congrArg (fun T : StrongDual ℝ Fibre => T Q) whole,fun Q h => (ker Q h).2⟩

/-- The unweighted chart has the same physical normal position on its
domain. The residual covector restricts to the original covector on the
entire shape kernel. -/
theorem measured_row_projection (N : NormalMeanChart Fibre qFrame F eN σN) :
    let R := measuredRowPartChart N (fun _ => (1:ℝ)) contDiffOn_const
    (∀ z∈N.domain,∀ Q∈(N.row z).ker,R.forcing z Q=0) ∧ EqOn R.position N.position N.domain ∧
    ∀ z∈N.domain,let res := (N.forcing z).comp (metricKernelProjection (N.metric z) (N.row z))
      R.forcing z+res=N.forcing z ∧
        res.comp (N.row z).ker.subtypeL = (N.forcing z).comp (N.row z).ker.subtypeL := by
  intro R
  have read := measured_row_part_spec N (fun _ => (1:ℝ)) contDiffOn_const
  refine ⟨fun z hz => (read z hz).1,fun z hz => ?_,?_⟩
  · simpa only [one_smul] using (read z hz).2.2.1
  · intro z hz res
    constructor
    · ext Q
      simpa only [one_smul,one_mul,ContinuousLinearMap.add_apply] using (read z hz).2.2.2.1 Q
    · ext Q
      change ((N.forcing z).comp (metricKernelProjection (N.metric z) (N.row z))) Q.val = N.forcing z Q.val
      simpa only [one_smul,one_mul] using (read z hz).2.2.2.2 Q.val Q.property

/-- The relative interiors of the selected material collars carry a
smooth partition on the original compact manifold, including its empty
case. All weights vanish off their own material charts. -/
theorem finite_normal_material_partition {ι₀ : Type*} [Fintype ι₀]
    (e : ι₀→OpenPartialHomeomorph M Model) (center : ι₀→Model) (width : ι₀→ℝ)
    (cover : ∀ p:M,∃ i,p∈nativeNormalMaterialPatch (e i) (center i) (width i/2)) :
    ∃ part : SmoothPartitionOfUnity ι₀ IM M (univ:Set M),
      part.IsSubordinate (fun i => nativeNormalMaterialPatch (e i) (center i) (width i/2)) ∧
      ∀ p:M,∑ i,part i p=1 := by
  let U := fun i => nativeNormalMaterialPatch (e i) (center i) (width i/2)
  have union : (univ:Set M)⊆⋃ i,U i := fun p _ => mem_iUnion.mpr (cover p)
  obtain ⟨part,inside⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ U
    (fun i => native_normal_patch_open _ _ _) union
  exact ⟨part,inside,fun p => by simpa only [finsum_fintype] using part.sum_eq_one (mem_univ p)⟩

theorem native_weight_image_support (N : NormalMeanChart Fibre qFrame F eN σN)
    (mask : M→ℝ) :
    eN.symm '' (N.support ∩ tsupport (mask ∘ (eN.symm : Model→M))) ⊆ tsupport mask := by
  rintro _ ⟨z,hz,rfl⟩
  have target := N.inside (N.buffered hz.1)
  have atz := eN.continuousOn_symm.continuousAt (eN.open_target.mem_nhds target)
  by_contra off
  have vanish : (mask ∘ (eN.symm : Model→M)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [atz.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp off)] with t ht
    exact ht
  exact (notMem_tsupport_iff_eventuallyEq.mpr vanish) hz.2

/-- Place the row-projected displacement on the manifold for a prescribed
smooth physical mask. Its support is in the same physical mask and its
strain reads the projected part with the actual observing normalization. -/
theorem place_masked_normal_row (N : NormalMeanChart Fibre qFrame F eN σN)
    (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (mask : M→ℝ) (hmask : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0) :
    let w := mask ∘ (eN.symm : Model→M)
    ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
      (∀ y∈N.domain,P.field ∘ (eN.symm : Model→M) =ᶠ[𝓝 y] fun z => w z • N.position z) ∧
      ∀ y∈N.domain,∀ u v : Model,
        let Q := N.stress.symm (symmetricSquareProduct Model u v)
        quarticPacketComponent eN u v (linearStrain (I:=IM) σN F P.field) y =
          w y * (fullRowDemand (N.metric y) (N.row y) (N.forcing y) Q) := by
  intro w
  have hw : ContDiffOn ℝ ∞ w N.domain :=
    (hmask.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas maximal)).contDiffOn.mono N.inside
  let R := measuredRowPartChart N w hw
  obtain ⟨P,supp,germ⟩ := R.exists_placed maximal
  refine ⟨P,supp.trans (native_weight_image_support N mask),?_,?_⟩
  · intro y hy
    refine (germ y hy).trans ?_
    filter_upwards [N.openDomain.mem_nhds hy] with z hz
    exact (measured_row_part_spec N w hw z hz).2.2.1
  · intro y hy u v Q
    have hs := R.strain maximal smoothF scale hy (germ y hy) u v
    have ann := (measured_row_part_spec N w hw y hy).1 (R.kernelPart y Q) (R.kernelPart_mem hy Q)
    simpa only [ann,sub_zero] using hs

/-- Change the two tangent slots together before evaluating a stress in the
owning chart. Both coordinate isomorphisms belong to the actual charts. -/
def meanObserverStressMap (j₀ j₁ : Fibre≃ₗ[ℝ] SymmetricSquare Model) (J : Model→L[ℝ] Model) :
    Fibre→L[ℝ] Fibre :=
  j₁.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((symmetricSquareMapL J).comp j₀.toContinuousLinearEquiv.toContinuousLinearMap)

theorem mean_observer_stress_product (j₀ j₁ : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (J : Model→L[ℝ] Model) (u v : Model) :
    meanObserverStressMap j₀ j₁ J (j₀.symm (symmetricSquareProduct Model u v)) =
      j₁.symm (symmetricSquareProduct Model (J u) (J v)) := by
  change j₁.symm (symmetricSquareMapL J (j₀ (j₀.symm _)))=_
  rw [j₀.apply_symm_apply,symmetricSquareMapL_product]

end RealizedRowPart
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
