import CriticalEmbedding.Coefficients.Shape.MeasuredMean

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

include hh rawSmooth in
/-- On the actual calibrated row the unweighted slope of its affine change is paid
by the two low position derivatives and the measured center jet. The same
change supplies the full frame and a first-derivative bound on the original chart. -/
theorem reached_unscaled_affine_frame_price (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ K tol:ℝ,∃ Λ>0,∃ Q₁>0,
      ∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
        (stage:ℕ) (state:State) (low:ℝ),
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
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
      ∀ (O:Set Model),IsOpen O → O⊆atlas.observationSet centers terminalWidth i∩e.target →
      ∀ y∈V,y∈O → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
        AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric 1 K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let G := Fbar ∘ (e.symm:Model→M)
      let ref := fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
      let row := physicalMaterialShapeRow tensor σ G ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint) ∧
        ‖l‖≤Λ ∧ ‖fderiv ℝ field y‖≤tol+Kfast ∧ ∀ d:ℝ,0≤d → d≤1 → Metric.closedBall y d⊆O →
          (∀ z∈Metric.closedBall y d,‖fderiv ℝ N.frame z‖≤Q₁) ∧
          ∀ z∈Metric.closedBall y d,‖N.frame z-N.frame y‖≤Q₁*_root_.Dist.dist z y := by
  obtain ⟨Kfast,kp,priced⟩ := original_complete_first_pair_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  let P := max L 1
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  obtain ⟨Cr,cr,buyRef⟩ := exists_frozen_material_row_budget (p₁:=criticalDim n) (q₁:=qFrame)
    tensor 1 α₀ P hα hP
  obtain ⟨Cf,cf,buyFrame⟩ := exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame 1 α₀ P hα hP
  refine ⟨Kfast,kp,?_⟩
  intro K tol
  let H := |αt⁻¹| *P
  let U₀ := (qFrame:ℝ)*2
  let R := ∑ k:Fin qFrame,‖materialRowInsertion tensor k‖*(2^1*(U₀*Cr)*H)
  let Λ := 1+|(tol+Kfast+R)*K|
  let Q₁ := 1+|(1+2*Λ)*(U₀*Cf)|
  refine ⟨Λ,by dsimp only [Λ]; positivity,Q₁,by dsimp only [Q₁]; positivity,?_⟩
  intro a centers start small stage state low analytic i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column O opened inside y inner hy
    N affine value jet metric early old fast «near» G physicalFrame physicalRow
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  have centered : (fun z=>(terminalWidth:ℝ)⁻¹ • G z-off)=f₁ := by
    funext z; exact (smul_sub (terminalWidth:ℝ)⁻¹ _ _).symm
  have facts := analytic.native_tables small
  have smooth : ContDiffOn ℝ ∞ G O :=
    (physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)).1.mono (fun _ hz=>(inside hz).2)
  have sf : ContDiffOn ℝ ∞ f₁ O := by
    rw [←centered]
    exact (smooth.const_smul _).sub contDiffOn_const
  have first (z:Model) (hz:z∈O) := (facts.2.2 i z (inside hz).1).1
  have lowJets (j:ℕ) (hj:j≤2) (z:Model) (hz:z∈O) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ f₁) z‖≤P :=
    ((facts.2.2 i z (inside hz).1).2.1 j hj).trans (le_max_left _ _)
  have inject (z:Model) (hz:z∈O) : Injective (fderiv ℝ f₁ z) := by
    intro u v eq
    by_contra ne
    have bound := (first z hz).2 (u-v)
    change α₀*‖u-v‖≤‖fderiv ℝ f₁ z (u-v)‖ at bound
    rw [map_sub,eq,sub_self,norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  let one : Installation.FiniteInstallationFamily.Scale := ⟨1,zero_lt_one⟩
  have slopes : WeightedJetBound 1 one O (fderiv ℝ f₁) P :=
    ⟨hP,fun k hk z hz=>by simpa only [one,one_pow,one_mul] using lowJets k (by omega) z hz⟩
  have curves (k:ℕ) (hk:k≤1) (z:Model) (hz:z∈O) :
      (one:ℝ)^k*(|αt⁻¹| *‖iteratedFDeriv ℝ (k+2) f₁ z‖)≤H := by
    have h := mul_le_mul_of_nonneg_left (lowJets (k+1) (by omega) z hz) (abs_nonneg αt⁻¹)
    simpa only [one,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using h
  let baseAt := (base y).comp (strength₁ y)
  have col (k:Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1:ℝ))‖≤2 :=
    (column k y inner).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _=>2) col
  have cap₁ : ‖actual y‖≤U₀ := by
    have same : actual y = (GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection
      (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by ext v; rfl
    rw [same]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using through.2
  let id₀ := fun _ : Model => ContinuousLinearMap.id ℝ ObsOut
  let normRef := fun z => (firstJetNormal (fderiv ℝ f₁ z)).starProjection.comp (actual y)
  let physRef := fun z => (firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  let normRow := physicalMaterialShapeRow tensor αt f₁ normRef id₀
  let physRow := physicalMaterialShapeRow tensor σ G physRef id₀
  have aligned := scaled_terminal_shape_reading tensor opened G f₁ smooth (terminalWidth:ℝ) terminalWidth.property αt off
    (fun z => congrFun centered.symm z) normRef id₀
  have rows : EqOn normRow physRow O := by
    intro z hz
    obtain ⟨same,read⟩ := aligned z hz
    have here : PhysicalRowReading tensor σ G physRef id₀ normRow z := by
      intro u w
      have h := read u w
      change normRow z (tensor.symm (symmetricSquareProduct Model u w)) =
        σ⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
          (nativeSecondFormArray G z u w) at h
      change normRow z (tensor.symm (symmetricSquareProduct Model u w)) =
        σ⁻¹ • ((physRef z).comp (id₀ z)).adjoint (nativeSecondFormArray G z u w)
      simpa only [normRef,physRef,id₀,ContinuousLinearMap.comp_id,same] using h
    exact here.eq_material (smooth.contDiffAt (opened.mem_nhds hz))
  have normalRef : ContDiffOn ℝ ∞ normRef O :=
    (smooth_normal_projector f₁ opened sf inject).clm_comp contDiffOn_const
  have rowSmooth := smooth_physical_shape_row tensor αt f₁ opened sf normRef normalRef
    (fun z _ a=>(firstJetNormal (fderiv ℝ f₁ z)).starProjection_apply_mem _)
  have refPrice : WeightedJetBound 1 one O normRow R :=
    (buyRef one O O opened (fun _ h=>h) f₁ sf inject (fun z hz v=>(first z hz).2 v)
      slopes αt H (mul_nonneg (abs_nonneg _) hP) curves (actual y) U₀ cap₁).2
  obtain ⟨l,rowsEq,framesEq⟩ := affine
  refine ⟨l,rowsEq,framesEq,?_⟩
  let A := fun z:Model=>ContinuousLinearMap.id ℝ ObsOut+l (z-y)
  have eq : EqOn N.row (fun z=>(A z).comp (normRow z)) O := by
    intro z hz
    rw [rowsEq]
    change (A z).comp (physRow z)=(A z).comp (normRow z)
    rw [rows hz]
  have eq₀ : N.row y=normRow y := by
    simpa only [A,sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using eq hy
  have paid : FullMetricRowJetPrice metric 1 K (normRow y) := (value.symm.trans eq₀) ▸ early
  have distance : ‖fderiv ℝ field y-fast‖≤tol := by
    rw [←dist_eq_norm]
    exact (le_max_right (_root_.Dist.dist (field y) old) _).trans «near».le
  have firstAt : (one:ℝ)*‖fderiv ℝ field y‖≤tol+Kfast := by
    rw [show (one:ℝ)=1 by rfl,one_mul]
    calc _ = ‖(fderiv ℝ field y-fast)+fast‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
         _ ≤ _ := add_le_add distance (priced terminalWidth a (centers i) y inner).2
  have deriv := (eq.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq.symm.trans jet
  have finger : WeightedJetBound 1 one ({y}:Set Model) normRow R :=
    ⟨refPrice.1,fun k hk z hz=>refPrice.2 k hk z ((Set.mem_singleton_iff.mp hz).symm ▸ hy)⟩
  have slope := weighted_affine_slope_from_measured_jet metric normRow field y l opened rowSmooth
    one 1 (Set.mem_singleton y) (Set.singleton_subset_iff.mpr hy)
    (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))) finger paid firstAt deriv
  have ls : ‖l‖≤Λ := by
    calc _ ≤ (tol+Kfast+R)*K := by simpa only [one,one_mul] using slope
         _ ≤ Λ := by dsimp only [Λ]; linarith only [le_abs_self ((tol+Kfast+R)*K)]
  refine ⟨ls,by simpa only [one,one_mul] using firstAt,?_⟩
  intro d hd smallD retain
  let Z := Metric.closedBall y d
  have smallBall : Z⊆Metric.closedBall y (one:ℝ) := Metric.closedBall_subset_closedBall smallD
  have atZ := buyFrame one O Z opened retain f₁ sf inject (fun z hz v=>(first z (retain hz)).2 v)
    ⟨hP,fun k hk z hz=>slopes.2 k hk z (retain hz)⟩ (actual y) U₀ cap₁ y smallBall l Λ
    (by simpa only [one,one_mul] using ls)
  have sameFrame : EqOn N.frame (fun z=>(normRef z).comp (A z).adjoint) O := by
    intro z hz
    rw [framesEq]
    change (physRef z).comp (A z).adjoint=(normRef z).comp (A z).adjoint
    simp only [physRef,normRef,(aligned z hz).1]
  have hA : ContDiff ℝ ∞ A :=
    contDiff_const.add (l.contDiff.comp (contDiff_id.sub contDiff_const))
  let adj : (ObsOut→L[ℝ]ObsOut)≃ₗᵢ[ℝ](ObsOut→L[ℝ]ObsOut) := ContinuousLinearMap.adjoint
  have smoothFrame : ContDiffOn ℝ ∞ N.frame O := (normalRef.clm_comp
    (adj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hA.contDiffOn)).congr sameFrame
  have norm (z:Model) (hz:z∈Z) : ‖fderiv ℝ N.frame z‖≤Q₁ := by
    rw [(sameFrame.eventuallyEq_of_mem (opened.mem_nhds (retain hz))).fderiv_eq]
    have h := atZ.2 1 le_rfl z hz
    have h' : ‖fderiv ℝ (fun z=>(normRef z).comp (A z).adjoint) z‖≤(1+2*Λ)*(U₀*Cf) := by
      norm_num only [one,one_pow,one_mul,norm_iteratedFDeriv_one,Nat.cast_one] at h
      exact h
    exact h'.trans (by dsimp only [Q₁]; linarith only [le_abs_self ((1+2*Λ)*(U₀*Cf))])
  refine ⟨norm,?_⟩
  intro z hz
  have delta := (convex_closedBall y d).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx=>(smoothFrame.contDiffAt (opened.mem_nhds (retain hx))).differentiableAt (by simp))
    norm (Metric.mem_closedBall_self hd) hz
  simpa only [dist_eq_norm] using delta

include hh rawSmooth in
/-- On both actual feedback bands the entire frame varies by at most η on the prescribed
multiple of the wavelength, including its action on every output vector. -/
theorem reached_frame_on_feedback_lengths (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ K tol:ℝ,∃ Λ>0,∃ Q₁>0,
      ∀ (stage:ℕ) (b η:ℝ),0<b → 0<η → ∃ entry>0,∀ a∈rooms.centers,
      ∀ (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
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
      ∀ y∈V,∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
        AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric 1 K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let G := Fbar ∘ (e.symm:Model→M)
      let ref := fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
      let row := physicalMaterialShapeRow tensor σ G ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint) ∧
        ‖l‖≤Λ ∧ ‖fderiv ℝ field y‖≤tol+Kfast ∧ ∀ (par:PhysicalFeedbackParameters n stage)
          (x:ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          let d:=b*Real.sqrt (state.amplitude^x)
          (∀ z∈Metric.closedBall y d,‖fderiv ℝ N.frame z‖≤Q₁) ∧
          ∀ z∈Metric.closedBall y d,‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤‖N.frame y‖+η ∧
            ∀ v:ObsOut,‖N.frame y v‖-η*‖v‖≤‖N.frame z v‖ := by
  obtain ⟨Kfast,hfast,buy⟩ := reached_unscaled_affine_frame_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  obtain ⟨gap,hgap,collars⟩ := rooms.native_interpolation_collars
  refine ⟨Kfast,hfast,?_⟩
  intro K tol
  obtain ⟨Λ,hΛ,Q₁,hQ,atState⟩ := buy K tol
  refine ⟨Λ,hΛ,Q₁,hQ,?_⟩
  intro stage b η hb hη
  obtain ⟨entry,positive,radius⟩ := feedback_frame_radius_cap stage b Q₁ gap η hb hQ.le hgap hη
  refine ⟨entry,positive,?_⟩
  intro a ha centers start small state low analytic enter i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column y inner N affine value jet
    metric early old fast «near» G ref row
  let O := (fun z:Model=>centers i+(terminalWidth:ℝ)•z) ⁻¹'
    Metric.ball (atlas.chart i a) (rooms.radius a/4)
  obtain ⟨_,opened,inside,contain⟩ := collars a ha centers terminalWidth small
  have yO : y∈O := contain 0 hgap.le y inner (Metric.mem_closedBall_self le_rfl)
  obtain ⟨l,rows,frames,slope,first,around⟩ := atState a centers start small stage state low
    analytic column O opened inside y inner yO N affine value jet metric early «near»
  refine ⟨l,rows,frames,slope,first,?_⟩
  intro par x label d
  have bigger : blockExponent stage≤x := by
    rcases label with e₀ | e₁
    · exact e₀.ge
    · rw [e₁]
      linarith only [par.beta_pos]
  obtain ⟨hd,unit,within,fee⟩ := radius state.positive state.small.le enter bigger
  obtain ⟨derivatives,lip⟩ := around d hd.le unit (contain d within y inner)
  refine ⟨derivatives,?_⟩
  intro z hz
  have osc : ‖N.frame z-N.frame y‖≤η :=
    (lip z hz).trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) hQ.le).trans fee)
  refine ⟨osc,?_,?_⟩
  · calc _ = ‖(N.frame z-N.frame y)+N.frame y‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
         _ ≤ _ := by linarith only [osc]
  · intro v
    have close : ‖N.frame z v-N.frame y v‖≤η*‖v‖ :=
      ((N.frame z-N.frame y).le_opNorm v).trans (mul_le_mul_of_nonneg_right osc (norm_nonneg _))
    have upper : ‖N.frame y v‖≤‖N.frame z v-N.frame y v‖+‖N.frame z v‖ := by
      calc _ = ‖(N.frame y v-N.frame z v)+N.frame z v‖ := by rw [sub_add_cancel]
           _ ≤ _ := norm_add_le _ _
           _ = _ := by rw [norm_sub_rev]
    linarith only [upper,close]


/-- The material Taylor grade may exceed the block's requested grade.
The two inequalities reserve the measured row's interpolation orders
inside the correction table purchased at that very block. -/
structure PaidMaterialGrades (n : ℕ) where
  grade : ℕ → ℕ → ℕ
  orders : ∀ stage m : ℕ,
    let L := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackBase (grade stage m) L (0 : Fin 2).castSucc + 3
    1 ≤ J ∧ J + 514 ≤ quarticFeedbackOrder m L

def PaidMaterialGrades.blockGrades (n : ℕ) : PaidMaterialGrades n where
  grade := fun _ m => m
  orders := native_quartic_moment_orders n

/-- The fixed Taylor truncation uses the third band of the original block. -/
def PaidMaterialGrades.fixedFlight (n : ℕ) : PaidMaterialGrades n where
  grade := fun stage m => m + (nativeGridFeedbackDepth n stage - 520) + 3
  orders := by
    intro stage m L J
    have returns : 4 < ((L:ℝ)+1)*(32*blockExponent stage/10000) := by
      have bought := (nativeGridFeedbackDepth_spec n stage).1
      simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
      dsimp only [L]
      convert bought using 1 <;> push_cast <;> ring
    have reserve := fixed_flight_return_budget (blockExponent_pos stage) ((blockExponent_le stage).trans (by norm_num)) L returns
    refine ⟨?_,quarticFeedback_augmented_reader_order m L (L-520) reserve.2.1⟩
    dsimp only [J]
    omega

/-- The displacement test accepts the quantitative interpolation interval;
the original two-band test remains available with its original loss. -/
def materialWindowLoss {n stage : ℕ} (interpolation : Bool)
    (par : PhysicalFeedbackParameters n stage) (band loss : ℝ) : Prop :=
  if interpolation then sampledFeedbackBand true par (band-2*par.β-2*loss)
  else loss≤2*par.η

theorem materialWindowLoss.band {n stage : ℕ} {interpolation : Bool}
    (par : PhysicalFeedbackParameters n stage) {band loss : ℝ}
    (choice : band=blockExponent stage ∨ band=blockExponent stage+2*par.β)
    (paid : materialWindowLoss interpolation par band loss) :
    sampledFeedbackBand true par (band-2*par.β-2*loss) := by
  cases interpolation with
  | false => exact gaussian_flight_exponent par choice paid
  | true => exact paid

include hh rawSmooth in
/-- The initial-normal receipt and the same affine frame yield the uniform
price two at every order requested by the actual MTJ source. The price of the
unnormalized slope enters the amplitude threshold for the two physical bands. -/
theorem reached_mtj_frame_on_sampled_band_with_orders (grades : PaidMaterialGrades n) (flight : Bool := true) (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ K tol:ℝ,∃ Λ>0,∃ Q₁>0,
      ∀ (stage m:ℕ) (b η:ℝ),0<b → 0<η →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase (grades.grade stage m) returns (0:Fin 2).castSucc+3
      ∃ entry>0,∀ a∈rooms.centers,
      ∀ (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage
        (quarticFeedbackOrder m returns) state →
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
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y∈V,∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),y∈N.domain →
        AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric 1 K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let G := Fbar ∘ (e.symm:Model→M)
      let ref := fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
      let row := physicalMaterialShapeRow tensor σ G ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint) ∧
        ‖l‖≤Λ ∧ ‖fderiv ℝ field y‖≤tol+Kfast ∧ ∀ (par:PhysicalFeedbackParameters n stage)
          (x:ℝ), sampledFeedbackBand flight par x →
          let d:=b*Real.sqrt (state.amplitude^x)
          let Z:=Metric.closedBall y d
          ∃ hd:0<d, (∀ z∈Z,‖fderiv ℝ N.frame z‖≤Q₁) ∧
            (∀ z∈Z,‖N.frame z-N.frame y‖≤η ∧
              ‖N.frame z‖≤2 ∧ ∀v:ObsOut,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
            (∀ k≤J,0<k → ∀ z∈Z,d^k*‖iteratedFDeriv ℝ k N.frame z‖≤η) ∧
            WeightedJetBound J ⟨d,hd⟩ Z N.frame 2 := by
  obtain ⟨Kfast,hfast,buy⟩ := reached_unscaled_affine_frame_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  obtain ⟨gap,hgap,collars⟩ := rooms.native_interpolation_collars
  refine ⟨Kfast,hfast,?_⟩
  intro K tol
  obtain ⟨Λ,hΛ,Q₁,hQ,atState⟩ := buy K tol
  refine ⟨Λ,hΛ,Q₁,hQ,?_⟩
  intro stage m b η hb hη returns J
  let P:=max L 1
  have hP:0≤P:=zero_le_one.trans (le_max_right _ _)
  obtain ⟨C,hC,frameBudget⟩ := exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame J α₀ P hα hP
  let U₀:ℝ:=(qFrame:ℝ)*2
  let W:ℝ:=(1+((J:ℝ)+1)*Λ)*(U₀*C)
  have hW : 0≤W := by dsimp only [W,U₀]; positivity
  let gain := physicalFeedbackMargin stage-blockExponent stage/1024-blockExponent stage/512
  have hg : 0<gain := by dsimp only [gain,physicalFeedbackMargin]; linarith only [blockExponent_pos stage]
  have targetPos : 0<min 1 η := lt_min zero_lt_one hη
  have hM : 0≤b*(1+W) := mul_nonneg hb.le (by linarith)
  obtain ⟨radius,positive,radiusFee⟩ := feedback_flight_radius_cap stage b Q₁ gap (min 1 η) hb hQ.le hgap targetPos
  let entry:=min radius (fixedSourceThreshold (b*(1+W)) gain (min 1 η))
  refine ⟨entry,lt_min positive (fixedSourceThreshold_spec hM hg targetPos).1,?_⟩
  intro a ha centers start small state low standard source exp enter i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column initial y inner N yN affine value jet
    metric early old fast «near» G ref row
  let O := (fun z:Model=>centers i+(terminalWidth:ℝ)•z) ⁻¹'
    Metric.ball (atlas.chart i a) (rooms.radius a/4)
  obtain ⟨_,opened,inside,contain⟩ := collars a ha centers terminalWidth small
  have yO : y∈O := contain 0 hgap.le y inner (Metric.mem_closedBall_self le_rfl)
  obtain ⟨l,rowsEq,frameEq,slope,first,around⟩ := atState a centers start small stage state low
    source.1 column O opened inside y inner yO N affine value jet metric early «near»
  refine ⟨l,rowsEq,frameEq,slope,first,?_⟩
  intro par x label d Z
  have bigger := label.floor
  obtain ⟨hd,unit,within,fee⟩ := radiusFee state.positive state.small.le (enter.trans (min_le_left _ _)) bigger
  have retain : Z⊆O := contain d within y inner
  obtain ⟨derivatives,lip⟩ := around d hd.le unit retain
  have osc (z:Model) (hz:z∈Z) : ‖N.frame z-N.frame y‖≤min 1 η :=
    (lip z hz).trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) hQ.le).trans fee)
  obtain ⟨bw,bu,uh,ub,_,_,_,_,_,pay⟩ := native_flight_interpolation_window standard exp par x label.floor
  let u:=β*state.amplitude^(blockExponent stage/1024)
  have paid : (1+W)*(d/u)≤min 1 η := by
    calc _ = (b*(1+W))*(Real.sqrt (state.amplitude^x)/u) := by dsimp only [d]; ring
         _ ≤ _ := pay _ hM _ targetPos (enter.trans (min_le_right _ _))
  have smallRatio : d/β≤d/u := div_le_div_of_nonneg_left hd.le uh ub
  have whole : (1+W)*(d/β)≤min 1 η :=
    (mul_le_mul_of_nonneg_left smallRatio (by linarith only [hW])).trans paid
  have ratio : d/β≤1 := (le_mul_of_one_le_left (div_nonneg hd.le bw.le) (by linarith only [hW] : 1≤1+W)).trans
    (whole.trans (min_le_left _ _))
  have fits : d≤β := (div_le_one bw).mp ratio
  have many := (grades.orders stage m).2
  obtain ⟨coercive,slopes,_⟩ := normalized_native_shape_budget_at_source_order atlas centers terminalWidth
    small blocks.block g Fout αt L α₀ low stage state _ source J (by dsimp only [J,returns]; omega)
    ⟨β,bw⟩ bu (Or.inr le_rfl) i O (fun _ hz=>(inside hz).1)
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  have centered : (fun z=>(terminalWidth:ℝ)⁻¹ • G z-off)=f₁ := by
    funext z; exact (smul_sub (terminalWidth:ℝ)⁻¹ _ _).symm
  have facts := source.native_source small
  have smooth : ContDiffOn ℝ ∞ G O :=
    (physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)).1.mono (fun _ hz=>(inside hz).2)
  have sf : ContDiffOn ℝ ∞ f₁ O := by rw [←centered]; exact (smooth.const_smul _).sub contDiffOn_const
  have inject (z:Model) (hz:z∈O) : Injective (fderiv ℝ f₁ z) := by
    intro u v eq
    by_contra ne
    have bound := (coercive z hz).2 (u-v)
    change α₀*‖u-v‖≤‖fderiv ℝ f₁ z (u-v)‖ at bound
    rw [map_sub,eq,sub_self,norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  let baseAt := (base y).comp (strength₁ y)
  have col (k:Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1:ℝ))‖≤2 :=
    (column k y inner).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _=>2) col
  have cap₁ : ‖actual y‖≤U₀ := by
    have same : actual y = (GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection
      (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by ext v; rfl
    rw [same]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using through.2
  let refN:=fun z=>(firstJetNormal (fderiv ℝ f₁ z)).starProjection.comp (actual y)
  let A:=fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint
  have aligned := scaled_terminal_shape_reading tensor opened G f₁ smooth terminalWidth
    terminalWidth.property αt off (fun z=>congrFun centered.symm z) refN
    (fun _=>ContinuousLinearMap.id ℝ ObsOut)
  have same : EqOn N.frame (fun z=>(refN z).comp (A z)) O := by
    intro z hz
    rw [frameEq]
    simp only [ref,refN,A,(aligned z hz).1]
  have full := frameBudget ⟨β,bw⟩ O Z opened retain f₁ sf inject
    (fun z hz v=>(coercive z (retain hz)).2 v)
    ⟨slopes.1,fun k hk z hz=>slopes.2 k hk z (retain hz)⟩
    (actual y) U₀ cap₁ y (Metric.closedBall_subset_closedBall fits) l Λ
    ((mul_le_of_le_one_left (norm_nonneg l) bu).trans slope)
  obtain ⟨_,centerUpper,centerLower⟩ := reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (doors:=doors) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=tensor) a centers start Fbar facts.1 facts.2.1 small y initial inner σ N yN affine
  have ceiling (z:Model) (hz:z∈Z) : ‖N.frame z‖≤2 := by
    have tri:=norm_add_le (N.frame z-N.frame y) (N.frame y)
    rw [sub_add_cancel] at tri
    linarith only [tri,centerUpper,(osc z hz).trans (min_le_left _ _)]
  have high (k:ℕ) (hk:k≤J) (positive:0<k) (z:Model) (hz:z∈Z) :
      d^k*‖iteratedFDeriv ℝ k N.frame z‖≤min 1 η := by
    have h : β^k*‖iteratedFDeriv ℝ k N.frame z‖≤W := by
      rw [((same.eventuallyEq_of_mem (opened.mem_nhds (retain hz))).iteratedFDeriv ℝ k).eq_of_nhds]
      exact full.2 k hk z hz
    have smaller : (d/β)^k≤d/β := by
      simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hd.le bw.le) ratio positive
    calc
      _ = (d/β)^k*(β^k*‖iteratedFDeriv ℝ k N.frame z‖) := by
        rw [←mul_assoc,←mul_pow,div_mul_cancel₀ _ bw.ne']
      _ ≤ (d/β)^k*W := mul_le_mul_of_nonneg_left h (pow_nonneg (div_nonneg hd.le bw.le) k)
      _ ≤ (d/β)*W := mul_le_mul_of_nonneg_right smaller hW
      _ ≤ (1+W)*(d/β) := by nlinarith only [div_nonneg hd.le bw.le]
      _ ≤ min 1 η := whole
  refine ⟨hd,derivatives,?_,(fun k hk hn z hz=>(high k hk hn z hz).trans (min_le_right _ _)),by norm_num,?_⟩
  · intro z hz
    refine ⟨(osc z hz).trans (min_le_right _ _),ceiling z hz,?_⟩
    intro v
    have diff : ‖N.frame z v-N.frame y v‖≤η*‖v‖ :=
      ((N.frame z-N.frame y).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((osc z hz).trans (min_le_right _ _)) (norm_nonneg _))
    have tri := norm_add_le (N.frame y v-N.frame z v) (N.frame z v)
    rw [sub_add_cancel,norm_sub_rev] at tri
    rw [sub_mul]
    linarith only [diff,tri,(centerLower v).1]
  · intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact ceiling z hz
    | succ k => exact ((high (k+1) hk (Nat.zero_lt_succ k) z hz).trans
        (min_le_left _ _)).trans (by norm_num)


include hh rawSmooth in
theorem reached_mtj_frame_on_sampled_band (flight : Bool := true) (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ K tol:ℝ,∃ Λ>0,∃ Q₁>0,
      ∀ (stage m:ℕ) (b η:ℝ),0<b → 0<η →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m returns (0:Fin 2).castSucc+3
      ∃ entry>0,∀ a∈rooms.centers,
      ∀ (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage
        (quarticFeedbackOrder m returns) state →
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
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y∈V,∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),y∈N.domain →
        AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric 1 K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let G := Fbar ∘ (e.symm:Model→M)
      let ref := fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
      let row := physicalMaterialShapeRow tensor σ G ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint) ∧
        ‖l‖≤Λ ∧ ‖fderiv ℝ field y‖≤tol+Kfast ∧ ∀ (par:PhysicalFeedbackParameters n stage)
          (x:ℝ), sampledFeedbackBand flight par x →
          let d:=b*Real.sqrt (state.amplitude^x)
          let Z:=Metric.closedBall y d
          ∃ hd:0<d, (∀ z∈Z,‖fderiv ℝ N.frame z‖≤Q₁) ∧
            (∀ z∈Z,‖N.frame z-N.frame y‖≤η ∧
              ‖N.frame z‖≤2 ∧ ∀v:ObsOut,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
            (∀ k≤J,0<k → ∀ z∈Z,d^k*‖iteratedFDeriv ℝ k N.frame z‖≤η) ∧
            WeightedJetBound J ⟨d,hd⟩ Z N.frame 2 :=
  reached_mtj_frame_on_sampled_band_with_orders (grades:=PaidMaterialGrades.blockGrades n) (flight:=flight) (tensor:=tensor) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_mtj_frame_on_feedback_lengths (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ K tol:ℝ,∃ Λ>0,∃ Q₁>0,
      ∀ (stage m:ℕ) (b η:ℝ),0<b → 0<η →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m returns (0:Fin 2).castSucc+3
      ∃ entry>0,∀ a∈rooms.centers,
      ∀ (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage
        (quarticFeedbackOrder m returns) state →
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
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y∈V,∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),y∈N.domain →
        AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric 1 K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let G := Fbar ∘ (e.symm:Model→M)
      let ref := fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
      let row := physicalMaterialShapeRow tensor σ G ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint) ∧
        ‖l‖≤Λ ∧ ‖fderiv ℝ field y‖≤tol+Kfast ∧ ∀ (par:PhysicalFeedbackParameters n stage)
          (x:ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          let d:=b*Real.sqrt (state.amplitude^x)
          let Z:=Metric.closedBall y d
          ∃ hd:0<d, (∀ z∈Z,‖fderiv ℝ N.frame z‖≤Q₁) ∧
            (∀ z∈Z,‖N.frame z-N.frame y‖≤η ∧
              ‖N.frame z‖≤2 ∧ ∀v:ObsOut,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
            (∀ k≤J,0<k → ∀ z∈Z,d^k*‖iteratedFDeriv ℝ k N.frame z‖≤η) ∧
            WeightedJetBound J ⟨d,hd⟩ Z N.frame 2 := by
  exact reached_mtj_frame_on_sampled_band (flight:=false) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα

include hh rawSmooth in
/-- Pay the complete first center derivative in the calibrated row estimate with one price over the
original finite atlas and all late output frames. The remaining curvature price displays the
inverse of the selected terminal slope. -/
theorem reached_normal_row_with_original_fast_price (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 d₁
    let P := max L 1
    ∃ Cproj>0,∃ Kfast>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : m₁+1≤(blocks.block (stage+1)).grade),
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
      ∀ (v:{r:ℝ // 0<r}), (v:ℝ)≤1 → (v:ℝ)≤β →
      ∀ (S:Set Model) (y:Model),y∈S → S⊆V∩e.target → S⊆Metric.closedBall y (v:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric d₁ K (field y) →
      ∀ tol:ℝ,
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let H := |αt⁻¹| *P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      WeightedJetBound d₁ v S N.row ((1+((d₁:ℝ)+1)*((tol+Kfast+R)*K))*R) := by
  intro m₁ P
  obtain ⟨Cproj,cp,purchase⟩ := reached_affine_normal_row_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    d₁ L α₀ hα
  obtain ⟨Kfast,kp,buy⟩ := original_complete_first_pair_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  refine ⟨Cproj,cp,Kfast,kp,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column v unit fit S y hy inner window
    N affine value deriv metric K early tol old fast «near» H R
  have actualCost := purchase a centers start small stage state low analytic grade column v unit fit S y
    hy inner window N affine value deriv metric K early basis₀ chart tol «near»
  have hfast : ‖fast‖≤Kfast := (buy terminalWidth a (centers i) y (inner hy).1).2
  have hK : 0≤K := (norm_nonneg _).trans early.2.2.1
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  have hH : 0≤H := mul_nonneg (abs_nonneg _) hP
  have hR : 0≤R := Finset.sum_nonneg (fun k _ => mul_nonneg (norm_nonneg _) (by positivity))
  have hcost := mul_le_mul_of_nonneg_right (add_le_add (add_le_add (le_refl tol) hfast) (le_refl R)) hK
  have acc := mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hcost (by positivity : 0≤(d₁:ℝ)+1))) hR
  refine ⟨actualCost.1.trans acc,?_⟩
  intro k hk z hz
  exact (actualCost.2 k hk z hz).trans acc

include hh rawSmooth in
/-- The next paid order of the same smoothed state controls the derivative of
its calibrated row. The complete first reading gives the center price before
the state is chosen. On a smaller ball the allowed radius still records the
original inverse-width loss. -/
theorem reached_normal_row_first_jet_from_state (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (J : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := J+1
    let P := max L 1
    ∃ Cproj>0,∃ Kfast>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : J+2≤(blocks.block (stage+1)).grade),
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
      ∀ (v:{r:ℝ // 0<r}), (v:ℝ)≤1 → (v:ℝ)≤β →
      ∀ (S:Set Model) (y:Model),y∈S → S⊆V∩e.target → S⊆Metric.closedBall y (v:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric m₁ K (field y) →
      ∀ tol:ℝ,
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let H := |αt⁻¹| *P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      let Rrow := (1+((m₁:ℝ)+1)*((tol+Kfast+R)*K))*R
      ‖fderiv ℝ N.row y‖≤tol+Kfast ∧ WeightedJetBound m₁ v S N.row Rrow ∧
        (∀ t:Installation.FiniteInstallationFamily.Scale,(t:ℝ)≤v → WeightedJetBound J t S N.row Rrow ∧
          WeightedJetBound J t S (fderiv ℝ N.row) (Rrow/(v:ℝ)) ∧
          ∀ k≤J,∀ x∈S,(t:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ N.row) x‖≤
            ((t:ℝ)/(v:ℝ))^k*(Rrow/(v:ℝ))) ∧
        ∀ d₀:ℝ,0<d₀ → Metric.closedBall y d₀⊆S∩N.domain → ∀ η:ℝ,0<η → 1≤J →
          let δloc := min d₀ (min (v:ℝ) (η*(v:ℝ)/(1+Rrow/(v:ℝ))))
          0<δloc ∧ ∀ t:Installation.FiniteInstallationFamily.Scale,(t:ℝ)≤δloc →
            (∀ x∈Metric.closedBall y (t:ℝ),‖fderiv ℝ N.row x-fderiv ℝ N.row y‖≤η) ∧
            WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ N.row) (tol+Kfast+η) := by
  intro m₁ P
  obtain ⟨Cproj,cp,purchase⟩ := reached_affine_normal_row_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    m₁ L α₀ hα
  obtain ⟨Kfast,kp,buy⟩ := original_complete_first_pair_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  refine ⟨Cproj,cp,Kfast,kp,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column v unit fit S y hy inner window
    N affine value deriv metric K early tol old fast «near» H R Rrow
  have level : max 1 m₁=m₁ := max_eq_right (Nat.succ_le_succ (Nat.zero_le J))
  have allowed : max 1 m₁+1≤(blocks.block (stage+1)).grade := by rw [level]; exact grade
  have actualCost := purchase a centers start small stage state low analytic allowed column v unit fit S y
    hy inner window N affine value deriv metric K early basis₀ chart tol «near»
  simp only [level] at actualCost
  have hfast : ‖fast‖≤Kfast := (buy terminalWidth a (centers i) y (inner hy).1).2
  have hK : 0≤K := (norm_nonneg _).trans early.2.2.1
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  have hH : 0≤H := mul_nonneg (abs_nonneg _) hP
  have hR : 0≤R := Finset.sum_nonneg (fun k _ => mul_nonneg (norm_nonneg _) (by positivity))
  have hcost := mul_le_mul_of_nonneg_right (add_le_add (add_le_add (le_refl tol) hfast) (le_refl R)) hK
  have acc := mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hcost (by positivity : 0≤(m₁:ℝ)+1))) hR
  have rowPaid : WeightedJetBound m₁ v S N.row Rrow :=
    ⟨actualCost.1.trans acc,fun k hk x hx => (actualCost.2 k hk x hx).trans acc⟩
  have drift : ‖fderiv ℝ N.row y-fast‖≤tol := by
    rw [deriv,←dist_eq_norm]
    exact (le_max_right (_root_.Dist.dist (field y) old) _).trans «near».le
  have center : ‖fderiv ℝ N.row y‖≤tol+Kfast := by
    calc
      _ = ‖(fderiv ℝ N.row y-fast)+fast‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add drift hfast
  refine ⟨center,rowPaid,?_,?_⟩
  · intro t ht
    have next := native_next_spatial_jet N.row v t J Rrow rowPaid
    exact ⟨(next.2 ht).1,(next.2 ht).2,next.1⟩
  · intro d₀ pos inside η hη positive
    have paid : WeightedJetBound (max 1 J+1) v (Metric.closedBall y d₀) N.row Rrow := by
      rw [max_eq_right positive]
      exact ⟨rowPaid.1,fun k hk x hx => rowPaid.2 k hk x (inside hx).1⟩
    have diff (x:Model) (hx:x∈Metric.closedBall y d₀) :
        DifferentiableAt ℝ (fderiv ℝ N.row) x :=
      ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
        (N.openDomain.mem_nhds (inside hx).2)).differentiableAt (by simp)
    exact native_derivative_row_on_subball N.row y J v d₀ pos Rrow paid diff
      (tol+Kfast) η center hη


include hh rawSmooth in
/-- On the same native chart and the same corrected state, both parts of the
row jet have a single spatial price fixed before the state. A subsequently
specified physical length must fit the actual chart collar and pay the
displayed cost at the state's smoothing width. -/
theorem reached_spatial_row_pair_at_length (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (J : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 J+1
    let P := max L 1
    ∃ Cproj>0,∃ Kfast>0,∃ Kvalue>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : max 1 J+2≤(blocks.block (stage+1)).grade),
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
      ∀ (w₁:Installation.FiniteInstallationFamily.Scale),(w₁:ℝ)≤1 → (w₁:ℝ)≤β → ∀ (y:Model) (d₀:ℝ),0<d₀ → d₀≤(w₁:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),Metric.closedBall y d₀⊆N.domain∩V →
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric m₁ K (field y) →
      ∀ tol:ℝ,
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let H := |αt⁻¹| *P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      let Rrow := (1+((m₁:ℝ)+1)*((tol+Kfast+R)*K))*R
      ∀ η:ℝ,0<η → ∀ t:Installation.FiniteInstallationFamily.Scale,(t:ℝ)≤d₀ → (t:ℝ)≤w₁ →
        (t:ℝ)*(1+Rrow/(w₁:ℝ))≤η*(w₁:ℝ) →
        let Rjoint := tol+max Kvalue Kfast+η
        (∀ x∈Metric.closedBall y (t:ℝ),‖N.row x-N.row y‖≤η ∧
          ‖fderiv ℝ N.row x-fderiv ℝ N.row y‖≤η) ∧
        WeightedJetBound J t (Metric.closedBall y (t:ℝ)) N.row Rjoint ∧
        WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ N.row) Rjoint := by
  intro m₁ P
  obtain ⟨Cproj,cp,Kfast,kp,purchase⟩ := reached_normal_row_first_jet_from_state
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw (max 1 J) L α₀ hα
  obtain ⟨Kvalue,hval,measuredPair⟩ := original_complete_first_pair_price (width:=width)
    (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  refine ⟨Cproj,cp,Kfast,kp,Kvalue,hval,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column w₁ unit fit y d₀ hd₀ dw N
    keep affine value deriv metric K early tol old fast «near» H R Rrow η hη t inside smaller fee Rjoint
  have center : y∈Metric.closedBall y d₀ := Metric.mem_closedBall_self hd₀.le
  have withinNative : Metric.closedBall y d₀⊆V∩e.target := fun x hx=>⟨(keep hx).2,N.inside (keep hx).1⟩
  have actualJet := purchase a centers start small stage state low analytic grade column w₁ unit fit
    (Metric.closedBall y d₀) y center withinNative (Metric.closedBall_subset_closedBall dw)
    N affine value deriv metric K early tol «near»
  have modelBound : ‖old‖≤Kvalue := (measuredPair terminalWidth a (centers i) y (keep center).2).1
  have valueDrift : ‖N.row y-old‖≤tol := by
    rw [value,←dist_eq_norm]
    exact (le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans «near».le
  have valueCenter : ‖N.row y‖≤tol+max Kvalue Kfast := by
    calc
      _ = ‖(N.row y-old)+old‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add valueDrift (modelBound.trans (le_max_left _ _))
  have fastCenter : ‖fderiv ℝ N.row y‖≤tol+max Kvalue Kfast :=
    actualJet.1.trans (add_le_add le_rfl (le_max_right _ _))
  have smooth₀ (x:Model) (hx:x∈Metric.closedBall y d₀) : DifferentiableAt ℝ N.row x :=
    (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (keep hx).1)).differentiableAt (by simp)
  have smooth₁ (x:Model) (hx:x∈Metric.closedBall y d₀) : DifferentiableAt ℝ (fderiv ℝ N.row) x :=
    ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
      (N.openDomain.mem_nhds (keep hx).1)).differentiableAt (by simp)
  exact spatial_row_pair_at_prescribed_scale N.row J w₁ t unit y d₀ hd₀ Rrow actualJet.2.1
    smooth₀ smooth₁ (tol+max Kvalue Kfast) η valueCenter fastCenter hη inside smaller fee

include hh rawSmooth in
/-- Shrink the original admissible material neighborhood at the same center, within any
previously specified signed/Haar buffer. The smoothed row stays close to its nominal value
and all positive weighted spatial derivatives have a common price. -/
theorem reached_normal_row_on_purchased_subball (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 d₁
    ∃ Kvalue>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : m₁+1≤(blocks.block (stage+1)).grade),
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
      ∀ (y:Model),y∈V →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),y∈N.domain → AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric m₁ K (field y) →
      ∀ tol:ℝ,
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (η d₀:ℝ),0<η → 0<d₀ →
      ∃ δloc>0,δloc≤d₀ ∧ δloc≤1 ∧ δloc≤β ∧
        Metric.closedBall y δloc⊆N.domain∩V ∧
        ∀ v:{r:ℝ // 0<r},(v:ℝ)≤δloc →
          (∀ z∈Metric.closedBall y (v:ℝ),‖N.row z-N.row y‖≤η ∧ ‖N.row z-old‖≤η+tol) ∧
          WeightedJetBound d₁ v (Metric.closedBall y (v:ℝ)) N.row (tol+Kvalue+η) := by
  intro m₁
  obtain ⟨Cproj,cp,Kfast,kp,purchase⟩ := reached_normal_row_with_original_fast_price
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw m₁ L α₀ hα
  obtain ⟨Kvalue,kval,measuredPair⟩ := original_complete_first_pair_price (width:=width)
    (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (U:=U) (tensor:=tensor) basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  refine ⟨Kvalue,kval,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns y yV N yN affine value deriv
    metric K early tol old fast «near» η d₀ hη hd₀
  have βpos : 0<β := by
    dsimp only [β]
    have ampl := state.positive
    have size := state.width_pos
    positivity
  let w₁ : Installation.FiniteInstallationFamily.Scale := ⟨min 1 β,lt_min zero_lt_one βpos⟩
  have unit : (w₁:ℝ)≤1 := min_le_left _ _
  have fit : (w₁:ℝ)≤β := min_le_right _ _
  have opV : IsOpen V := Metric.isOpen_ball.preimage
    (continuous_const.add (continuous_const.smul continuous_id))
  obtain ⟨t,ht,ball⟩ := Metric.isOpen_iff.mp (N.openDomain.inter opV) y ⟨yN,yV⟩
  let rad₀ := min (t/2) (min d₀ (w₁:ℝ))
  have pos₀ : 0<rad₀ := lt_min (half_pos ht) (lt_min hd₀ w₁.property)
  have keep : Metric.closedBall y rad₀⊆N.domain∩V :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self ht))).trans ball
  have buffer : Metric.closedBall y rad₀⊆V∩e.target :=
    fun z hz=>⟨(keep hz).2,N.inside (keep hz).1⟩
  have dw : rad₀≤(w₁:ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have grade' : max 1 m₁+1≤(blocks.block (stage+1)).grade := by
    rw [max_eq_right (show 1≤m₁ from le_max_left _ _)]
    exact grade
  have rowPrice := purchase a centers start small stage state low analytic grade' columns w₁ unit fit
    (Metric.closedBall y rad₀) y (Metric.mem_closedBall_self pos₀.le) buffer (Metric.closedBall_subset_closedBall dw)
    N affine value deriv metric K early tol «near»
  have diff (z:Model) (hz:z∈Metric.closedBall y rad₀) : DifferentiableAt ℝ N.row z :=
    (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (keep hz).1)).differentiableAt (by simp)
  have first : ‖N.row y-old‖≤tol := by
    rw [value,←dist_eq_norm]
    exact (le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans «near».le
  have costVal : ‖old‖≤Kvalue := (measuredPair terminalWidth a (centers i) y yV).1
  have center : ‖N.row y‖≤tol+Kvalue := by
    calc
      _ = ‖(N.row y-old)+old‖ := by rw [sub_add_cancel]
      _ ≤ ‖N.row y-old‖+‖old‖ := norm_add_le _ _
      _ ≤ _ := add_le_add first costVal
  have dd : rad₀≤d₀ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨pos,serve⟩ := normal_row_price_on_refined_ball N.row y d₁ w₁ rad₀ pos₀ _ rowPrice
    diff (tol+Kvalue) η center hη
  refine ⟨_,pos,(min_le_left _ _).trans dd,
    (min_le_left _ _).trans (dw.trans unit),(min_le_left _ _).trans (dw.trans fit),
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans keep,?_⟩
  intro v hv
  obtain ⟨cost,all⟩ := serve v hv
  refine ⟨fun z hz=>⟨cost z hz,?_⟩,all⟩
  calc
    ‖N.row z-old‖ = ‖(N.row z-N.row y)+(N.row y-old)‖ := congrArg norm (by abel)
    _ ≤ ‖N.row z-N.row y‖+‖N.row y-old‖ := norm_add_le _ _
    _ ≤ η+tol := add_le_add (cost z hz) first

end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
