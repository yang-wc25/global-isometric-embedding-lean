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

/-- The purchased affine formula defines this same row on the whole chart
target. Its smoothness there follows from immersion of the comparison map. -/
theorem AffineMeasuredShapeChart.row_smooth_of_immersion
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (affine:AffineMeasuredShapeChart tensor F e σ y actual N)
    (smooth:ContDiffOn ℝ ∞ (F ∘ (e.symm:Model→M)) e.target)
    (imm:∀z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm:Model→M)) z)) :
    ContDiffOn ℝ ∞ N.row e.target := by
  let G := F ∘ (e.symm:Model→M)
  let ref := fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  have hs : ContDiffOn ℝ ∞ ref e.target :=
    (smooth_normal_projector G e.open_target smooth imm).clm_comp contDiffOn_const
  have row := smooth_physical_shape_row tensor σ G e.open_target smooth ref hs
    (fun z _ v=>(firstJetNormal (fderiv ℝ G z)).starProjection_apply_mem _)
  obtain ⟨L,eq,_⟩ := affine
  rw [eq]
  exact (contDiffOn_const.add (L.contDiff.comp_contDiffOn
    (contDiffOn_id.sub contDiffOn_const))).clm_comp row


theorem AffineMeasuredShapeChart.frame_smooth_of_immersion
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (affine:AffineMeasuredShapeChart tensor F e σ y actual N)
    (smooth:ContDiffOn ℝ ∞ (F ∘ (e.symm:Model→M)) e.target)
    (imm:∀z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm:Model→M)) z)) :
    ContDiffOn ℝ ∞ N.frame e.target := by
  let G:=F ∘ (e.symm:Model→M)
  let ref:=fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  have base:ContDiffOn ℝ ∞ ref e.target:=
    (smooth_normal_projector G e.open_target smooth imm).clm_comp contDiffOn_const
  obtain ⟨change,_,frame⟩:=affine
  let T:=fun z=>ContinuousLinearMap.id ℝ ObsOut+change (z-y)
  have smoothT:ContDiffOn ℝ ∞ T e.target:=contDiffOn_const.add
    (change.contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const))
  let star:(ObsOut→L[ℝ]ObsOut)≃ₗᵢ[ℝ](ObsOut→L[ℝ]ObsOut):=ContinuousLinearMap.adjoint
  let read:=star.toContinuousLinearEquiv.toContinuousLinearMap
  have adj:ContDiffOn ℝ ∞ (fun z=>(T z).adjoint) e.target:=
    read.contDiff.comp_contDiffOn smoothT
  rw [frame]
  exact base.clm_comp adj

include hh in
/-- Price the row on an observation buffer using the actual polar columns at its center. -/
theorem reached_affine_normal_row_at_source_order (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 d₁
    let P := max L 1
    ∃ Cproj>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage order:ℕ) (state:State) (low:ℝ)
      (source:PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state)
      (grade : m₁+1≤order),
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
      ∀ (v:{r:ℝ // 0<r}), (v:ℝ)≤1 → (m₁≤1 ∨ (v:ℝ)≤β) →
      ∀ (O S:Set Model) (y:Model),IsOpen O → O⊆atlas.observationSet centers terminalWidth i∩e.target →
      y∈V → y∈S → S⊆O → S⊆Metric.closedBall y (v:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric d₁ K (field y) →
      ∀ M₁:ℝ,‖fderiv ℝ field y‖≤M₁ →
      let H := |αt⁻¹| *P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      WeightedJetBound d₁ v S N.row ((1+((d₁:ℝ)+1)*((M₁+R)*K))*R) := by
  intro m₁ P
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  obtain ⟨Cproj,positive,purchase⟩ := AffineMeasuredShapeChart.normalized_weighted_row
    (n:=n) (qFrame:=qFrame) (M:=M) tensor d₁ α₀ P hα hP
  refine ⟨Cproj,positive,?_⟩
  intro a centers start small stage order state low source grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column v unit fit O S y op cover yinner hy inner window
    N affine value deriv metric K early M₁ paid H R
  obtain ⟨first,slope,curve⟩ := normalized_native_shape_budget_at_source_order atlas centers terminalWidth small
    blocks.block g Fout αt L α₀ low stage state order source m₁ grade v unit fit i O
    (fun _ hz=>(cover hz).1)
  let G := Fbar ∘ (e.symm : Model→M)
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  have facts := source.native_source small
  have smooth : ContDiffOn ℝ ∞ G O :=
    (physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)).1.mono (fun _ hz=>(cover hz).2)
  have centered : (fun z => (terminalWidth:ℝ)⁻¹ • G z-off)=f₁ := by
    funext z
    exact (smul_sub (terminalWidth:ℝ)⁻¹ _ _).symm
  have inject : ∀ z∈O,Injective (fderiv ℝ f₁ z) := by
    intro z hz u₁ u₂ eq
    by_contra ne
    have bound := (first z hz).2 (u₁-u₂)
    change α₀*‖u₁-u₂‖≤‖fderiv ℝ f₁ z (u₁-u₂)‖ at bound
    rw [map_sub,eq,sub_self,norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  have purchased := purchase v terminalWidth αt Fbar e off O S op inner smooth
  change ((∀ z∈O, Injective (fderiv ℝ (fun z => (terminalWidth:ℝ)⁻¹ • G z-off) z)) → _) at purchased
  rw [centered] at purchased
  have rows : WeightedJetBound m₁ v S (fderiv ℝ f₁) P :=
    ⟨slope.1,fun k hk z hz => slope.2 k hk z (inner hz)⟩
  let baseAt := (base y).comp (strength₁ y)
  have col (k:Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1:ℝ))‖≤2 :=
    (column k y yinner).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _ => 2) col
  have same : actual y=(GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by
    ext u₁
    rfl
  have cap₁ : ‖actual y‖≤(qFrame:ℝ)*2 := by
    rw [same]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using through.2
  have measuredCost : (v:ℝ)*‖fderiv ℝ field y‖≤M₁ :=
    (mul_le_of_le_one_left (norm_nonneg _) unit).trans paid
  have hH : 0≤H := mul_nonneg (abs_nonneg _) hP
  exact purchased inject (fun z hz => (first z (inner hz)).2) rows H hH
    (fun k hk z hz => curve k hk z (inner hz)) y hy window actual ((qFrame:ℝ)*2) cap₁
    N affine metric K (value.symm ▸ early) field (M₁) deriv measuredCost

include hh in
/-- The same observation estimate using the standard next-grade table. -/
theorem reached_affine_normal_row_on_observation (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 d₁
    let P := max L 1
    ∃ Cproj>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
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
      ∀ (v:{r:ℝ // 0<r}), (v:ℝ)≤1 → (m₁≤1 ∨ (v:ℝ)≤β) →
      ∀ (O S:Set Model) (y:Model),IsOpen O → O⊆atlas.observationSet centers terminalWidth i∩e.target →
      y∈V → y∈S → S⊆O → S⊆Metric.closedBall y (v:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric d₁ K (field y) →
      ∀ M₁:ℝ,‖fderiv ℝ field y‖≤M₁ →
      let H := |αt⁻¹| *P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      WeightedJetBound d₁ v S N.row ((1+((d₁:ℝ)+1)*((M₁+R)*K))*R) := by
  intro m₁ P
  obtain ⟨C,cp,buy⟩ := reached_affine_normal_row_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    d₁ L α₀ hα
  refine ⟨C,cp,?_⟩
  intro a centers start small stage state low analytic grade
  exact buy a centers start small stage _ state low (analytic_correction_order_at_exit analytic) grade

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- Before the feedback state choose one entry cap for both physical bands and every original
room. On the closed ball of any prescribed multiple of the wavelength, the same calibrated row
and its complete first derivative have the paid center price, up to η. -/
theorem reached_affine_row_on_sampled_band (flight : Bool := true) (basis₀ : Basis (Fin n) ℝ Model)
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
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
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
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, B₁⊆atlas.observationSet centers terminalWidth i∩e.target ∧ t≤η ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,kp,priced⟩ := original_complete_first_pair_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  obtain ⟨gap,hgap,geometry⟩ := rooms.native_interpolation_collars
  refine ⟨Kfast,kp,?_⟩
  intro J ord
  obtain ⟨C₁,c₁,lo⟩ := reached_affine_normal_row_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) 1 L α₀ hα
  obtain ⟨C₂,c₂,hi⟩ := reached_affine_normal_row_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) (J+513) L α₀ hα
  intro stage K tol η b eta hb
  let rowPrice := fun (j:ℕ) (p:ℝ) =>
      let V := ∑ i:Fin qFrame,‖materialRowInsertion tensor i‖*
        (2^(max 1 j)*(((qFrame:ℝ)*2)*p)*(|αt⁻¹| *max L 1))
      (1+((j:ℝ)+1)*((tol+Kfast+V)*K))*V
  let kernel := fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
  let M₁ := rowPrice 1 C₁*kernelGainConstant volume kernel J+
    rowPrice (J+513) C₂*kernelTailConstant volume kernel 512
  let fee := 1+|M₁| + |rowPrice (J+513) C₂|
  let α := blockExponent stage/1024
  let gain := physicalFeedbackMargin stage-α-blockExponent stage/512
  have aPos : 0<α := div_pos (blockExponent_pos stage) (by norm_num)
  have gPos : 0<gain := by dsimp only [gain,α,physicalFeedbackMargin]; linarith only [blockExponent_pos stage]
  have hFee : 0≤fee := by dsimp only [fee]; positivity
  let roomFee := min (gap/4) (1/4)
  have roomPos : 0<roomFee := lt_min (by linarith only [hgap]) (by norm_num)
  let entry := min (fixedSourceThreshold 1 α roomFee) (fixedSourceThreshold (b*fee) gain (min η 1))
  refine ⟨entry,lt_min (fixedSourceThreshold_spec (by norm_num : 0≤(1:ℝ)) aPos roomPos).1
    (fixedSourceThreshold_spec (mul_nonneg hb.le hFee) gPos (lt_min eta zero_lt_one)).1,?_⟩
  intro a ha centers start small state low order standard source exp grade smallH i native e β σ Fn Din pair
    Fbar w₀ V w frame f₀ f₁ base strength₁ moved actual field column y inner N affine value
    deriv metric early old fast «near» par x label t B₁
  let u := β*state.amplitude^α
  obtain ⟨bw,bu,uh,ub,rootPos,_rootFits,_,_,power,pay⟩ :=
    native_flight_interpolation_window standard exp par x label.floor
  have th : 0<t := mul_pos hb rootPos
  have qfee₁ : fee*(t/u)≤min η 1 := by
    calc _ = (b*fee)*(Real.sqrt (state.amplitude^x)/u) := by dsimp only [t]; ring
         _ ≤ _ := pay (b*fee) (mul_nonneg hb.le hFee) (min η 1) (lt_min eta zero_lt_one)
           (smallH.trans (min_le_right _ _))
  have oneFee : 1≤fee := by
    dsimp only [fee]
    linarith only [abs_nonneg M₁,abs_nonneg (rowPrice (J+513) C₂)]
  have tu : t≤u := (div_le_one uh).mp <|
    (le_mul_of_one_le_left (div_nonneg th.le uh.le) oneFee).trans
      (qfee₁.trans (min_le_right _ _))
  have single := native_interpolation_buffer_fee (w:=1) state.positive le_rfl (blockExponent_pos stage)
    roomPos (smallH.trans (min_le_left _ _))
  have feas : state.amplitude^α≤roomFee := by simpa only [one_mul] using single
  have smallRatio : state.amplitude^α≤1/4 := feas.trans (min_le_right _ _)
  have smallRun : 4*u≤β := by
    have h := mul_le_mul_of_nonneg_left smallRatio bw.le
    dsimp only [u]
    linarith only [h]
  have shifted : u≤gap/4 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le α) bu).trans
      (feas.trans (min_le_left _ _))
  have reach : 4*u≤gap := by linarith only [shifted]
  obtain ⟨_,_,roomOK,collar⟩ := geometry a ha centers terminalWidth small
  let O := Metric.ball y (4*u)
  have target : O⊆atlas.observationSet centers terminalWidth i∩e.target :=
    fun _ hz=>roomOK (collar (4*u) reach y inner (Metric.ball_subset_closedBall hz))
  have hy : y∈O := Metric.mem_ball_self (by linarith only [uh])
  have window : O⊆Metric.closedBall y β := fun _ hz => Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hz).le.trans smallRun)
  have wunit : O⊆Metric.closedBall y 1 := window.trans (Metric.closedBall_subset_closedBall bu)
  have fastCost : ‖fast‖≤Kfast := (priced terminalWidth a (centers i) y inner).2
  have dnear : ‖fderiv ℝ field y-fast‖≤tol := by
    rw [←dist_eq_norm]
    exact (le_max_right (_root_.Dist.dist (field y) old) _).trans «near».le
  have cost : ‖fderiv ℝ field y‖≤tol+Kfast := by
    calc _ = ‖(fderiv ℝ field y-fast)+fast‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
         _ ≤ _ := add_le_add dnear fastCost
  have early₁ : FullMetricRowJetPrice metric 1 K (field y) :=
    ⟨early.1,early.2.1,early.2.2.1,fun j hj => early.2.2.2 j (by omega)⟩
  have lower : WeightedJetBound 1 ⟨1,zero_lt_one⟩ O N.row (rowPrice 1 C₁) :=
    lo a centers start small stage order state low source (by omega) column ⟨1,zero_lt_one⟩ le_rfl
      (Or.inl le_rfl) O O y Metric.isOpen_ball target inner hy (by rfl) wunit N affine
      value deriv metric K early₁ (tol+Kfast) cost
  have upper : WeightedJetBound (J+513) ⟨β,bw⟩ O N.row (rowPrice (J+513) C₂) :=
    hi a centers start small stage order state low source (by omega) column ⟨β,bw⟩ bu (Or.inr le_rfl)
      O O y Metric.isOpen_ball target inner hy (by rfl) window N affine value deriv metric K
      early (tol+Kfast) cost
  have tables := source.native_source small
  obtain ⟨hsF,injF⟩ := physical_chart_immersion Fbar tables.1 tables.2.1 e (native.maximal i)
  have sm : ContDiffOn ℝ ∞ N.row O :=
    (AffineMeasuredShapeChart.row_smooth_of_immersion tensor Fbar e σ y actual N affine hsF injF).mono
      (fun _ hz=>(target hz).2)
  have val (z:Model) (hz:z∈O) : ‖fderiv ℝ N.row z‖≤rowPrice 1 C₁ := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using lower.2 1 le_rfl z hz
  have qfee := qfee₁.trans (min_le_left _ _)
  have denom₁ : 1+M₁≤fee := by
    dsimp only [fee]
    linarith only [le_abs_self M₁,abs_nonneg (rowPrice (J+513) C₂)]
  have fine : (1+M₁)*(t/u)≤η :=
    (mul_le_mul_of_nonneg_right denom₁ (div_nonneg th.le uh.le)).trans qfee
  let R := rowPrice (J+513) C₂
  have oldFee : ‖old‖≤Kfast := (priced terminalWidth a (centers i) y inner).1
  have atY : ‖N.row y‖≤tol+Kfast := by
    rw [value]
    have d : ‖field y-old‖≤tol := by
      rw [←dist_eq_norm]
      exact (le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans «near».le
    calc _ = ‖(field y-old)+old‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
         _ ≤ _ := add_le_add d oldFee
  have inO : Metric.closedBall y u⊆O := fun z hz=>show _root_.Dist.dist z y<4*u from
    lt_of_le_of_lt hz (by linarith only [uh])
  have paidRow : WeightedJetBound (max 1 J) ⟨β,bw⟩ (Metric.closedBall y u) N.row R :=
    ⟨upper.1,fun j hj z hz=>upper.2 j (by omega) z (inO hz)⟩
  have dF := fun z (hz:z∈Metric.closedBall y u)=>
    (sm.contDiffAt (Metric.isOpen_ball.mem_nhds (inO hz))).differentiableAt (by simp)
  have rr := normal_row_price_on_refined_ball N.row y J ⟨β,bw⟩ u uh R paidRow dF
    (tol+Kfast) η atY eta
  have ok : 1+R≤fee := by
    dsimp only [fee,R]
    linarith only [abs_nonneg M₁,le_abs_self (rowPrice (J+513) C₂)]
  have smallRow : (1+R)*(t/β)≤η :=
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left th.le uh ub)
      (by linarith only [upper.1] : 0≤1+R)).trans
      (mul_le_mul_of_nonneg_right ok (div_nonneg th.le uh.le))).trans qfee
  have smallMul : t*(1+R)≤η*β := (div_le_iff₀ bw).mp (by
    calc t*(1+R)/β=(1+R)*(t/β) := by ring
         _ ≤ η := smallRow)
  have rowResult := rr.2 ⟨t,th⟩ (le_min tu (le_min (tu.trans ub)
    ((le_div_iff₀ (by linarith only [upper.1] : 0<1+R)).mpr smallMul)))
  have unitScale:u≤1:=ub.trans bu
  have tSmall:t≤η:=by
    calc t=(t/u)*u:=by field_simp [ne_of_gt uh]
         _≤t/u:=mul_le_of_le_one_right (div_nonneg th.le uh.le) unitScale
         _≤fee*(t/u):=le_mul_of_one_le_left (div_nonneg th.le uh.le) oneFee
         _≤η:=qfee
  refine ⟨th,(Metric.closedBall_subset_closedBall tu).trans (inO.trans target),tSmall,rowResult.2,rowResult.1,?_⟩
  exact normal_derivative_on_feedback_ball N.row y J ord ⟨β,bw⟩ ⟨u,uh⟩ ⟨t,th⟩ tu power
    (rowPrice 1 C₁) (tol+Kfast) (rowPrice (J+513) C₂) η eta sm val lower.1
    (deriv.symm ▸ cost) upper fine

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_affine_row_on_feedback_lengths_at_source_order_with_chart (basis₀ : Basis (Fin n) ℝ Model)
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
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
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
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, B₁⊆atlas.observationSet centers terminalWidth i∩e.target ∧ t≤η ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  exact reached_affine_row_on_sampled_band (flight:=false) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_affine_row_on_feedback_lengths_at_source_order (basis₀ : Basis (Fin n) ℝ Model)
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
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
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
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,hK,all⟩ := reached_affine_row_on_feedback_lengths_at_source_order_with_chart
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,hK,?_⟩
  intro J ord stage K tol η b hη hb
  obtain ⟨entry,he,go⟩ := all J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low order standard source exp grade cutoff i native e β σ Fn Din
    pair Fbar w₀ V w frame f₀ f₁ base strength₁ moved actual field column y hy N affine value
    deriv metric early old fast «near» par x label t B₁
  obtain ⟨ht,_,_,cost⟩ := go a ha centers start small state low order standard source exp grade
    cutoff column y hy N affine value deriv metric early «near» par x label
  exact ⟨ht,cost⟩

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- The standard analytic receipt gives the same estimates within its next grade. -/
theorem reached_affine_row_on_feedback_lengths_with_chart (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (J:ℕ) (ord:1≤J) (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤(blocks.block (stage+1)).grade → state.amplitude≤entry →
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
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, B₁⊆atlas.observationSet centers terminalWidth i∩e.target ∧ t≤η ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,hK,all⟩ := reached_affine_row_on_feedback_lengths_at_source_order_with_chart (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
    L α₀ hα
  refine ⟨Kfast,hK,?_⟩
  intro stage K tol η b hη hb
  obtain ⟨entry,he,atState⟩ := all J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard analytic exp grade
  exact atState a ha centers start small state low _ standard (analytic_correction_order_at_exit analytic)
    exp grade

include hh rawSmooth in
/-- The standard analytic receipt gives the same estimates within its next grade. -/
theorem reached_affine_row_on_feedback_lengths (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (J:ℕ) (ord:1≤J) (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤(blocks.block (stage+1)).grade → state.amplitude≤entry →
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
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,hK,all⟩ := reached_affine_row_on_feedback_lengths_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
    L α₀ hα
  refine ⟨Kfast,hK,?_⟩
  intro stage K tol η b hη hb
  obtain ⟨entry,he,atState⟩ := all J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard analytic exp grade
  exact atState a ha centers start small state low _ standard (analytic_correction_order_at_exit analytic)
    exp grade

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- At the requested MTJ order, the third-band order surplus pays every finite moment derivative. -/
theorem reached_affine_mtj_row_on_feedback_lengths_with_chart (basis₀ : Basis (Fin n) ℝ Model)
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
    ∃ Kfast>0,∀ (stage m:ℕ) (K tol η b:ℝ),0<η → 0<b →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m returns (0:Fin 2).castSucc+3
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m returns) state →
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
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, B₁⊆atlas.observationSet centers terminalWidth i∩e.target ∧ t≤η ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,pos,purchase⟩ := reached_affine_row_on_feedback_lengths_at_source_order_with_chart (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,pos,?_⟩
  intro stage m K tol η b hη hb returns J
  obtain ⟨ord,paid⟩ := native_quartic_moment_orders n stage m
  obtain ⟨entry,he,all⟩ := purchase J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard source exp
  exact all a ha centers start small state low (quarticFeedbackOrder m returns)
    standard source exp paid

include hh rawSmooth in
/-- At the requested MTJ order, the third-band order surplus pays every finite moment derivative. -/
theorem reached_affine_mtj_row_on_feedback_lengths (basis₀ : Basis (Fin n) ℝ Model)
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
    ∃ Kfast>0,∀ (stage m:ℕ) (K tol η b:ℝ),0<η → 0<b →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m returns (0:Fin 2).castSucc+3
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m returns) state →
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
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,pos,purchase⟩ := reached_affine_row_on_feedback_lengths_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,pos,?_⟩
  intro stage m K tol η b hη hb returns J
  obtain ⟨ord,paid⟩ := native_quartic_moment_orders n stage m
  obtain ⟨entry,he,all⟩ := purchase J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard source exp
  exact all a ha centers start small state low (quarticFeedbackOrder m returns)
    standard source exp paid

/-- The norm of the first derivative of the normal projection is priced
solely from the normalized immersion margin and the two low jet bounds. -/
noncomputable def firstMaterialProjectionPrice (n₁ p₁:ℕ) (L α₀:ℝ) (hα:0<α₀) : ℝ :=
  (exists_weighted_frozen_projection_price n₁ p₁ 1 α₀ (max L 1) hα
    (zero_le_one.trans (le_max_right _ _))).choose

theorem firstMaterialProjectionPrice_pos (n₁ p₁:ℕ) (L α₀:ℝ) (hα:0<α₀) :
    0<firstMaterialProjectionPrice n₁ p₁ L α₀ hα :=
  (exists_weighted_frozen_projection_price n₁ p₁ 1 α₀ (max L 1) hα
    (zero_le_one.trans (le_max_right _ _))).choose_spec.1

/-- The two low shape derivatives on the original smoothed state price the
motion of its complete normal projection before the held strength. The
projection is unchanged by the terminal chart's scalar normalization. -/
theorem reached_normal_projection_price (L α₀:ℝ) (hα:0<α₀) :
    let Cproj:=firstMaterialProjectionPrice n (criticalDim n) L α₀ hα
    ∀ (centers:«ι»→Model) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ),
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
      let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let β:=state.width*state.amplitude^(blocks.block stage).ε
      let σ:=(terminalWidth:ℝ)*αt
      let Fn:=installedPosition Fout state.position σ
      let Din:=originalTransferDemand g Fn σ state.amplitude
      let pair:=smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar:=installedPosition Fout pair.1 σ
      ∀ i:«ι»,let e:=native.chart i
        let G:=Fbar ∘ (e.symm:Model→M)
        let proj:=fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection
        ∀ O:Set Model,IsOpen O → O⊆atlas.observationSet centers terminalWidth i∩e.target →
        ∀ y d,0≤d → Metric.closedBall y d⊆O →
          ∀ z∈Metric.closedBall y d,‖proj z-proj y‖≤Cproj*d := by
  let B₀:=max L 1
  have hB:0≤B₀:=zero_le_one.trans (le_max_right _ _)
  intro Cproj
  have purchased:=(exists_weighted_frozen_projection_price n (criticalDim n) 1 α₀ B₀ hα hB).choose_spec
  have hC:0<Cproj:=purchased.1
  have pay:=purchased.2
  intro centers small stage state low analytic native β σ Fn Din pair Fbar i e G proj O opened inside
    y d hd stay
  let f₁:=nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
  let off:=(terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  have centered (z:Model):f₁ z=(terminalWidth:ℝ)⁻¹ • G z-off:=smul_sub (terminalWidth:ℝ)⁻¹ _ _
  have facts:=analytic.native_tables small
  have smooth:ContDiffOn ℝ ∞ G O:=
    (physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)).1.mono (fun _ hz=>(inside hz).2)
  have sf:ContDiffOn ℝ ∞ f₁ O:=by
    have eq:f₁=(fun z=>(terminalWidth:ℝ)⁻¹ • G z-off):=funext centered
    rw [eq]
    exact (smooth.const_smul _).sub contDiffOn_const
  have lower (z:Model) (hz:z∈O) (u:Model):α₀*‖u‖≤‖fderiv ℝ f₁ z u‖:=
    ((facts.2.2 i z (inside hz).1).1).2 u
  have inject (z:Model) (hz:z∈O):Injective (fderiv ℝ f₁ z):=by
    intro u v eq
    by_contra ne
    have bound:=lower z hz (u-v)
    rw [map_sub,eq,sub_self,norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  let one:Installation.FiniteInstallationFamily.Scale:=⟨1,zero_lt_one⟩
  have slopes:WeightedJetBound 1 one O (fderiv ℝ f₁) B₀:=by
    refine ⟨hB,?_⟩
    intro k hk z hz
    have bound:=((facts.2.2 i z (inside hz).1).2.1 k (by omega)).trans (le_max_left L 1)
    simpa only [one,one_pow,one_mul,B₀] using bound
  let fn:=fun z=>(firstJetNormal (fderiv ℝ f₁ z)).starProjection
  have paid:=pay one O O opened Subset.rfl f₁ sf inject lower slopes
  have smFn:ContDiffOn ℝ ∞ fn O:=smooth_normal_projector f₁ opened sf inject
  have agree:EqOn fn proj O:=by
    intro z hz
    have hdG:=((smooth.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have dEq:fderiv ℝ f₁ z=(terminalWidth:ℝ)⁻¹ • fderiv ℝ G z:=by
      rw [show f₁=(fun z=>(terminalWidth:ℝ)⁻¹ • G z-off) from funext centered]
      exact ((hdG.const_smul _).sub_const off).fderiv
    have same:firstJetNormal (fderiv ℝ f₁ z)=firstJetNormal (fderiv ℝ G z):=by
      unfold firstJetNormal
      congr 1
      rw [dEq]
      ext v
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨(terminalWidth:ℝ)⁻¹ • u,map_smul _ _ _⟩
      · rintro ⟨u,rfl⟩
        refine ⟨(terminalWidth:ℝ) • u,?_⟩
        change (terminalWidth:ℝ)⁻¹ • fderiv ℝ G z ((terminalWidth:ℝ) • u)=_
        rw [_root_.map_smul,smul_smul,inv_mul_cancel₀ terminalWidth.property.ne',one_smul]
    change (firstJetNormal (fderiv ℝ f₁ z)).starProjection=(firstJetNormal (fderiv ℝ G z)).starProjection
    rw [same]
  have fee (z:Model) (hz:z∈Metric.closedBall y d):‖fderiv ℝ fn z‖≤Cproj:=by
    simpa only [fn,one,one_pow,one_mul,norm_iteratedFDeriv_one] using paid.2.2 1 le_rfl z (stay hz)
  have base:y∈Metric.closedBall y d:=Metric.mem_closedBall_self hd
  intro z hz
  rw [←agree (stay hz),←agree (stay base)]
  have bound:=(convex_closedBall y d).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht=>(smFn.contDiffAt (opened.mem_nhds (stay ht))).differentiableAt (by simp))
    fee base hz
  exact bound.trans (mul_le_mul_of_nonneg_left (by simpa only [←dist_eq_norm] using
    (show _root_.Dist.dist z y≤d from hz)) hC.le)

/-- Fix the first-band budget for the relative frame estimate before any
held value or terminal width. -/
noncomputable def firstRelativeFrameEntry (n₁ p₁:ℕ) (L α₀ Λ b:ℝ)
    (hα:0<α₀) (hb:0<b) : ℝ :=
  (feedback_flight_radius_cap 0 (2*b) (max (firstMaterialProjectionPrice n₁ p₁ L α₀ hα) Λ)
    1 ((1:ℝ)/2) (mul_pos (by norm_num) hb)
    ((firstMaterialProjectionPrice_pos n₁ p₁ L α₀ hα).le.trans (le_max_left _ _))
    zero_lt_one (by norm_num)).choose

theorem firstRelativeFrameEntry_spec (n₁ p₁:ℕ) (L α₀ Λ b:ℝ) (hα:0<α₀) (hb:0<b) :
    let Q:=firstMaterialProjectionPrice n₁ p₁ L α₀ hα
    let entry:=firstRelativeFrameEntry n₁ p₁ L α₀ Λ b hα hb
    0<entry ∧ ∀ h z:ℝ,0<h → h≤1 → h≤entry →
      blockExponent 0-blockExponent 0/256≤z →
      let d:=2*(b*Real.sqrt (h^z))
      0<d ∧ Q*d≤(1:ℝ)/2 ∧ Λ*d≤(1:ℝ)/2 := by
  intro Q entry
  have buy:=(feedback_flight_radius_cap 0 (2*b) (max Q Λ) 1 ((1:ℝ)/2)
    (mul_pos (by norm_num) hb)
    ((firstMaterialProjectionPrice_pos n₁ p₁ L α₀ hα).le.trans (le_max_left _ _))
    zero_lt_one (by norm_num)).choose_spec
  refine ⟨buy.1,?_⟩
  intro h z hp hu used floor d
  obtain ⟨positive,_,_,paid⟩:=buy.2 hp hu used floor
  have eq:(2*b)*Real.sqrt (h^z)=d:=by dsimp only [d];ring
  rw [eq] at positive paid
  exact ⟨positive,(mul_le_mul_of_nonneg_right (le_max_left _ _) positive.le).trans paid,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) positive.le).trans paid⟩

/-- Apply the first-band threshold to the same smoothed map, its original
chart and its calibrated frame on the full flight ball. -/
theorem reached_relative_frame_on_flight (L α₀ Λ b:ℝ) (hα:0<α₀) (hb:0<b)
    (centers:«ι»→Model) (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ)
    (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low 0 state)
    (budget:state.amplitude≤firstRelativeFrameEntry n (criticalDim n) L α₀ Λ b hα hb)
    (z₀:ℝ) (band:blockExponent 0-blockExponent 0/256≤z₀) :
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let σ:=(terminalWidth:ℝ)*αt
    let Fn:=installedPosition Fout state.position σ
    let Din:=originalTransferDemand g Fn σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart
      native.cutoff state.position Din
    let Fbar:=installedPosition Fout pair.1 σ
    let d:=2*(b*Real.sqrt (state.amplitude^z₀))
    ∀ i:«ι»,let e:=native.chart i
      let G:=Fbar ∘ (e.symm:Model→M)
      let proj:=fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection
      ∀ O:Set Model,IsOpen O → O⊆atlas.observationSet centers terminalWidth i∩e.target →
      ∀ y:Model,Metric.closedBall y d⊆O →
      ∀ (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame Fbar e σ),
      ∀ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖l‖≤Λ →
      N.frame=(fun z=>((proj z).comp (actual y)).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint) →
      N.frame y=actual y → ∀ H:ℝ,0<H →
      (∀ u:ObsOut,H⁻¹*‖u‖≤‖N.frame y u‖) →
      ∀ z∈Metric.closedBall y d,∀ u:ObsOut,(4*H)⁻¹*‖u‖≤‖N.frame z u‖ := by
  intro native β σ Fn Din pair Fbar d i e G proj O opened inside y stay actual N l slope shape same H hH atY
  obtain ⟨positive,ps,ls⟩:=(firstRelativeFrameEntry_spec n (criticalDim n) L α₀ Λ b hα hb).2
    state.amplitude z₀ state.positive state.small.le budget band
  have change:=reached_normal_projection_price (atlas:=atlas) (blocks:=blocks) (terminalWidth:=terminalWidth)
    (width:=width) (pulseWidth:=pulseWidth) (place:=place) (doors:=doors) (core:=core) (copies:=copies)
    (rawSmooth:=rawSmooth) L α₀ hα centers small 0 state low analytic i O opened inside y d positive.le stay
  exact relative_frame_gain_on_ball Fbar e σ y actual N l _ Λ d H positive.le hH same slope atY
    shape change ps ls

end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
