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

section MeasuredNormalMean

open CriticalEmbedding.Endpoint

open scoped ComplexOrder MatrixOrder in
/-- The second physical phase matrix contains only first shape derivatives.
Its Hermitian Gram excludes a zero derivative at an actual sampled node. -/
theorem OriginalMeasuredSignedNode.differentiableAt
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (field : Model→Fibre→L[ℝ] ObsOut) (y : Model) (v : Fibre) (sg r : ℝ)
    (node : OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg r) :
    DifferentiableAt ℝ field y := by
  obtain ⟨a,right,left,H,_,_,_,_,gram,_,_⟩ := node
  by_contra hd
  have dz := fderiv_zero_of_not_differentiableAt hd
  let tab (i : Fin 2) := (fullShapeJetTable tensor metric coords
    (field y,fderiv ℝ field y) a (right i) left).2
  have zero (i : Fin 2) : tab i = 0 := by
    funext l k
    change metricRowCoefficient metric (field y) (mixedStressCovector tensor a (right i))
      (fderiv ℝ field y (coords l) (left k))=0
    simp only [dz,ContinuousLinearMap.zero_apply,map_zero]
  let T := nativePhysicalPair tensor metric coords (field y) (fderiv ℝ field y) a right left
  have second : T.2=0 := by
    change columnsOfRealImag (Fintype.linearCombination ℝ tab (Pi.single 0 1))
      (Fintype.linearCombination ℝ tab (Pi.single 1 1))=0
    simp only [Fintype.linearCombination_apply_single,one_smul,zero] <;> rfl
  change (phaseRowGram T.1 T.2).PosDef at gram
  have eq : phaseRowGram T.1 T.2=0 := by rw [second]; simp [phaseRowGram]
  rw [eq] at gram
  exact (lt_irrefl (0 : ℂ)) (gram.diag_pos (i:=(0 : Fin 2)))

private theorem mean_first_order_extension {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X→Y) (y : X) (reg : DifferentiableAt ℝ f y) :
    let jet := fun z : X => f y + fderiv ℝ f y (z-y)
    ContDiff ℝ ∞ jet ∧ jet y = f y ∧ HasFDerivAt jet (fderiv ℝ f y) y := by
  intro jet
  have diff : HasFDerivAt (fun z : X => z-y) (ContinuousLinearMap.id ℝ X) y := (hasFDerivAt_id y).sub_const y
  have derivative := (fderiv ℝ f y).hasFDerivAt.comp y diff
  refine ⟨contDiff_const.add ((fderiv ℝ f y).contDiff.comp (contDiff_id.sub contDiff_const)),?_,?_⟩
  · simp only [jet,sub_self,map_zero,add_zero]
  · simpa only [jet,Function.comp_def,ContinuousLinearMap.comp_id] using derivative.const_add (f y)

/-- Choose a smooth output change with the value and full first derivative of
the measured rows. All factors are computed from the given physical row at
the same point, including its variation transverse to the kernel. -/
theorem smooth_measured_row_calibration_affine {X E₀ Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (metric : E₀≃L[ℝ] StrongDual ℝ E₀) (positive : ∀ q:E₀,q≠0→0<metric q q)
    (ref measured : X→E₀→L[ℝ] Y) (y : X)
    (smooth : ContDiffAt ℝ ∞ ref y) (onto : Surjective (ref y))
    (reg : DifferentiableAt ℝ measured y) (base : ref y=measured y)
    (kernel : ∀ᶠ z in 𝓝 y,(ref z).ker≤(measured z).ker) :
    ∃ change : X→Y→L[ℝ] Y,ContDiff ℝ ∞ change ∧ change y=ContinuousLinearMap.id ℝ Y ∧
      (change y).comp (ref y)=measured y ∧
      fderiv ℝ (fun z => (change z).comp (ref z)) y=fderiv ℝ measured y ∧
      ∃ L : X→L[ℝ](Y→L[ℝ]Y),change=fun z=>ContinuousLinearMap.id ℝ Y+L (z-y) := by
  let R (z : X) := metricRowRightInverse metric (ref z)
  let T (z : X) := (measured z).comp (R z)
  have hs := (metricRowRightInverse_smooth metric positive (ref y) onto).comp y smooth
  have hR : DifferentiableAt ℝ R y := hs.differentiableAt (by simp)
  have hT : DifferentiableAt ℝ T y := reg.clm_comp hR
  have surj : ∀ᶠ z in 𝓝 y,Surjective (ref z) :=
    smooth.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have eq : (fun z => (T z).comp (ref z)) =ᶠ[𝓝 y] measured := by
    filter_upwards [surj,kernel] with z h k
    have right := metricRowRightInverse_rightInverse metric positive (ref z) h
    apply ContinuousLinearMap.ext
    intro q
    have mem : q-R z (ref z q)∈(ref z).ker := by
      change ref z (q-R z (ref z q))=0
      rw [map_sub,right,sub_self]
    have zero := k mem
    change measured z (q-R z (ref z q))=0 at zero
    exact (sub_eq_zero.mp ((map_sub (measured z) q _).symm.trans zero)).symm
  let change (z : X) := T y+fderiv ℝ T y (z-y)
  obtain ⟨hc,hval,hd⟩ := mean_first_order_extension T y hT
  have same : T y=ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro w
    change measured y (R y w)=w
    rw [←base]
    exact metricRowRightInverse_rightInverse metric positive (ref y) onto w
  have href := (smooth.differentiableAt (by simp)).hasFDerivAt
  have hd₁ := hd.clm_comp href
  have hd₂ := hT.hasFDerivAt.clm_comp href
  refine ⟨change,hc,hval.trans same,?_,?_,fderiv ℝ T y,?_⟩
  · exact (congrArg (fun h : Y→L[ℝ] Y => h.comp (ref y)) hval).trans eq.eq_of_nhds
  · calc
      fderiv ℝ (fun z => (change z).comp (ref z)) y
          = fderiv ℝ (fun z => (T z).comp (ref z)) y := by
            rw [hd₁.fderiv,hd₂.fderiv,hval]
      _ = fderiv ℝ measured y := eq.fderiv_eq

  · funext z
    change T y+fderiv ℝ T y (z-y)=_
    rw [same]

theorem smooth_measured_row_calibration {X E₀ Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (metric : E₀≃L[ℝ] StrongDual ℝ E₀) (positive : ∀ q:E₀,q≠0→0<metric q q)
    (ref measured : X→E₀→L[ℝ] Y) (y : X)
    (smooth : ContDiffAt ℝ ∞ ref y) (onto : Surjective (ref y))
    (reg : DifferentiableAt ℝ measured y) (base : ref y=measured y)
    (kernel : ∀ᶠ z in 𝓝 y,(ref z).ker≤(measured z).ker) :
    ∃ change : X→Y→L[ℝ] Y,ContDiff ℝ ∞ change ∧ change y=ContinuousLinearMap.id ℝ Y ∧
      (change y).comp (ref y)=measured y ∧
      fderiv ℝ (fun z => (change z).comp (ref z)) y=fderiv ℝ measured y := by
  obtain ⟨change,sm,self,base',jets,_⟩ := smooth_measured_row_calibration_affine metric positive
    ref measured y smooth onto reg base kernel
  exact ⟨change,sm,self,base',jets⟩

private theorem products_determine_row {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : Fibre→L[ℝ] W) (equal : ∀ s t : Model,
      A (tensor.symm (symmetricSquareProduct Model s t))=B (tensor.symm (symmetricSquareProduct Model s t))) : A=B := by
  let a := A.toLinearMap.comp tensor.symm.toLinearMap
  let b := B.toLinearMap.comp tensor.symm.toLinearMap
  have eq : a.comp (symmetricSquareQuotient Model)=b.comp (symmetricSquareQuotient Model) :=
    TensorProduct.ext' equal
  have desc : a=b := by
    apply LinearMap.ext
    intro t
    induction t using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun eq t
  apply ContinuousLinearMap.ext
  intro t
  have at_t := DFunLike.congr_fun desc (tensor t)
  change A (tensor.symm (tensor t))=B (tensor.symm (tensor t)) at at_t
  simpa only [tensor.symm_apply_apply] using at_t

private theorem shape_frame_injective (F : Model→Target) (σ : ℝ)
    (frame : Model→ObsOut→L[ℝ] Target) (row : Model→Fibre→L[ℝ] ObsOut) (z : Model)
    (shape : PhysicalRowReading tensor σ F frame (fun _=>ContinuousLinearMap.id ℝ ObsOut) row z)
    (onto : Surjective (row z)) : Injective (frame z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let l := InnerProductSpace.toDual ℝ ObsOut v
  have annihilates : l.comp (row z)=0 := by
    apply products_determine_row tensor
    intro a b
    change inner ℝ v (row z (tensor.symm (symmetricSquareProduct Model a b)))=0
    rw [shape,ContinuousLinearMap.comp_id,real_inner_smul_right,(frame z).adjoint_inner_right,hv,inner_zero_left,mul_zero]
  obtain ⟨t,ht⟩ := onto v
  have zt := congrArg (fun m : Fibre→L[ℝ] ℝ => m t) annihilates
  change inner ℝ v (row z t)=0 at zt
  rw [ht] at zt
  exact (inner_self_eq_zero (𝕜:=ℝ)).mp zt

private theorem shape_frame_kernel (F : Model→Target) (σ : ℝ)
    (ref actual : Model→ObsOut→L[ℝ] Target) (row src : Model→Fibre→L[ℝ] ObsOut) (z : Model)
    (href : PhysicalRowReading tensor σ F ref (fun _=>ContinuousLinearMap.id ℝ ObsOut) row z)
    (hsrc : PhysicalRowReading tensor σ F actual (fun _=>ContinuousLinearMap.id ℝ ObsOut) src z)
    (spans : ∀ v : ObsOut,actual z v∈(ref z).range) : (row z).ker≤(src z).ker := by
  intro t ht
  change row z t=0 at ht
  change src z t=0
  apply ext_inner_left ℝ
  intro v
  obtain ⟨u,hu⟩ := spans v
  let l := InnerProductSpace.toDual ℝ ObsOut v
  let k := InnerProductSpace.toDual ℝ ObsOut u
  have eq : l.comp (src z)=k.comp (row z) := by
    apply products_determine_row tensor
    intro a b
    change inner ℝ v (src z (tensor.symm (symmetricSquareProduct Model a b)))=
      inner ℝ u (row z (tensor.symm (symmetricSquareProduct Model a b)))
    rw [hsrc,href,ContinuousLinearMap.comp_id,ContinuousLinearMap.comp_id,
      real_inner_smul_right,real_inner_smul_right,(actual z).adjoint_inner_right,
      (ref z).adjoint_inner_right,hu]
  have read := congrArg (fun A : Fibre→L[ℝ] ℝ => A t) eq
  change inner ℝ v (src z t)=inner ℝ u (row z t) at read
  simpa only [ht,inner_zero_right] using read

theorem smooth_normal_projector (F : Model→Target) {O : Set Model}
    (opened : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (imm : ∀ z∈O,Injective (fderiv ℝ F z)) :
    ContDiffOn ℝ ∞ (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection) O := by
  let A (z : Model) := fderiv ℝ F z
  let B (z : Model) := (A z).adjoint
  let met := (InnerProductSpace.toDual ℝ Target).toContinuousLinearEquiv
  have read (v w : Target) : met v w=inner ℝ v w := rfl
  have positive (v : Target) (nz : v≠0) : 0<met v v := real_inner_self_pos.mpr nz
  have onto (z : Model) (hz : z∈O) : Surjective (B z) := by
    apply LinearMap.range_eq_top.mp
    have ker : (A z).toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr (imm z hz)
    have eq := (A z).toLinearMap.orthogonal_ker
    rw [ker,Submodule.bot_orthogonal_eq_top] at eq
    exact eq.symm
  let adj : (Model→L[ℝ] Target)≃ₗᵢ[ℝ](Target→L[ℝ] Model) := ContinuousLinearMap.adjoint
  have hB : ContDiffOn ℝ ∞ B O := adj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen opened (m:=∞) (by simp))
  have h := contDiffOn_metricKernelProjection (fun _ : Model => met) B
    contDiffOn_const hB (fun _ _ => positive) onto
  exact h.congr fun z hz => by
    change (A z).rangeᗮ.starProjection=metricKernelProjection met (B z)
    rw [(A z).orthogonal_range,metricKernelProjection_eq_starProjection met read _ (onto z hz)]

theorem smooth_physical_shape_row (σ : ℝ) (F : Model→Target) {O : Set Model}
    (opened : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (frame : Model→ObsOut→L[ℝ] Target)
    (hframe : ContDiffOn ℝ ∞ frame O) (normal : ∀ z∈O,∀ v,frame z v∈firstJetNormal (fderiv ℝ F z)) :
    ContDiffOn ℝ ∞ (physicalMaterialShapeRow tensor σ F frame (fun _=>ContinuousLinearMap.id ℝ ObsOut)) O := by
  apply physicalMaterialShapeRow_smooth
  intro i
  apply contDiffOn_infty.mpr
  intro m
  let U := fun z => frame z (EuclideanSpace.single i (1:ℝ))
  have hU : ContDiffOn ℝ ∞ U O := hframe.clm_apply contDiffOn_const
  exact contDiffOn_normalizedNormalShapeRow σ F U opened m (hF.of_le (by simp))
    (hU.of_le (by simp)) (fun z hz => normal z hz _)



/-- Both identities are equalities of functions on the full coordinate model.
The reference frame is projected from the actual center frame, and the
same affine change is used for the row and for the adjoint frame. -/
def AffineMeasuredShapeChart (component : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (F : M→Target) (e : OpenPartialHomeomorph M Model) (σ : ℝ) (y : Model)
    (actual : Model→ObsOut→L[ℝ] Target) (D₁ : NormalMeanChart Fibre qFrame F e σ) : Prop :=
  let f := F ∘ (e.symm : Model→M)
  let ref := fun z=>(firstJetNormal (fderiv ℝ f z)).starProjection.comp (actual y)
  let row := physicalMaterialShapeRow component σ f ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
  ∃ L : Model→L[ℝ](ObsOut→L[ℝ] ObsOut),
    D₁.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+L (z-y)).comp (row z)) ∧
    D₁.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+L (z-y)).adjoint)


/-- Compare the projection on the material frame's own image and the
affine output change separately. The spatial smallness does not involve
the smallest singular value of the initial frame. -/
theorem projected_frame_relative_floor {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U:X→L[ℝ]Y) (P₀ P₁:Y→L[ℝ]Y) (L:X→L[ℝ]X) (gain:ℝ) (positive:0≤gain)
    (atCenter:∀ u,P₀ (U u)=U u) (floor:∀ u,gain*‖u‖≤‖U u‖)
    (projector:‖P₁-P₀‖≤(1:ℝ)/2) (slope:‖L‖≤(1:ℝ)/2) :
    ∀ u:X,(gain/4)*‖u‖≤‖P₁ (U ((ContinuousLinearMap.id ℝ X+L).adjoint u))‖ := by
  intro u
  let T:=(ContinuousLinearMap.id ℝ X+L).adjoint
  have change:T u=u+L.adjoint u:=by
    simp only [T,map_add,ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply]
  have adj:‖L.adjoint‖=‖L‖:=ContinuousLinearMap.adjoint.norm_map L
  have move:‖L.adjoint u‖≤(1/2:ℝ)*‖u‖:=
    (L.adjoint.le_opNorm u).trans (mul_le_mul_of_nonneg_right (adj.le.trans slope) (norm_nonneg _))
  have ineq:‖u‖≤‖T u‖+‖L.adjoint u‖:=by
    calc ‖u‖=‖T u-L.adjoint u‖:=by rw [change];simp
         _≤_:=norm_sub_le _ _
  let w:=U (T u)
  have compare:‖(P₁-P₀) w‖≤(1/2:ℝ)*‖w‖:=
    ((P₁-P₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right projector (norm_nonneg _))
  have original:P₀ w=w:=atCenter (T u)
  have image:‖w‖≤‖P₁ w‖+‖(P₁-P₀) w‖:=by
    calc ‖w‖=‖P₁ w-(P₁-P₀) w‖:=by rw [ContinuousLinearMap.sub_apply,original];simp
         _≤_:=norm_sub_le _ _
  have lower:gain*(‖u‖/2)≤‖w‖:=
    (mul_le_mul_of_nonneg_left (by linarith only [ineq,move] : ‖u‖/2≤‖T u‖) positive).trans (floor (T u))
  change (gain/4)*‖u‖≤‖P₁ w‖
  linarith only [lower,compare,image]

/-- Read the relative floor in the elected normal chart using its actual
projection and the same affine coefficient that calibrates its row. -/
theorem AffineMeasuredShapeChart.relative_frame_floor
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (affine:AffineMeasuredShapeChart tensor F e σ y actual N)
    (same:N.frame y=actual y) (gain:ℝ) (positive:0≤gain)
    (floor:∀ u,gain*‖u‖≤‖N.frame y u‖) :
    let P:=fun z=>(firstJetNormal (fderiv ℝ (F ∘ (e.symm:Model→M)) z)).starProjection
    ∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),
      (∀ z,N.frame z=((P z).comp (actual y)).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint) ∧
      ∀ z,‖P z-P y‖≤(1:ℝ)/2 → ‖l‖*‖z-y‖≤(1:ℝ)/2 →
        ∀ u,(gain/4)*‖u‖≤‖N.frame z u‖ := by
  intro P
  obtain ⟨l,_,frames⟩:=affine
  have atY:N.frame y=(P y).comp (actual y):=by
    rw [frames]
    simp only [sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_id,P]
  have fixed (u:ObsOut):P y (actual y u)=actual y u:=by
    exact congrArg (fun T:ObsOut→L[ℝ]Target=>T u) (atY.symm.trans same)
  refine ⟨l,fun z=>congrFun frames z,?_⟩
  intro z proj scaled u
  have data:=projected_frame_relative_floor (actual y) (P y) (P z) (l (z-y)) gain positive fixed
    (fun v=>by simpa only [←same] using floor v) proj ((l.le_opNorm _).trans scaled) u
  rw [congrFun frames z]
  exact data

/-- On a paid material ball, the absolute projection and affine-slope
prices multiply its radius. The remaining lower bound is relative to the
same purchased center frame, including its ordinary held directions. -/
theorem relative_frame_gain_on_ball
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut)) (Q₀ Λ d strength₀:ℝ) (hd:0≤d) (hs:0<strength₀)
    (same:N.frame y=actual y) (slope:‖l‖≤Λ)
    (lower:∀ u:ObsOut,strength₀⁻¹*‖u‖≤‖N.frame y u‖) :
    let G:=F ∘ (e.symm:Model→M)
    let proj:=fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection
    N.frame=(fun z=>((proj z).comp (actual y)).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint) →
    (∀ z∈Metric.closedBall y d,‖proj z-proj y‖≤Q₀*d) →
    Q₀*d≤(1:ℝ)/2 → Λ*d≤(1:ℝ)/2 →
    ∀ z∈Metric.closedBall y d,∀ u:ObsOut,(4*strength₀)⁻¹*‖u‖≤‖N.frame z u‖ := by
  intro G proj shape project smallP smallL
  have atBase:N.frame y=(proj y).comp (actual y):=by
    rw [shape]
    simp only [sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_id]
  have fixed (v:ObsOut):proj y (actual y v)=actual y v:=
    congrArg (fun F₁:ObsOut→L[ℝ]Target=>F₁ v) (atBase.symm.trans same)
  have hΛ:0≤Λ:=(norm_nonneg _).trans slope
  intro z hz u
  have diff:‖z-y‖≤d:=by simpa only [dist_eq_norm] using (show _root_.Dist.dist z y≤d from hz)
  have cost:‖l (z-y)‖≤(1:ℝ)/2:=(l.le_opNorm _).trans
    ((mul_le_mul slope diff (norm_nonneg _) hΛ).trans smallL)
  have real:=projected_frame_relative_floor (actual y) (proj y) (proj z) (l (z-y))
    strength₀⁻¹ (inv_nonneg.mpr hs.le) fixed (fun v=>by simpa only [←same] using lower v)
    ((project z hz).trans smallP) cost u
  rw [congrFun shape z]
  simpa only [mul_inv_rev,div_eq_mul_inv] using real

/-- At the calibration center the output change is the identity. The
projection of the actual frame therefore gives a direct bound there. -/
theorem AffineMeasuredShapeChart.frame_bound_at
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (affine:AffineMeasuredShapeChart tensor F e σ y actual N) :
    ‖N.frame y‖≤‖actual y‖ := by
  obtain ⟨L,_,frames⟩ := affine
  let H := firstJetNormal (fderiv ℝ (F ∘ (e.symm:Model→M)) y)
  have atY : N.frame y=H.starProjection.comp (actual y) := by
    rw [frames]
    simp only [sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_id]
  rw [atY]
  calc
    _ ≤ ‖H.starProjection‖*‖actual y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*‖actual y‖ := mul_le_mul_of_nonneg_right H.starProjection_norm_le (norm_nonneg _)
    _ = _ := one_mul _

/-- Realize a sampled full jet on the same immersed map by a smooth normal
frame. The normal space dimension comes from the actual ambient inventory.
The forcing agrees with the supplied material covector near the marked point. -/
theorem OriginalMeasuredSignedNode.normal_mean_chart_rank_domain
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre,q≠0→0<metric q q)
    (coords : Basis (Fin n) ℝ Model) (F : M→Target) (e : OpenPartialHomeomorph M Model)
    (σ : ℝ) (O : Set Model) (opened : IsOpen O) (inside : O⊆e.target)
    (y : Model) (hy : y∈O) (dim : finrank ℝ Target=finrank ℝ Model+finrank ℝ ObsOut)
    (hF : ContDiffOn ℝ ∞ (F ∘ (e.symm : Model→M)) O)
    (imm : ∀ z∈O,Injective (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (actual : Model→ObsOut→L[ℝ] Target) (measured : Model→Fibre→L[ℝ] ObsOut)
    (normal : ∀ z∈O,∀ v,actual z v∈firstJetNormal (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (reading : ∀ z∈O,PhysicalRowReading tensor σ (F ∘ (e.symm : Model→M)) actual
      (fun _=>ContinuousLinearMap.id ℝ ObsOut) measured z)
    (onto : Surjective (measured y)) (v : Fibre) (sign radius : ℝ)
    (node : OriginalMeasuredSignedNode tensor metric coords (measured y) (fderiv ℝ measured y) v sign radius)
    (forcing : Model→StrongDual ℝ Fibre) (hforcing : ContDiffOn ℝ ∞ forcing O) :
    ∃ «D» : NormalMeanChart Fibre qFrame F e σ,
      «D».domain=O∩{z | Surjective («D».row z)} ∧
      AffineMeasuredShapeChart tensor F e σ y actual «D» ∧
      y∈«D».domain ∧ «D».domain⊆O ∧ «D».stress=tensor ∧ «D».metric=(fun _=>metric) ∧
      «D».row y=measured y ∧ fderiv ℝ «D».row y=fderiv ℝ measured y ∧ «D».forcing=ᶠ[𝓝 y] forcing := by
  classical
  let F₁ := F ∘ (e.symm : Model→M)
  let N (z : Model) := firstJetNormal (fderiv ℝ F₁ z)
  let ref (z : Model) : ObsOut→L[ℝ] Target := (N z).starProjection.comp (actual y)
  let id₀ := fun _ : Model => ContinuousLinearMap.id ℝ ObsOut
  let R := physicalMaterialShapeRow tensor σ F₁ ref id₀
  have hRef : ContDiffOn ℝ ∞ ref O := (smooth_normal_projector F₁ opened hF imm).clm_comp contDiffOn_const
  have refNormal (z : Model) (a : ObsOut) : ref z a∈N z := (N z).starProjection_apply_mem _
  have hR : ContDiffOn ℝ ∞ R O := smooth_physical_shape_row tensor σ F₁ opened hF ref hRef
    (fun z _ a => refNormal z a)
  have readR (z : Model) (hz : z∈O) : PhysicalRowReading tensor σ F₁ ref id₀ R z :=
    physicalMaterialShapeRow_read tensor σ F₁ ref id₀ (hF.contDiffAt (opened.mem_nhds hz))
  have sameFrame : ref y=actual y := ContinuousLinearMap.ext fun a =>
    Submodule.starProjection_eq_self_iff.mpr (normal y hy a)
  have base : R y=measured y := by
    apply products_determine_row tensor
    intro u v
    rw [readR y hy,reading y hy,sameFrame]
  have sur : Surjective (R y) := by rw [base]; exact onto
  have sy := hR.contDiffAt (opened.mem_nhds hy)
  have surNear : ∀ᶠ z in 𝓝 y,Surjective (R z) :=
    sy.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds sur)
  have kernels : ∀ᶠ z in 𝓝 y,(R z).ker≤(measured z).ker := by
    filter_upwards [opened.mem_nhds hy,surNear] with z hz hr
    have inj := shape_frame_injective tensor F₁ σ ref R z (readR z hz) hr
    have nd : finrank ℝ (N z)=finrank ℝ ObsOut := by
      have turn := (fderiv ℝ F₁ z).range.finrank_add_finrank_orthogonal
      have tangent := LinearMap.finrank_range_of_inj (f:=(fderiv ℝ F₁ z).toLinearMap) (imm z hz)
      change finrank ℝ (fderiv ℝ F₁ z).range+finrank ℝ (N z)=finrank ℝ Target at turn
      rw [tangent,dim] at turn
      exact Nat.add_left_cancel turn
    have image : (ref z).range=N z := Submodule.eq_of_le_of_finrank_le
      (by rintro _ ⟨a,rfl⟩; exact refNormal z a)
      (nd.trans (LinearMap.finrank_range_of_inj (f:=(ref z).toLinearMap) inj).symm).le
    apply shape_frame_kernel tensor F₁ σ ref actual R measured z (readR z hz) (reading z hz)
    intro a
    rw [image]
    exact normal z hz a
  obtain ⟨T,hT,_,values,jets,L,affine⟩ := smooth_measured_row_calibration_affine metric positive R measured y
    sy sur (OriginalMeasuredSignedNode.differentiableAt tensor metric coords measured y v sign radius node) base kernels
  let row (z : Model) := (T z).comp (R z)
  let frame (z : Model) := (ref z).comp (T z).adjoint
  let adj : (ObsOut→L[ℝ] ObsOut) ≃ₗᵢ[ℝ] (ObsOut→L[ℝ] ObsOut) := ContinuousLinearMap.adjoint
  have sr : ContDiffOn ℝ ∞ row O := hT.contDiffOn.clm_comp hR
  have sf : ContDiffOn ℝ ∞ frame O :=
    hRef.clm_comp (adj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hT).contDiffOn
  let V:=O∩{z | Surjective (row z)}
  have openV:IsOpen V:=sr.continuousOn.isOpen_inter_preimage opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have atV:y∈V:=⟨hy,by change Surjective (row y);rw [show row y=measured y from values];exact onto⟩
  have inO:V⊆O:=inter_subset_left
  obtain ⟨d,hd,sub⟩ := Metric.isOpen_iff.mp openV y atV
  let bump : ContDiffBump y := ⟨d/3,2*d/3,by linarith,by linarith⟩
  let record : NormalMeanChart Fibre qFrame F e σ := {
    domain := V
    openDomain := openV
    inside := inO.trans inside
    support := tsupport bump
    compact := bump.hasCompactSupport
    buffered := by
      rw [bump.tsupport_eq]
      exact (Metric.closedBall_subset_ball (show bump.rOut<d by dsimp [bump]; linarith)).trans sub
    stress := tensor
    metric := fun _=>metric
    row := row
    frame := frame
    forcing := fun z => bump z • forcing z
    metricSmooth := contDiffOn_const
    rowSmooth := sr.mono inO
    frameSmooth := sf.mono inO
    forcingSmooth := bump.contDiff.contDiffOn.smul (hforcing.mono inO)
    positive := fun _ _ => positive
    onto := fun _ hz => hz.2
    vanishes := fun z _ off => by
      have zero : bump z=0 := by
        by_contra nz
        exact off (subset_tsupport bump nz)
      rw [zero,zero_smul]
    normal := fun z _ b => refNormal z _
    shape := by
      intro z hz a b
      change T z (R z (tensor.symm (symmetricSquareProduct Model a b)))=
        σ⁻¹ • (frame z).adjoint (nativeSecondFormArray F₁ z a b)
      rw [readR z (inO hz),ContinuousLinearMap.comp_id,_root_.map_smul]
      simp only [frame,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply] }
  have chart : AffineMeasuredShapeChart tensor F e σ y actual record := by
    refine ⟨L,?_,?_⟩
    · funext z
      change (T z).comp (R z)=_
      rw [affine]
    · funext z
      change (ref z).comp (T z).adjoint=_
      rw [affine]
  refine ⟨record,rfl,chart,atV,inO,rfl,rfl,values,jets,?_⟩
  filter_upwards [bump.eventuallyEq_one] with z hz
  change bump z • forcing z=forcing z
  rw [show bump z=1 from hz,one_smul]

theorem OriginalMeasuredSignedNode.normal_mean_chart_affine
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre,q≠0→0<metric q q)
    (coords : Basis (Fin n) ℝ Model) (F : M→Target) (e : OpenPartialHomeomorph M Model)
    (σ : ℝ) (O : Set Model) (opened : IsOpen O) (inside : O⊆e.target)
    (y : Model) (hy : y∈O) (dim : finrank ℝ Target=finrank ℝ Model+finrank ℝ ObsOut)
    (hF : ContDiffOn ℝ ∞ (F ∘ (e.symm : Model→M)) O)
    (imm : ∀ z∈O,Injective (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (actual : Model→ObsOut→L[ℝ] Target) (measured : Model→Fibre→L[ℝ] ObsOut)
    (normal : ∀ z∈O,∀ v,actual z v∈firstJetNormal (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (reading : ∀ z∈O,PhysicalRowReading tensor σ (F ∘ (e.symm : Model→M)) actual
      (fun _=>ContinuousLinearMap.id ℝ ObsOut) measured z)
    (onto : Surjective (measured y)) (v : Fibre) (sign radius : ℝ)
    (node : OriginalMeasuredSignedNode tensor metric coords (measured y) (fderiv ℝ measured y) v sign radius)
    (forcing : Model→StrongDual ℝ Fibre) (hforcing : ContDiffOn ℝ ∞ forcing O) :
    ∃ «D» : NormalMeanChart Fibre qFrame F e σ,
      AffineMeasuredShapeChart tensor F e σ y actual «D» ∧
      y∈«D».domain ∧ «D».domain⊆O ∧ «D».stress=tensor ∧ «D».metric=(fun _=>metric) ∧
      «D».row y=measured y ∧ fderiv ℝ «D».row y=fderiv ℝ measured y ∧ «D».forcing=ᶠ[𝓝 y] forcing := by
  obtain ⟨N,_,h⟩ := OriginalMeasuredSignedNode.normal_mean_chart_rank_domain tensor metric positive
    coords F e σ O opened inside y hy dim hF imm actual measured normal reading onto
    v sign radius node forcing hforcing
  exact ⟨N,h⟩

theorem OriginalMeasuredSignedNode.normal_mean_chart
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre,q≠0→0<metric q q)
    (coords : Basis (Fin n) ℝ Model) (F : M→Target) (e : OpenPartialHomeomorph M Model)
    (σ : ℝ) (O : Set Model) (opened : IsOpen O) (inside : O⊆e.target)
    (y : Model) (hy : y∈O) (dim : finrank ℝ Target=finrank ℝ Model+finrank ℝ ObsOut)
    (hF : ContDiffOn ℝ ∞ (F ∘ (e.symm : Model→M)) O)
    (imm : ∀ z∈O,Injective (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (actual : Model→ObsOut→L[ℝ] Target) (measured : Model→Fibre→L[ℝ] ObsOut)
    (normal : ∀ z∈O,∀ v,actual z v∈firstJetNormal (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (reading : ∀ z∈O,PhysicalRowReading tensor σ (F ∘ (e.symm : Model→M)) actual
      (fun _=>ContinuousLinearMap.id ℝ ObsOut) measured z)
    (onto : Surjective (measured y)) (v : Fibre) (sign radius : ℝ)
    (node : OriginalMeasuredSignedNode tensor metric coords (measured y) (fderiv ℝ measured y) v sign radius)
    (forcing : Model→StrongDual ℝ Fibre) (hforcing : ContDiffOn ℝ ∞ forcing O) :
    ∃ «D» : NormalMeanChart Fibre qFrame F e σ,
      y∈«D».domain ∧ «D».domain⊆O ∧ «D».stress=tensor ∧ «D».metric=(fun _=>metric) ∧
      «D».row y=measured y ∧ fderiv ℝ «D».row y=fderiv ℝ measured y ∧ «D».forcing=ᶠ[𝓝 y] forcing := by
  obtain ⟨«D»,_,rest⟩ := OriginalMeasuredSignedNode.normal_mean_chart_affine tensor metric positive
    coords F e σ O opened inside y hy dim hF imm actual measured normal reading onto v sign radius node forcing hforcing
  exact ⟨«D»,rest⟩

/-- Keep the same calibrated full row and frame and choose the physical
forcing cutoff after the requested observation ball has been licensed. -/
def NormalMeanChart.forcingPlateau {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ}
    (N:NormalMeanChart Fibre qFrame F e σ) (forcing:Model→StrongDual ℝ Fibre)
    (regular:ContDiffOn ℝ ∞ forcing N.domain) (y:Model) (t:ℝ) (ht:0<t)
    (body:Metric.closedBall y (2*t)⊆N.domain) : NormalMeanChart Fibre qFrame F e σ :=
  let bump:ContDiffBump y:=⟨3*t/2,2*t,by positivity,by linarith⟩
  {N with
    support:=tsupport bump
    compact:=bump.hasCompactSupport
    buffered:=by rw [bump.tsupport_eq];exact body
    forcing:=fun z=>bump z • forcing z
    forcingSmooth:=bump.contDiff.contDiffOn.smul regular
    vanishes:=by
      intro z _ off
      have zero:bump z=0:=by
        by_contra ne
        exact off (subset_tsupport bump ne)
      rw [zero,zero_smul]}

/-- Every point of the closed observation ball has a genuine open
neighborhood on which the complete physical forcing is unchanged. -/
theorem NormalMeanChart.forcingPlateau_germ {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ}
    (N:NormalMeanChart Fibre qFrame F e σ) (forcing:Model→StrongDual ℝ Fibre)
    (regular:ContDiffOn ℝ ∞ forcing N.domain) (y:Model) (t:ℝ) (ht:0<t)
    (body:Metric.closedBall y (2*t)⊆N.domain) (z:Model) (hz:z∈Metric.closedBall y t) :
    (N.forcingPlateau forcing regular y t ht body).forcing=ᶠ[𝓝 z] forcing := by
  let bump:ContDiffBump y:=⟨3*t/2,2*t,by positivity,by linarith⟩
  have fits:z∈Metric.ball y bump.rIn:=(Metric.mem_closedBall.mp hz).trans_lt (by dsimp [bump];linarith)
  filter_upwards [bump.eventuallyEq_one_of_mem_ball fits] with p hp
  change bump p • forcing p=forcing p
  rw [show bump p=1 from hp,one_smul]

theorem NormalMeanChart.forcingPlateau_rank_ball {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ}
    (N:NormalMeanChart Fibre qFrame F e σ) (rankDomain:N.domain=e.target∩{z | Surjective (N.row z)})
    (forcing:Model→StrongDual ℝ Fibre) (regular:ContDiffOn ℝ ∞ forcing e.target)
    (y:Model) (t:ℝ) (ht:0<t) (inChart:Metric.closedBall y (2*t)⊆e.target)
    (rank:∀ z∈Metric.closedBall y (2*t),Surjective (N.row z)) :
    ∃ A:NormalMeanChart Fibre qFrame F e σ,
      A.domain=N.domain ∧ A.stress=N.stress ∧ A.metric=N.metric ∧ A.row=N.row ∧ A.frame=N.frame ∧
      Metric.closedBall y (2*t)⊆A.domain ∧
      ∀ z∈Metric.closedBall y t,A.forcing=ᶠ[𝓝 z] forcing := by
  have fit:Metric.closedBall y (2*t)⊆N.domain:=by
    rw [rankDomain]
    exact fun z hz=>⟨inChart hz,rank z hz⟩
  let smooth:=regular.mono N.inside
  exact ⟨N.forcingPlateau forcing smooth y t ht fit,rfl,rfl,rfl,rfl,rfl,fit,
    N.forcingPlateau_germ forcing smooth y t ht fit⟩

theorem native_terminal_ambient_dimension (h : 7≤n)
    (labels : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) :
    finrank ℝ Target=finrank ℝ Model+finrank ℝ ObsOut := by
  have dim := (inventoryGraphCoordinates «D» h).toLinearEquiv.finrank_eq
  have rows := Fintype.card_congr labels
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at rows
  simp only [finrank_euclideanSpace_fin] at dim ⊢
  omega

/-- Native centering subtracts a constant. Passing from the normalized map to the
physical map preserves its normal space and puts the absolute radius into sigma. -/
theorem scaled_terminal_shape_reading {O : Set Model} (opened : IsOpen O)
    (F f₁ : Model→Target) (hF : ContDiffOn ℝ ∞ F O)
    (s : ℝ) (hs : 0<s) (μ : ℝ) (offset : Target) (centered : ∀ z,f₁ z=s⁻¹ • F z-offset)
    (frame : Model→ObsOut→L[ℝ] Target) (strength : Model→ObsOut→L[ℝ] ObsOut) :
    let combined := fun z => (frame z).comp (strength z)
    let row := physicalMaterialShapeRow tensor μ f₁ frame strength
    ∀ z∈O,firstJetNormal (fderiv ℝ f₁ z)=firstJetNormal (fderiv ℝ F z) ∧
      PhysicalRowReading tensor (s*μ) F combined (fun _=>ContinuousLinearMap.id ℝ ObsOut) row z := by
  intro combined row
  have all : f₁=fun z=>s⁻¹ • F z-offset := funext centered
  have smooth : ContDiffOn ℝ ∞ f₁ O := by
    rw [all]
    exact (hF.const_smul s⁻¹).sub contDiffOn_const
  have first : EqOn (fderiv ℝ f₁) (fun z=>s⁻¹ • fderiv ℝ F z) O := by
    intro z hz
    have hd := ((hF.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    rw [all]
    exact ((hd.const_smul s⁻¹).sub_const offset).fderiv
  have secondReg : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hF.fderiv_of_isOpen opened (m:=∞) (by simp)
  intro z hz
  have second := (first.eventuallyEq_of_mem (opened.mem_nhds hz)).fderiv_eq
  have hd := ((secondReg.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have two : fderiv ℝ (fderiv ℝ f₁) z=s⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    second.trans (hd.const_smul s⁻¹).fderiv
  have same : firstJetNormal (fderiv ℝ f₁ z)=firstJetNormal (fderiv ℝ F z) := by
    unfold firstJetNormal
    congr 1
    rw [first hz]
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨s⁻¹ • v,map_smul _ _ _⟩
    · rintro ⟨v,rfl⟩
      refine ⟨s • v,?_⟩
      change s⁻¹ • (fderiv ℝ F z) (s • v)=_
      rw [_root_.map_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  refine ⟨same,?_⟩
  intro v w
  rw [physicalMaterialShapeRow_read tensor μ f₁ frame strength (smooth.contDiffAt (opened.mem_nhds hz)) v w]
  change μ⁻¹ • (combined z).adjoint ((firstJetNormal (fderiv ℝ f₁ z)).starProjection
      (fderiv ℝ (fderiv ℝ f₁) z v w)) =
    (s*μ)⁻¹ • ((combined z).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
      ((firstJetNormal (fderiv ℝ F z)).starProjection (fderiv ℝ (fderiv ℝ F) z v w))
  rw [same,two]
  simp only [ContinuousLinearMap.comp_id,ContinuousLinearMap.smul_apply,map_smul,smul_smul,mul_inv_rev]

/-- On the actual selected affine chart the early first-jet floor is imposed
on the centered normalized map. This keeps the terminal width out of the
projection price; the normal space and the complete frozen physical row
are identified on the whole open set before their derivatives are compared. -/
theorem AffineMeasuredShapeChart.normalized_weighted_row
    (J : ℕ) (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    let I := max 1 J
    ∃ C>0,∀ (v s : {r:ℝ // 0<r}) (μ : ℝ) (F : M→Target)
      (e : OpenPartialHomeomorph M Model) (offset : Target) (Ω B : Set Model)
      (op : IsOpen Ω) (inside : B⊆Ω),
      let G := F ∘ (e.symm : Model→M)
      let fn := fun z => (s:ℝ)⁻¹ • G z-offset
      ContDiffOn ℝ ∞ G Ω → (∀ z∈Ω,Injective (fderiv ℝ fn z)) →
      (∀ z∈B,∀ t:Model,a*‖t‖≤‖fderiv ℝ fn z t‖) → WeightedJetBound I v B (fderiv ℝ fn) P →
      ∀ H:ℝ,0≤H → (∀ k≤I,∀ z∈B,(v:ℝ)^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+2) fn z‖)≤H) →
      ∀ y∈B,B⊆Metric.closedBall y (v:ℝ) → ∀ (actual : Model→ObsOut→L[ℝ] Target)
        (U : ℝ), ‖actual y‖≤U →
      ∀ (N : NormalMeanChart Fibre qFrame F e ((s:ℝ)*μ)),
      AffineMeasuredShapeChart tensor F e ((s:ℝ)*μ) y actual N →
      ∀ (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre) (K : ℝ),
      FullMetricRowJetPrice metric J K (N.row y) →
      ∀ (measured : Model→Fibre→L[ℝ] ObsOut) (M₁ : ℝ),
      fderiv ℝ N.row y=fderiv ℝ measured y → (v:ℝ)*‖fderiv ℝ measured y‖≤M₁ →
      let R := ∑ i:Fin qFrame,‖materialRowInsertion tensor i‖*(2^I*(U*C)*H)
      WeightedJetBound J v B N.row ((1+((J:ℝ)+1)*((M₁+R)*K))*R) := by
  intro I
  obtain ⟨C,hC,buy⟩ := exists_calibrated_material_row_price (p₁:=criticalDim n) (q₁:=qFrame)
    tensor J a P ha hP
  refine ⟨C,hC,?_⟩
  intro v s μ F e offset Ω B op inside G fn smooth inject lower slopes H hH curves
    y hy window actual U cap N affine metric K early measured M₁ jet measuredCost R
  let id₀ := fun _ : Model => ContinuousLinearMap.id ℝ ObsOut
  let normRef := fun z => (firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
  let physRef := fun z => (firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  let normRow := physicalMaterialShapeRow tensor μ fn normRef id₀
  let physRow := physicalMaterialShapeRow tensor ((s:ℝ)*μ) G physRef id₀
  have aligned := scaled_terminal_shape_reading tensor op G fn smooth (s:ℝ) s.property μ offset
    (fun _ => rfl) normRef id₀
  have rows : EqOn normRow physRow Ω := by
    intro z hz
    obtain ⟨same,read⟩ := aligned z hz
    have here : PhysicalRowReading tensor ((s:ℝ)*μ) G physRef id₀ normRow z := by
      intro u w
      have h := read u w
      change normRow z (tensor.symm (symmetricSquareProduct Model u w)) =
        ((s:ℝ)*μ)⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
          (nativeSecondFormArray G z u w) at h
      change normRow z (tensor.symm (symmetricSquareProduct Model u w)) =
        ((s:ℝ)*μ)⁻¹ • ((physRef z).comp (id₀ z)).adjoint (nativeSecondFormArray G z u w)
      simpa only [normRef,physRef,id₀,ContinuousLinearMap.comp_id,same] using h
    exact here.eq_material (smooth.contDiffAt (op.mem_nhds hz))
  obtain ⟨L,field,_frame⟩ := affine
  let A := fun z:Model => ContinuousLinearMap.id ℝ ObsOut + L (z-y)
  have eq : EqOn N.row (fun z => (A z).comp (normRow z)) Ω := by
    intro z hz
    rw [field]
    change (A z).comp (physRow z)=(A z).comp (normRow z)
    rw [rows hz]
  have N0 : N.row y=normRow y := by
    simpa only [A,sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using eq (inside hy)
  have physical : FullMetricRowJetPrice metric J K (normRow y) := N0 ▸ early
  have derivative := (eq.eventuallyEq_of_mem (op.mem_nhds (inside hy))).fderiv_eq.symm.trans jet
  have fnSmooth : ContDiffOn ℝ ∞ fn Ω := (smooth.const_smul _).sub contDiffOn_const
  have price := buy v Ω B op inside fn fnSmooth inject lower slopes μ H hH curves (actual y) U cap
    y hy window metric K physical measured M₁ measuredCost L derivative
  refine ⟨price.1,?_⟩
  intro k hk z hz
  rw [((eq.eventuallyEq_of_mem (op.mem_nhds (inside hz))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact price.2 k hk z hz


/-- The exact affine change of the calibrated row also transports the
entire normal frame. The spatial width and the late base region can be
chosen after this single change is fixed. -/
theorem AffineMeasuredShapeChart.normalized_weighted_frame
    (J:ℕ) (a P:ℝ) (ha:0<a) (hP:0≤P) :
    ∃ C>0,∀ (F:M→Target) (e:OpenPartialHomeomorph M Model) (s:{t:ℝ // 0<t})
      (μ:ℝ) (y:Model) (actual:Model→ObsOut→L[ℝ]Target)
      (N:NormalMeanChart Fibre qFrame F e ((s:ℝ)*μ)),
      let G:=F ∘ (e.symm:Model→M)
      let ref:=fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
      let row:=physicalMaterialShapeRow tensor ((s:ℝ)*μ) G ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      AffineMeasuredShapeChart tensor F e ((s:ℝ)*μ) y actual N →
      ∃ L:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+L (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+L (z-y)).adjoint) ∧
        ∀ (v:{t:ℝ // 0<t}) (offset:Target) (Ω Z:Set Model),
          let fn:=fun z=>(s:ℝ)⁻¹ • G z-offset
          IsOpen Ω → Z⊆Ω → ContDiffOn ℝ ∞ G Ω → (∀ z∈Ω,Injective (fderiv ℝ fn z)) →
          (∀ z∈Z,∀ t:Model,a*‖t‖≤‖fderiv ℝ fn z t‖) →
          WeightedJetBound J v Z (fderiv ℝ fn) P → Z⊆Metric.closedBall y (v:ℝ) →
          ∀ U Λ:ℝ,‖actual y‖≤U → (v:ℝ)*‖L‖≤Λ →
            WeightedJetBound J v Z N.frame ((1+((J:ℝ)+1)*Λ)*(U*C)) := by
  obtain ⟨C,hC,buy⟩ := exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame J a P ha hP
  refine ⟨C,hC,?_⟩
  intro F e s μ y actual N G ref row affine
  obtain ⟨L,rows,frames⟩ := affine
  refine ⟨L,rows,frames,?_⟩
  intro v offset Ω Z fn opened inside smooth inject lower slopes ball U Λ cap slope
  let normRef:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
  have fnSmooth : ContDiffOn ℝ ∞ fn Ω := (smooth.const_smul _).sub contDiffOn_const
  have normalized := scaled_terminal_shape_reading tensor opened G fn smooth s s.property μ offset
    (fun _=>rfl) normRef (fun _=>ContinuousLinearMap.id ℝ ObsOut)
  have eq : EqOn N.frame
      (fun z=>(normRef z).comp (ContinuousLinearMap.id ℝ ObsOut+L (z-y)).adjoint) Ω := by
    intro z hz
    have plane: firstJetNormal (fderiv ℝ fn z)=firstJetNormal (fderiv ℝ G z) := (normalized z hz).1
    rw [frames]
    change (ref z).comp _=(normRef z).comp _
    simp only [ref,normRef,plane]
  have price := buy v Ω Z opened inside fn fnSmooth inject lower slopes (actual y) U cap y ball L Λ slope
  refine ⟨price.1,?_⟩
  intro k hk z hz
  rw [((eq.eventuallyEq_of_mem (opened.mem_nhds (inside hz))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact price.2 k hk z hz

theorem physical_chart_immersion (F : M→Target) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x)) (e : OpenPartialHomeomorph M Model)
    (he : e∈IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (F ∘ (e.symm : Model→M)) e.target ∧
    ∀ z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm : Model→M)) z) := by
  refine ⟨fun z hz => (((smooth (e.symm z)).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).contDiffWithinAt,?_⟩
  intro z hz
  have chart : e.MDifferentiable IM IM := ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have inv : Injective (inverseChartTangent e z) :=
    (chart.symm.mfderiv_injective hz).comp (tangentSpaceCastModel IM z).symm.injective
  intro v w eq
  rw [fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) v,
    fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) w] at eq
  exact inv ((imm (e.symm z)) ((tangentSpaceCastModel 𝓘(ℝ,Target) (F (e.symm z))).injective eq))



/-- Recover the zeroth order row estimate from its value at the
center and its unscaled first derivative on a convex set. -/
private theorem positive_row_jets_with_center
    {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f:X→Y)
    {Ω B:Set X} (opened:IsOpen Ω) (sub:B⊆Ω) (conv:Convex ℝ B)
    (reg:ContDiffOn ℝ ∞ f Ω) {y:X} (center:y∈B) (unit:B⊆Metric.closedBall y 1)
    {baseBound firstBound highBound:ℝ} (atCenter:‖f y‖≤baseBound)
    (first:∀z∈B,‖fderiv ℝ f z‖≤firstBound) (J:ℕ) (v:Installation.FiniteInstallationFamily.Scale)
    (positiveJets:∀k,0<k → k≤J → ∀z∈B,(v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤highBound) :
    WeightedJetBound J v B f (max (baseBound+firstBound) highBound) := by
  have hbase:0≤baseBound:=(norm_nonneg _).trans atCenter
  have hfirst:0≤firstBound:=(norm_nonneg _).trans (first y center)
  have upper:baseBound+firstBound≤max (baseBound+firstBound) highBound:=le_max_left _ _
  refine ⟨(add_nonneg hbase hfirst).trans upper,?_⟩
  intro k hk z hz
  cases k with
  | zero =>
    have along:=conv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(reg.contDiffAt (opened.mem_nhds (sub hx))).differentiableAt (by simp))
      first center hz
    have short:‖z-y‖≤1:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using unit hz
    have delta:‖f z-f y‖≤firstBound:=
      along.trans (mul_le_of_le_one_right hfirst short)
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact (calc
      ‖f z‖ = ‖f z-f y+f y‖ := by rw [sub_add_cancel]
      _ ≤ ‖f z-f y‖+‖f y‖ := norm_add_le _ _
      _ ≤ baseBound+firstBound := by linarith only [delta,atCenter]).trans upper
  | succ k => exact (positiveJets _ (by omega) hk z hz).trans (le_max_right _ _)

/-- The two bounds for the original calibrated fields with their common affine
change. The cap for the terminal amplitude may depend on the paid zeroth
curvature of the original installation. -/
def InitialAffineFlightPrices
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ:ℝ) : Prop :=
    let I:=max 1 J
    ∀ H:ℝ,0≤H → ∃ amplitudeCap>0,
    ∀ (block:ℕ→TransferBlock) (stage order:ℕ), (block stage).grade=m₀ → I+1≤order →
    ∀ (centers:«ι»→Model) (s₀:Installation.FiniteInstallationFamily.Scale) (small:(s₀:ℝ)≤1) (μ:ℝ),0<μ → μ≤amplitudeCap →
    ∀ (g₁:Reference.Draft.Metric n M) (F:M→Target),
    ContMDiff IM 𝓘(ℝ,Target) ∞ F →
    ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers s₀ block g₁ F μ L₀ a₀ lowCheck stage order state →
    ‖state.low atlas centers s₀‖≤low →
    let β:=state.width*state.amplitude^(block stage).ε
    ∀ (bp:0<β), β≤1 → 2*β≤atlas.radius →
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    let σ:=(s₀:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g₁ current σ state.amplitude
    let pair:=smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (i:«ι») (Ω B₁:Set Model), IsOpen Ω → B₁⊆Ω → Convex ℝ B₁ →
    let e:=native.chart i
    Ω⊆atlas.observationSet centers s₀ i∩e.target →
    let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
    (∀ z∈B₁,∀ k≤I,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
    ∀ y∈B₁,B₁⊆Metric.closedBall y β → ∀ actual:Model→ObsOut→L[ℝ]Target,‖actual y‖≤U₀ →
    ∀ N:NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre,FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖≤valueCost → ‖fderiv ℝ N.row y‖≤firstCost →
    let G₁:=Fbar ∘ (e.symm:Model→M)
    let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
    let rawRow:=physicalMaterialShapeRow tensor σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
    (∃ change:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖change‖≤Λ ∧
      N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+change (z-y)).comp (rawRow z)) ∧
      N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+change (z-y)).adjoint)) ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.row rowLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.row rowHigh ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.frame frameLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.frame frameHigh

private theorem initial_affine_jet_bound_of_eqOn {Y:Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω Z:Set Model} {f₁ f₂:Model→Y} {v:Installation.FiniteInstallationFamily.Scale} {order:ℕ} {price:ℝ}
    (opened:IsOpen Ω) (inside:Z⊆Ω) (agree:EqOn f₁ f₂ Ω)
    (bound:WeightedJetBound order v Z f₂ price) :
    WeightedJetBound order v Z f₁ (1+price) := by
  have larger : price≤1+price := by linarith
  refine ⟨bound.1.trans larger,?_⟩
  intro k hk z hz
  rw [((agree.eventuallyEq_of_mem (opened.mem_nhds (inside hz))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (bound.2 k hk z hz).trans larger

/-- The two spatial scales of the same calibrated physical row and
normal frame. All four prices and the unscaled affine slope bound are
chosen before the zeroth reference curvature and the terminal
amplitude. Only the amplitude cap depends on that curvature. -/
theorem initial_elected_affine_row_frame_prices
    (m₀ J:ℕ) (a₀ L₀ bill low U₀ valueCost firstCost K:ℝ) (hα₀:0<a₀)
    (hb:0≤bill) (hl:0≤low) (hu:0≤U₀) (hc:0≤valueCost) (hf:0≤firstCost) (hk:0≤K) :
    let I:=max 1 J
    ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,
    ∀ H:ℝ,0≤H → ∃ amplitudeCap>0,
    ∀ (block:ℕ→TransferBlock) (stage order:ℕ), (block stage).grade=m₀ → I+1≤order →
    ∀ (centers:«ι»→Model) (s₀:Installation.FiniteInstallationFamily.Scale) (small:(s₀:ℝ)≤1) (μ:ℝ),0<μ → μ≤amplitudeCap →
    ∀ (g₁:Reference.Draft.Metric n M) (F:M→Target),
    ContMDiff IM 𝓘(ℝ,Target) ∞ F →
    ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers s₀ block g₁ F μ L₀ a₀ lowCheck stage order state →
    ‖state.low atlas centers s₀‖≤low →
    let β:=state.width*state.amplitude^(block stage).ε
    ∀ (bp:0<β), β≤1 → 2*β≤atlas.radius →
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    let σ:=(s₀:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g₁ current σ state.amplitude
    let pair:=smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (i:«ι») (Ω B₁:Set Model), IsOpen Ω → B₁⊆Ω → Convex ℝ B₁ →
    let e:=native.chart i
    Ω⊆atlas.observationSet centers s₀ i∩e.target →
    let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
    (∀ z∈B₁,∀ k≤I,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
    ∀ y∈B₁,B₁⊆Metric.closedBall y β → ∀ actual:Model→ObsOut→L[ℝ]Target,‖actual y‖≤U₀ →
    ∀ N:NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre,FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖≤valueCost → ‖fderiv ℝ N.row y‖≤firstCost →
    let G₁:=Fbar ∘ (e.symm:Model→M)
    let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
    let rawRow:=physicalMaterialShapeRow tensor σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
    (∃ change:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖change‖≤Λ ∧
      N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+change (z-y)).comp (rawRow z)) ∧
      N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+change (z-y)).adjoint)) ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.row rowLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.row rowHigh ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.frame frameLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.frame frameHigh := by
  classical
  intro I
  obtain ⟨p₁,hp₁,selectLow⟩:=elected_original_frozen_positive_jet_prices (q₀:=qFrame)
    tensor atlas m₀ 1 a₀ L₀ bill low U₀ hα₀ hb hl hu
  obtain ⟨pJ,hpJ,selectHigh⟩:=elected_original_frozen_positive_jet_prices (q₀:=qFrame)
    tensor atlas m₀ I a₀ L₀ bill low U₀ hα₀ hb hl hu
  let P:=max L₀ 1
  have hP:0≤P:=zero_le_one.trans (le_max_right _ _)
  obtain ⟨c₁,hc₁,frame₁⟩:=exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame 1 a₀ P hα₀ hP
  obtain ⟨cJ,hcJ,frameJ⟩:=exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame I a₀ P hα₀ hP
  let r₁:=max (valueCost+p₁) p₁
  let rJ:=max (valueCost+p₁) pJ
  have hr₁:0≤r₁:=hp₁.le.trans (le_max_right _ _)
  have hrJ:0≤rJ:=hpJ.le.trans (le_max_right _ _)
  let Λ:=(firstCost+r₁)*K
  have hΛ:0≤Λ:=mul_nonneg (add_nonneg hf hr₁) hk
  let rate (d:ℕ):ℝ:=1+((d:ℝ)+1)*Λ
  have rateNN (d:ℕ):0≤rate d:=by dsimp only [rate]; positivity
  let rowFee (d:ℕ) (r:ℝ):ℝ:=1+rate d*r
  have feePos (d:ℕ) {r:ℝ} (hr:0≤r):0<rowFee d r:=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (rateNN d) hr)
  refine ⟨rowFee 1 r₁,feePos _ hr₁,rowFee I rJ,feePos _ hrJ,
    rowFee 1 (U₀*c₁),feePos _ (mul_nonneg hu hc₁.le),
    rowFee I (U₀*cJ),feePos _ (mul_nonneg hu hcJ.le),Λ,hΛ,?_⟩
  intro H hH
  obtain ⟨amp₁,pa₁,smallJet⟩:=selectLow H hH
  obtain ⟨ampJ,paJ,largeJet⟩:=selectHigh H hH
  refine ⟨min amp₁ ampJ,lt_min pa₁ paJ,?_⟩
  intro block stage order gradeEq grade centers s₀ small μ posμ amp g₁ F baseSmooth state lowCheck
    source reached β bp bu buffer native σ current demand pair Fbar i Ω B₁ opened sub convex e
    obs f₀ frozen y hy window actual column N affine metric inverse atCenter firstAt G₁ ref rawRow
  let one:Installation.FiniteInstallationFamily.Scale:=⟨1,zero_lt_one⟩
  let scale:Installation.FiniteInstallationFamily.Scale:=⟨β,bp⟩
  let target₁:=Fbar ∘ (e.symm:Model→M)
  let offset:=(s₀:ℝ)⁻¹ • Fbar ((atlas.chart i).symm (centers i))
  let fn:=nativePosition (Fbar ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
  have centered:(fun z=>(s₀:ℝ)⁻¹ • target₁ z-offset)=fn:=by
    funext z
    exact (smul_sub (s₀:ℝ)⁻¹ _ _).symm
  have obsAll:Ω⊆atlas.observationSet centers s₀ i:=fun _ hx=>(obs hx).1
  have obsB:B₁⊆atlas.observationSet centers s₀ i:=sub.trans obsAll
  have obsTarget:Ω⊆e.target:=fun _ hx=>(obs hx).2
  have Ipos:1≤I:=le_max_left _ _
  have lowSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source 1 (by omega) one le_rfl (Or.inl le_rfl) i Ω obsAll
  have highSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source I grade scale bu (Or.inr le_rfl) i Ω obsAll
  have cls:∀ z∈Ω,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=lowSource.1
  have clsB:∀ z∈B₁,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=fun z hz=>cls z (sub hz)
  have slopes₁:WeightedJetBound 1 one B₁ (fderiv ℝ fn) P:=
    ⟨lowSource.2.1.1,fun k kh z hz=>lowSource.2.1.2 k kh z (sub hz)⟩
  have slopesJ:WeightedJetBound I scale B₁ (fderiv ℝ fn) P:=
    ⟨highSource.2.1.1,fun k kh z hz=>highSource.2.1.2 k kh z (sub hz)⟩
  have nativeFacts:=source.native_source small
  have reg:ContDiffOn ℝ ∞ target₁ Ω:=
    (physical_chart_immersion Fbar nativeFacts.1 nativeFacts.2.1 e (native.maximal i)).1.mono obsTarget
  have normReg:ContDiffOn ℝ ∞ fn Ω:=by
    rw [←centered]
    exact (reg.const_smul _).sub contDiffOn_const
  have inj:∀z∈Ω,Injective (fderiv ℝ fn z):=by
    intro z hz u v heq
    by_contra hne
    have h: a₀*‖u-v‖≤‖fderiv ℝ fn z (u-v)‖:=(cls z hz).2 _
    rw [map_sub,heq,sub_self,norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hα₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let normRef:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
  let id₀:=fun _:Model=>ContinuousLinearMap.id ℝ ObsOut
  let normRow:=physicalMaterialShapeRow tensor μ fn normRef id₀
  have smoothRef:ContDiffOn ℝ ∞ normRef Ω:=
    (smooth_normal_projector fn opened normReg inj).clm_comp contDiffOn_const
  have smoothNorm:ContDiffOn ℝ ∞ normRow Ω:=smooth_physical_shape_row tensor μ fn opened normReg normRef
    smoothRef (fun z _ v=>(firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem _)
  have aligned:=scaled_terminal_shape_reading tensor opened target₁ fn reg s₀ s₀.property μ offset
    (fun z=>congrFun centered.symm z) normRef id₀
  have sameRow:EqOn normRow rawRow Ω:=by
    intro z hz
    obtain ⟨same,read⟩:=aligned z hz
    have here:PhysicalRowReading tensor σ target₁ ref id₀ normRow z:=by
      intro u w
      have h:=read u w
      change normRow z (tensor.symm (symmetricSquareProduct Model u w))=
        σ⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
          (nativeSecondFormArray target₁ z u w) at h
      change normRow z (tensor.symm (symmetricSquareProduct Model u w))=
        σ⁻¹ • ((ref z).comp (id₀ z)).adjoint (nativeSecondFormArray target₁ z u w)
      simpa only [normRef,ref,G₁,target₁,id₀,ContinuousLinearMap.comp_id,same] using h
    exact here.eq_material (reg.contDiffAt (opened.mem_nhds hz))
  obtain ⟨change,field,frameEq⟩:=affine
  let mat:=fun z:Model=>ContinuousLinearMap.id ℝ ObsOut+change (z-y)
  have rowEq:EqOn N.row (fun z=>(mat z).comp (normRow z)) Ω:=by
    intro z hz
    rw [field]
    change (mat z).comp (rawRow z)=(mat z).comp (normRow z)
    rw [sameRow hz]
  have frameOn:EqOn N.frame (fun z=>(normRef z).comp (mat z).adjoint) Ω:=by
    intro z hz
    rw [frameEq]
    change (ref z).comp (mat z).adjoint=(normRef z).comp (mat z).adjoint
    have plane:firstJetNormal (fderiv ℝ fn z)=firstJetNormal (fderiv ℝ target₁ z):=(aligned z hz).1
    simp only [normRef,ref,G₁,target₁,plane]
  have N0:N.row y=normRow y:=by
    simpa only [mat,sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using rowEq (sub hy)
  rw [←gradeEq] at smallJet largeJet
  have lowJet:=smallJet centers s₀ small β μ bp bu buffer posμ (amp.trans (min_le_left _ _))
    F state.position baseSmooth state.smooth reached demand i Ω B₁ one opened sub obsB le_rfl
    (Or.inl le_rfl) normReg inj clsB (fun z hz k kh=>frozen z hz k (kh.trans Ipos))
    (actual y) column
  have highJet:=largeJet centers s₀ small β μ bp bu buffer posμ (amp.trans (min_le_right _ _))
    F state.position baseSmooth state.smooth reached demand i Ω B₁ scale opened sub obsB bu
    (Or.inr le_rfl) normReg inj clsB frozen (actual y) column
  have firstRef:∀ z∈B₁,‖fderiv ℝ normRow z‖≤p₁:=by
    intro z hz
    simpa only [one,pow_one,one_mul,norm_iteratedFDeriv_one] using lowJet 1 (by decide) le_rfl z hz
  have ball₁:B₁⊆Metric.closedBall y 1:=window.trans (Metric.closedBall_subset_closedBall bu)
  have c0:‖normRow y‖≤valueCost:=N0 ▸ atCenter
  have bounds₁:WeightedJetBound 1 one B₁ normRow r₁:=
    positive_row_jets_with_center normRow opened sub convex smoothNorm hy ball₁ c0 firstRef 1 one lowJet
  have boundsJ:WeightedJetBound I scale B₁ normRow rJ:=
    positive_row_jets_with_center normRow opened sub convex smoothNorm hy ball₁ c0 firstRef I scale highJet
  have calibrated:‖change‖≤Λ:=by
    have jets: fderiv ℝ (fun z=>(mat z).comp (normRow z)) y=fderiv ℝ N.row y:=
      (rowEq.eventuallyEq_of_mem (opened.mem_nhds (sub hy))).fderiv_eq.symm
    have p:=weighted_affine_slope_from_measured_jet metric normRow N.row y change opened smoothNorm
      one 1 hy sub ball₁ bounds₁ (N0 ▸ inverse) (by simpa only [one,one_mul] using firstAt) jets
    simpa only [one,one_mul,Λ] using p
  have slopeJ:(scale:ℝ)*‖change‖≤Λ:=(mul_le_of_le_one_left (norm_nonneg _) bu).trans calibrated
  have slope₁:(one:ℝ)*‖change‖≤Λ:=by simpa only [one,one_mul] using calibrated
  have lower (z:Model) (hz:z∈B₁) (v:Model):a₀*‖v‖≤‖fderiv ℝ fn z v‖:=(clsB z hz).2 v
  have fr₁:=frame₁ one Ω B₁ opened sub fn normReg inj lower slopes₁ (actual y) U₀ column y ball₁ change Λ slope₁
  have frJ:=frameJ scale Ω B₁ opened sub fn normReg inj lower slopesJ (actual y) U₀ column y window change Λ slopeJ
  have ro₁:=weighted_affine_output_row normRow y change opened smoothNorm one 1 sub ball₁ bounds₁ slope₁
  have roJ:=weighted_affine_output_row normRow y change opened smoothNorm scale I sub window boundsJ slopeJ
  exact ⟨⟨change,calibrated,field,frameEq⟩,
    initial_affine_jet_bound_of_eqOn opened sub rowEq ro₁,
    initial_affine_jet_bound_of_eqOn opened sub rowEq roJ,
    initial_affine_jet_bound_of_eqOn opened sub frameOn fr₁,
    initial_affine_jet_bound_of_eqOn opened sub frameOn frJ⟩

set_option maxHeartbeats 8000000 in
/-- After the terminal scale is fixed the full normalized curvature is
available. Only the order-one inverse is used for the affine change. -/
theorem integral_affine_row_frame_prices
    (J:ℕ) (μ a₀ L₀ U₀ firstCost K:ℝ) (hα₀:0<a₀)
    (hu:0≤U₀) (hf:0≤firstCost) (hk:0≤K) :
    let I:=max 1 J
    ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,
    ∀ (block:ℕ→TransferBlock) (stage order:ℕ), I+1≤order →
    ∀ (centers:«ι»→Model) (s₀:Installation.FiniteInstallationFamily.Scale) (small:(s₀:ℝ)≤1),
    ∀ (g₁:Reference.Draft.Metric n M) (F:M→Target),
    ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers s₀ block g₁ F μ L₀ a₀ lowCheck stage order state →
    let β:=state.width*state.amplitude^(block stage).ε
    ∀ (bp:0<β), β≤1 →
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    let σ:=(s₀:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g₁ current σ state.amplitude
    let pair:=smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (i:«ι») (Ω B₁:Set Model), IsOpen Ω → B₁⊆Ω → Convex ℝ B₁ →
    let e:=native.chart i
    Ω⊆atlas.observationSet centers s₀ i∩e.target →
    ∀ y∈B₁,B₁⊆Metric.closedBall y β → ∀ actual:Model→ObsOut→L[ℝ]Target,‖actual y‖≤U₀ →
    ∀ N:NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre,FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖fderiv ℝ N.row y‖≤firstCost →
    let G₁:=Fbar ∘ (e.symm:Model→M)
    let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
    let rawRow:=physicalMaterialShapeRow tensor σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
    (∃ change:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖change‖≤Λ ∧
      N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+change (z-y)).comp (rawRow z)) ∧
      N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+change (z-y)).adjoint)) ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.row rowLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.row rowHigh ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.frame frameLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.frame frameHigh := by
  classical
  intro I
  let P:=max L₀ 1
  have hP:0≤P:=zero_le_one.trans (le_max_right _ _)
  obtain ⟨c₁,hc₁,frame₁⟩:=exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame 1 a₀ P hα₀ hP
  obtain ⟨cJ,hcJ,frameJ⟩:=exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame I a₀ P hα₀ hP
  obtain ⟨d₁,hd₁,raw₁⟩:=exists_frozen_material_row_budget (p₁:=criticalDim n) (q₁:=qFrame) tensor 1 a₀ P hα₀ hP
  obtain ⟨dJ,hdJ,rawJ⟩:=exists_frozen_material_row_budget (p₁:=criticalDim n) (q₁:=qFrame) tensor I a₀ P hα₀ hP
  let H:=|μ⁻¹| * P
  have hH:0≤H:=mul_nonneg (abs_nonneg _) hP
  let r₁:=∑ i:Fin qFrame,‖materialRowInsertion tensor i‖*(2^(1:ℕ)*(U₀*d₁)*H)
  let rJ:=∑ i:Fin qFrame,‖materialRowInsertion tensor i‖*(2^I*(U₀*dJ)*H)
  have hr₁:0≤r₁:=Finset.sum_nonneg (fun i _=>by positivity)
  have hrJ:0≤rJ:=Finset.sum_nonneg (fun i _=>by positivity)
  let Λ:=(firstCost+r₁)*K
  have hΛ:0≤Λ:=mul_nonneg (add_nonneg hf hr₁) hk
  let rate (d:ℕ):ℝ:=1+((d:ℝ)+1)*Λ
  have rateNN (d:ℕ):0≤rate d:=by dsimp only [rate]; positivity
  let rowFee (d:ℕ) (r:ℝ):ℝ:=1+rate d*r
  have feePos (d:ℕ) {r:ℝ} (hr:0≤r):0<rowFee d r:=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (rateNN d) hr)
  refine ⟨rowFee 1 r₁,feePos _ hr₁,rowFee I rJ,feePos _ hrJ,
    rowFee 1 (U₀*c₁),feePos _ (mul_nonneg hu hc₁.le),
    rowFee I (U₀*cJ),feePos _ (mul_nonneg hu hcJ.le),Λ,hΛ,?_⟩
  intro block stage order grade centers s₀ small g₁ F state lowCheck
    source β bp bu native σ current demand pair Fbar i Ω B₁ opened sub convex e
    obs y hy window actual column N affine metric inverse firstAt G₁ ref rawRow
  let one:Installation.FiniteInstallationFamily.Scale:=⟨1,zero_lt_one⟩
  let scale:Installation.FiniteInstallationFamily.Scale:=⟨β,bp⟩
  let target₁:=Fbar ∘ (e.symm:Model→M)
  let offset:=(s₀:ℝ)⁻¹ • Fbar ((atlas.chart i).symm (centers i))
  let fn:=nativePosition (Fbar ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
  have centered:(fun z=>(s₀:ℝ)⁻¹ • target₁ z-offset)=fn:=by
    funext z
    exact (smul_sub (s₀:ℝ)⁻¹ _ _).symm
  have obsAll:Ω⊆atlas.observationSet centers s₀ i:=fun _ hx=>(obs hx).1
  have obsB:B₁⊆atlas.observationSet centers s₀ i:=sub.trans obsAll
  have obsTarget:Ω⊆e.target:=fun _ hx=>(obs hx).2
  have Ipos:1≤I:=le_max_left _ _
  have lowSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source 1 (by omega) one le_rfl (Or.inl le_rfl) i Ω obsAll
  have highSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source I grade scale bu (Or.inr le_rfl) i Ω obsAll
  have cls:∀ z∈Ω,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=lowSource.1
  have clsB:∀ z∈B₁,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=fun z hz=>cls z (sub hz)
  have slopes₁:WeightedJetBound 1 one B₁ (fderiv ℝ fn) P:=
    ⟨lowSource.2.1.1,fun k kh z hz=>lowSource.2.1.2 k kh z (sub hz)⟩
  have slopesJ:WeightedJetBound I scale B₁ (fderiv ℝ fn) P:=
    ⟨highSource.2.1.1,fun k kh z hz=>highSource.2.1.2 k kh z (sub hz)⟩
  have nativeFacts:=source.native_source small
  have reg:ContDiffOn ℝ ∞ target₁ Ω:=
    (physical_chart_immersion Fbar nativeFacts.1 nativeFacts.2.1 e (native.maximal i)).1.mono obsTarget
  have normReg:ContDiffOn ℝ ∞ fn Ω:=by
    rw [←centered]
    exact (reg.const_smul _).sub contDiffOn_const
  have inj:∀z∈Ω,Injective (fderiv ℝ fn z):=by
    intro z hz u v heq
    by_contra hne
    have h: a₀*‖u-v‖≤‖fderiv ℝ fn z (u-v)‖:=(cls z hz).2 _
    rw [map_sub,heq,sub_self,norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hα₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let normRef:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
  let id₀:=fun _:Model=>ContinuousLinearMap.id ℝ ObsOut
  let normRow:=physicalMaterialShapeRow tensor μ fn normRef id₀
  have smoothRef:ContDiffOn ℝ ∞ normRef Ω:=
    (smooth_normal_projector fn opened normReg inj).clm_comp contDiffOn_const
  have smoothNorm:ContDiffOn ℝ ∞ normRow Ω:=smooth_physical_shape_row tensor μ fn opened normReg normRef
    smoothRef (fun z _ v=>(firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem _)
  have aligned:=scaled_terminal_shape_reading tensor opened target₁ fn reg s₀ s₀.property μ offset
    (fun z=>congrFun centered.symm z) normRef id₀
  have sameRow:EqOn normRow rawRow Ω:=by
    intro z hz
    obtain ⟨same,read⟩:=aligned z hz
    have here:PhysicalRowReading tensor σ target₁ ref id₀ normRow z:=by
      intro u w
      have h:=read u w
      change normRow z (tensor.symm (symmetricSquareProduct Model u w))=
        σ⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
          (nativeSecondFormArray target₁ z u w) at h
      change normRow z (tensor.symm (symmetricSquareProduct Model u w))=
        σ⁻¹ • ((ref z).comp (id₀ z)).adjoint (nativeSecondFormArray target₁ z u w)
      simpa only [normRef,ref,G₁,target₁,id₀,ContinuousLinearMap.comp_id,same] using h
    exact here.eq_material (reg.contDiffAt (opened.mem_nhds hz))
  obtain ⟨change,field,frameEq⟩:=affine
  let mat:=fun z:Model=>ContinuousLinearMap.id ℝ ObsOut+change (z-y)
  have rowEq:EqOn N.row (fun z=>(mat z).comp (normRow z)) Ω:=by
    intro z hz
    rw [field]
    change (mat z).comp (rawRow z)=(mat z).comp (normRow z)
    rw [sameRow hz]
  have frameOn:EqOn N.frame (fun z=>(normRef z).comp (mat z).adjoint) Ω:=by
    intro z hz
    rw [frameEq]
    change (ref z).comp (mat z).adjoint=(normRef z).comp (mat z).adjoint
    have plane:firstJetNormal (fderiv ℝ fn z)=firstJetNormal (fderiv ℝ target₁ z):=(aligned z hz).1
    simp only [normRef,ref,G₁,target₁,plane]
  have N0:N.row y=normRow y:=by
    simpa only [mat,sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using rowEq (sub hy)
  have lower (z:Model) (hz:z∈B₁) (v:Model):a₀*‖v‖≤‖fderiv ℝ fn z v‖:=(clsB z hz).2 v
  have bounds₁:WeightedJetBound 1 one B₁ normRow r₁:=
    (raw₁ one Ω B₁ opened sub fn normReg inj lower slopes₁ μ H hH
      (fun k hk z hz=>lowSource.2.2 k hk z (sub hz)) (actual y) U₀ column).2
  have boundsJ:WeightedJetBound I scale B₁ normRow rJ:=
    (rawJ scale Ω B₁ opened sub fn normReg inj lower slopesJ μ H hH
      (fun k hk z hz=>highSource.2.2 k hk z (sub hz)) (actual y) U₀ column).2
  have ball₁:B₁⊆Metric.closedBall y 1:=window.trans (Metric.closedBall_subset_closedBall bu)
  have calibrated:‖change‖≤Λ:=by
    have jets: fderiv ℝ (fun z=>(mat z).comp (normRow z)) y=fderiv ℝ N.row y:=
      (rowEq.eventuallyEq_of_mem (opened.mem_nhds (sub hy))).fderiv_eq.symm
    have p:=weighted_affine_slope_from_measured_jet metric normRow N.row y change opened smoothNorm
      one 1 hy sub ball₁ bounds₁ (N0 ▸ inverse) (by simpa only [one,one_mul] using firstAt) jets
    simpa only [one,one_mul,Λ] using p
  have slopeJ:(scale:ℝ)*‖change‖≤Λ:=(mul_le_of_le_one_left (norm_nonneg _) bu).trans calibrated
  have slope₁:(one:ℝ)*‖change‖≤Λ:=by simpa only [one,one_mul] using calibrated
  have fr₁:=frame₁ one Ω B₁ opened sub fn normReg inj lower slopes₁ (actual y) U₀ column y ball₁ change Λ slope₁
  have frJ:=frameJ scale Ω B₁ opened sub fn normReg inj lower slopesJ (actual y) U₀ column y window change Λ slopeJ
  have ro₁:=weighted_affine_output_row normRow y change opened smoothNorm one 1 sub ball₁ bounds₁ slope₁
  have roJ:=weighted_affine_output_row normRow y change opened smoothNorm scale I sub window boundsJ slopeJ
  exact ⟨⟨change,calibrated,field,frameEq⟩,
    initial_affine_jet_bound_of_eqOn opened sub rowEq ro₁,
    initial_affine_jet_bound_of_eqOn opened sub rowEq roJ,
    initial_affine_jet_bound_of_eqOn opened sub frameOn fr₁,
    initial_affine_jet_bound_of_eqOn opened sub frameOn frJ⟩

#print axioms integral_affine_row_frame_prices

include hh in
/-- The charged original columns give an upper bound for the frame of
the actual reached normal chart at its center, independent of its later
affine calibration derivative. -/
theorem reached_polar_normal_frame_bound (a:M) (centers:«ι»→Model) (start:Local)
    (Fbar:M→Target) (y:Model) :
      let i := rooms.chart a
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
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      y∈V → ∀ (e:OpenPartialHomeomorph M Model) (σ:ℝ) (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N → ‖N.frame y‖≤(qFrame:ℝ)*2 := by
  intro i w₀ V w frame f₀ f₁ base strength₁ moved actual column inner e σ N affine
  let baseAt := (base y).comp (strength₁ y)
  have each (k:Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1:ℝ))‖≤2 :=
    (column k y inner).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _=>2) each
  have same : actual y=(GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by
    ext v
    rfl
  apply (AffineMeasuredShapeChart.frame_bound_at tensor Fbar e σ y actual N affine).trans
  rw [same]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using through.2

include hh in
/-- The late Gaussian frame is the original gained frame on the actual
native chart. Both polar operations preserve the gained norm at this
center. The bounds use only the strength elected before the run. -/
theorem reached_polar_normal_frame_two_sided (a:M) (centers:«ι»→Model) (start:Local)
    (Fbar:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar)
    (hi:∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x))
    (small:(terminalWidth:ℝ)≤1) (y:Model) :
      let i := rooms.chart a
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
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      y∈V → ∀ (σ:ℝ) (N:NormalMeanChart Fibre qFrame Fbar e σ), y∈N.domain →
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.frame y=actual y ∧ ‖N.frame y‖≤1 ∧ ∀ v:ObsOut,
          strength⁻¹*‖v‖≤‖N.frame y v‖ ∧ ‖N.frame y v‖=‖strength₁ y v‖ := by
  intro i w₀ V w frame f₀ f₁ base strength₁ moved actual native e paid yV σ N yN affine
  have ye := N.inside yN
  let G := Fbar ∘ (e.symm : Model→M)
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  have smooth := (physical_chart_immersion Fbar hf hi e (native.maximal i)).1
  have centered (z:Model) : f₁ z=(terminalWidth:ℝ)⁻¹ • G z-off :=
    smul_sub (terminalWidth:ℝ)⁻¹ _ _
  have property := scaled_terminal_shape_reading tensor e.open_target G f₁ smooth (terminalWidth:ℝ)
    terminalWidth.property αt off centered moved strength₁
  let H := firstJetNormal (fderiv ℝ G y)
  have inH (v:ObsOut) : actual y v∈H := by
    change actual y v∈firstJetNormal (fderiv ℝ G y)
    rw [←(property y ye).1]
    change GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection (firstJetNormal (fderiv ℝ f₀ y)).starProjection
      (terminalCarrierFrame w frame y (strength₁ y v))∈_
    rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  obtain ⟨L,_,frames⟩ := affine
  have atY : N.frame y=H.starProjection.comp (actual y) := by
    rw [frames]
    simp only [sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_id]
  have same : N.frame y=actual y := by
    rw [atY]
    ext v
    exact Submodule.starProjection_eq_self_iff.mpr (inH v)
  have inj : Injective (actual y) := same ▸ physical_mean_frame_injective (N:=N) (hy:=yN)
  obtain ⟨strengthEq,one,old⟩ := paid
  obtain ⟨image,cut,mid⟩ := old y yV
  have bound := terminal_frame_from_funded_normals w frame f₀ f₁ y one image cut mid inj
  refine ⟨same,same.symm ▸ bound.1,?_⟩
  intro v
  rw [same,←strengthEq]
  exact bound.2 v


include hh in
/-- The nonordinary projection keeps its full size in the reached frame at the
center. The comparison uses the installed held gain on the same row index. -/
theorem reached_nonordinary_frame_read (a:M) (centers:«ι»→Model) (start:Local)
    (Fbar:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar)
    (hi:∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x))
    (small:(terminalWidth:ℝ)≤1) (y:Model) :
      let i := rooms.chart a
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
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      y∈V → ∀ (σ:ℝ) (N:NormalMeanChart Fibre qFrame Fbar e σ), y∈N.domain →
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.frame y=actual y ∧ ‖N.frame y‖≤1 ∧ ∀ v:ObsOut,
          ‖terminalNonordinaryProjection frame v‖≤‖N.frame y v‖ := by
  intro i w₀ V w frame f₀ f₁ base strength₁ moved actual native e paid innerY σ N yN affine
  obtain ⟨same,bounded,norms⟩:=reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) a centers start Fbar hf hi small y paid innerY
    σ N yN affine
  refine ⟨same,bounded,fun v=>?_⟩
  rw [(norms v).2]
  exact terminalNonordinaryProjection_held_norm frame w.C y v

include hh in
/-- The analytic state and the original column and complete first-jet receipts pay for the
calibrated row of this very chart on its observation buffer. The normal projector is formed
from the width-normalized map. Its parameter price is chosen before the state and its scale. -/
theorem reached_affine_normal_row_price (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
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
      ∀ (v:{r:ℝ // 0<r}), (v:ℝ)≤1 → (v:ℝ)≤β →
      ∀ (S:Set Model) (y:Model),y∈S → S⊆V∩e.target → S⊆Metric.closedBall y (v:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric d₁ K (field y) →
      ∀ (basis₀:Basis (Fin n) ℝ Model) (chart:«ι»→M) (tol:ℝ),
      let old := originalModel₀ terminalWidth i a (centers i) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let H := |αt⁻¹| *P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      WeightedJetBound d₁ v S N.row ((1+((d₁:ℝ)+1)*((tol+‖fast‖+R)*K))*R) := by
  intro m₁ P
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  obtain ⟨Cproj,positive,purchase⟩ := AffineMeasuredShapeChart.normalized_weighted_row
    (n:=n) (qFrame:=qFrame) (M:=M) tensor d₁ α₀ P hα hP
  refine ⟨Cproj,positive,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column v unit fit S y hy inner window
    N affine value deriv metric K early basis₀ chart tol old fast «near» H R
  have observed : V⊆atlas.observationSet centers terminalWidth i :=
    polar_native_room_observed (U:=U) rooms a centers terminalWidth
  obtain ⟨first,slope,curve⟩ := normalized_native_shape_budget atlas centers terminalWidth small
    blocks.block g Fout αt L α₀ low stage state analytic m₁ grade v unit fit i V observed
  let G := Fbar ∘ (e.symm : Model→M)
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  let Ω := V ∩ e.target
  have opV : IsOpen V := Metric.isOpen_ball.preimage
    (continuous_const.add (continuous_const.smul continuous_id))
  have op : IsOpen Ω := opV.inter e.open_target
  have facts := analytic.native_tables small
  have smooth : ContDiffOn ℝ ∞ G Ω :=
    (physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)).1.mono inter_subset_right
  have centered : (fun z => (terminalWidth:ℝ)⁻¹ • G z-off)=f₁ := by
    funext z
    exact (smul_sub (terminalWidth:ℝ)⁻¹ _ _).symm
  have inject : ∀ z∈Ω,Injective (fderiv ℝ f₁ z) := by
    intro z hz u₁ u₂ eq
    by_contra ne
    have bound := (first z hz.1).2 (u₁-u₂)
    change α₀*‖u₁-u₂‖≤‖fderiv ℝ f₁ z (u₁-u₂)‖ at bound
    rw [map_sub,eq,sub_self,norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  have purchased := purchase v terminalWidth αt Fbar e off Ω S op inner smooth
  change ((∀ z∈Ω, Injective (fderiv ℝ (fun z => (terminalWidth:ℝ)⁻¹ • G z-off) z)) → _) at purchased
  rw [centered] at purchased
  have rows : WeightedJetBound m₁ v S (fderiv ℝ f₁) P :=
    ⟨slope.1,fun k hk z hz => slope.2 k hk z (inner hz).1⟩
  let baseAt := (base y).comp (strength₁ y)
  have col (k:Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1:ℝ))‖≤2 :=
    (column k y (inner hy).1).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _ => 2) col
  have same : actual y=(GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by
    ext u₁
    rfl
  have cap₁ : ‖actual y‖≤(qFrame:ℝ)*2 := by
    rw [same]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using through.2
  have hDist : ‖fderiv ℝ field y-fast‖≤tol := by
    rw [←dist_eq_norm]
    exact (le_max_right (_root_.Dist.dist (field y) old) _).trans «near».le
  have measuredCost : (v:ℝ)*‖fderiv ℝ field y‖≤tol+‖fast‖ := by
    calc
      _ ≤ ‖fderiv ℝ field y‖ := mul_le_of_le_one_left (norm_nonneg _) unit
      _ = ‖(fderiv ℝ field y-fast)+fast‖ := by rw [sub_add_cancel]
      _ ≤ ‖fderiv ℝ field y-fast‖+‖fast‖ := norm_add_le _ _
      _ ≤ tol+‖fast‖ := add_le_add hDist le_rfl
  have hH : 0≤H := mul_nonneg (abs_nonneg _) hP
  exact purchased inject (fun z hz => (first z (inner hz).1).2) rows H hH
    (fun k hk z hz => curve k hk z (inner hz).1) y hy window actual ((qFrame:ℝ)*2) cap₁
    N affine metric K (value.symm ▸ early) field (tol+‖fast‖) deriv measuredCost

end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
