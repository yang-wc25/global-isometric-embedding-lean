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

theorem mean_stress_read_ext (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (A B : StrongDual ℝ Fibre)
    (slots : ∀ u v : Model,A (j.symm (symmetricSquareProduct Model u v)) =
      B (j.symm (symmetricSquareProduct Model u v))) : A=B := by
  let a := A.toLinearMap.comp j.symm.toLinearMap
  let b := B.toLinearMap.comp j.symm.toLinearMap
  have onTensor : a.comp (symmetricSquareQuotient Model) = b.comp (symmetricSquareQuotient Model) := by
    apply TensorProduct.ext'
    intro u v
    exact slots u v
  have onSquare : a=b := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ t => exact congrArg (fun L : (Model ⊗[ℝ] Model) →ₗ[ℝ] ℝ => L t) onTensor
  ext Q
  have h := DFunLike.congr_fun onSquare (j Q)
  change A (j.symm (j Q))=B (j.symm (j Q)) at h
  simpa only [j.symm_apply_apply] using h

/-- Transporting the full dual demand between the observer and the owner
commutes with the prescribed material tensor at every point in their
overlap. No symmetry of the input bilinear form is required. -/
theorem mean_observer_tensor_read (j₀ j₁ : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (obs own : OpenPartialHomeomorph M Model)
    (ho : obs∈IsManifold.maximalAtlas IM ∞ M) (he : own∈IsManifold.maximalAtlas IM ∞ M)
    (T : TensorSection (I:=IM) (M:=M)) (y : Model) (hy : y∈obs.target) (hit : obs.symm y∈own.source) :
    let R := (own:M→Model) ∘ (obs.symm:Model→M)
    (integerFeedbackStressRead j₁ (chartTensorField own T (R y))).comp
      (meanObserverStressMap j₀ j₁ (fderiv ℝ R y)) =
      integerFeedbackStressRead j₀ (chartTensorField obs T y) := by
  intro R
  apply mean_stress_read_ext j₀
  intro u v
  rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product,
    integerFeedbackStressRead_product,integerFeedbackStressRead_product]
  have slot (s t : Model) :
      chartTensorField obs T y s t = chartTensorField own T (R y) (fderiv ℝ R y s) (fderiv ℝ R y t) :=
    quarticPacketComponent_chart_transition own obs he ho T y s t hy hit
  rw [slot u v,slot v u]

/-- Place all weighted row parts in the same finite physical cover. In
every observing chart the sum of the transported row demands and their
kernel complements equals the original full stress covector. Each placed
displacement realizes its own summand in that chart. -/
theorem finite_placed_mean_demand {ι₀ : Type*} [Fintype ι₀]
    (F : M→Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σ≠0)
    (e : ι₀→OpenPartialHomeomorph M Model) (maximal : ∀ i,e i∈IsManifold.maximalAtlas IM ∞ M)
    (N : (i:ι₀)→NormalMeanChart Fibre qFrame F (e i) σ)
    (T : TensorSection (I:=IM) (M:=M)) (center : ι₀→Model) (width : ι₀→ℝ)
    (cover : ∀ p:M,∃ i,p∈nativeNormalMaterialPatch (e i) (center i) (width i/2))
    (inside : ∀ i, Metric.ball (center i) (width i/2)⊆(N i).domain)
    (forcing : ∀ i,EqOn (N i).forcing
      ((integerFeedbackStressRead (N i).stress) ∘ chartTensorField (e i) T) (Metric.ball (center i) (width i/2))) :
    ∃ part : SmoothPartitionOfUnity ι₀ IM M (univ:Set M),∃ P : ι₀→QuarticMeanField n M,
      part.IsSubordinate (fun i => nativeNormalMaterialPatch (e i) (center i) (width i/2)) ∧
      (∀ i,tsupport (P i).field⊆tsupport (part i)) ∧
      (∀ i,∀ z∈(N i).domain,(P i).field ∘ ((e i).symm : Model→M) =ᶠ[𝓝 z]
        fun t => (part i) ((e i).symm t) • (N i).position t) ∧
      ∀ (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →∀ y∈obs.target,
        let p := obs.symm y
        let R := fun i => ((e i):M→Model) ∘ (obs.symm:Model→M)
        let J := fun i => fderiv ℝ (R i) y
        let back := fun i => meanObserverStressMap j (N i).stress (J i)
        let row := fun i => ((part i) p) •
          ((fullRowDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))).comp (back i))
        let rem := fun i => ((part i) p) •
          ((fullKernelDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))).comp (back i))
        ((∑ i,row i)+(∑ i,rem i) = integerFeedbackStressRead j (chartTensorField obs T y)) ∧
        (∀ i,∀ u v : Model,
          quarticPacketComponent obs u v (linearStrain (I:=IM) σ F (P i).field) y =
            row i (j.symm (symmetricSquareProduct Model u v))) := by
  classical
  obtain ⟨part,sub,total⟩ := finite_normal_material_partition e center width cover
  choose P support germ strain using fun i =>
    place_masked_normal_row (N i) (maximal i) (part i) (part i).contMDiff smoothF scale
  refine ⟨part,P,sub,support,germ,?_⟩
  intro j obs ho y hy p R J back row rem
  have piece (i : ι₀) : row i+rem i=(part i p) • integerFeedbackStressRead j (chartTensorField obs T y) := by
    by_cases mem : p∈tsupport (part i)
    · have hp := sub i mem
      have paid := inside i hp.2
      have sum := (fullDemandParts_exact ((N i).metric (R i y)) ((N i).positive _ paid)
        ((N i).row (R i y)) ((N i).onto _ paid) ((N i).forcing (R i y))).1
      have corrected : ((N i).forcing (R i y)).comp (back i) =
          integerFeedbackStressRead j (chartTensorField obs T y) := by
        rw [forcing i hp.2]
        exact mean_observer_tensor_read j (N i).stress obs (e i) ho (maximal i) T y hy hp.1
      ext q
      have localRead := congrArg (fun t : StrongDual ℝ Fibre => t (back i q)) sum
      have matchRead := congrArg (fun t : StrongDual ℝ Fibre => t q) corrected
      change (part i p)*_+(part i p)*_=(part i p)*_
      rw [←mul_add]
      exact congrArg ((part i p)*·) (localRead.trans matchRead)
    · have zero : part i p=0 := by
        by_contra nz
        exact mem (subset_tsupport (part i) nz)
      simp only [row,rem,zero,zero_smul,zero_add]
  constructor
  · rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ i,(part i p) • integerFeedbackStressRead j (chartTensorField obs T y) :=
        Finset.sum_congr rfl (fun i _ => piece i)
      _ = _ := by rw [←Finset.sum_smul,total p,one_smul]
  · intro i u v
    by_cases mem : p∈tsupport (part i)
    · have hp := sub i mem
      have ps : (e i).symm (R i y)=p := (e i).left_inv hp.1
      have transfer := quarticPacketComponent_chart_transition (e i) obs (maximal i) ho
        (linearStrain (I:=IM) σ F (P i).field) y u v hy hp.1
      have own := strain i (R i y) (inside i hp.2) (J i u) (J i v)
      change _ = (part i p) * (fullRowDemand _ _ _
        (meanObserverStressMap j (N i).stress (J i) (j.symm (symmetricSquareProduct Model u v))))
      rw [mean_observer_stress_product]
      exact transfer.trans (by simpa only [Function.comp_apply,ps] using own)
    · have off : obs.symm y∉tsupport (P i).field := fun h => mem (support i h)
      have zero : part i p=0 := by
        by_contra nz
        exact mem (subset_tsupport (part i) nz)
      have curve := quarticMetricPath_off_support F (P i).field (obs.symm y) off
        (inverseChartTangent obs y u) (inverseChartTangent obs y v)
      rw [deriv_actual_metric_path F (P i).field smoothF (P i).smooth] at curve
      change σ⁻¹ * metricCrossTerm (I:=IM) F (P i).field (obs.symm y)
        (inverseChartTangent obs y u) (inverseChartTangent obs y v) = (part i p)*_
      rw [curve,mul_zero,zero,zero_mul]

/-- The physical sum of the held normal fields has precisely the sum of
the observer row readings as its full stress covector. Symmetrization
commutes with the finite sum even without choosing a material frame. -/
theorem finite_mean_strain_observer {κ : Type*} [Fintype κ]
    (P : κ→QuarticMeanField n M) (F : M→Target) (σ : ℝ)
    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model)
    (y : Model) (A : κ→StrongDual ℝ Fibre)
    (reading : ∀ i,∀ u v : Model,
      quarticPacketComponent obs u v (linearStrain (I:=IM) σ F (P i).field) y =
        A i (j.symm (symmetricSquareProduct Model u v))) :
    integerFeedbackStressRead j (chartTensorField obs
      (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y) = ∑ i,A i := by
  classical
  have strain (u v : Model) :
      chartTensorField obs (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y u v =
        ∑ i,A i (j.symm (symmetricSquareProduct Model u v)) := by
    have fields := (finite_normal_mean_strain Finset.univ P F σ).2 (obs.symm y)
      (inverseChartTangent obs y u) (inverseChartTangent obs y v)
    exact fields.trans (Finset.sum_congr rfl (fun i _ => reading i u v))
  apply mean_stress_read_ext j
  intro u v
  rw [integerFeedbackStressRead_product,strain u v,strain v u]
  have symm : symmetricSquareProduct Model v u = symmetricSquareProduct Model u v := symmetricSquareProduct_comm Model v u
  rw [symm,ContinuousLinearMap.sum_apply]
  ring

/-- After placing the normal mean, its entire deficit in an observing
chart is the sum of the transported projected kernel demands. The same
identity holds at every order of the observer derivatives. -/
theorem finite_measured_remaining_jets {κ : Type*} [Fintype κ]
    (P : κ→QuarticMeanField n M) (T : TensorSection (I:=IM) (M:=M)) (F : M→Target) (σ : ℝ)
    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model)
    (A K : κ→Model→StrongDual ℝ Fibre) (U : Set Model)
    (charged : ∀ y∈U,(∑ i,A i y)+(∑ i,K i y)=integerFeedbackStressRead j (chartTensorField obs T y))
    (read : ∀ y∈U,∀ i,∀ u v : Model,
      quarticPacketComponent obs u v (linearStrain (I:=IM) σ F (P i).field) y =
        A i y (j.symm (symmetricSquareProduct Model u v))) :
    let loss := fun y => integerFeedbackStressRead j (chartTensorField obs T y) -
      integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y)
    let rest := fun y => ∑ i,K i y
    EqOn loss rest U ∧ ∀ m:ℕ,EqOn (iteratedFDerivWithin ℝ m loss U)
      (iteratedFDerivWithin ℝ m rest U) U := by
  intro loss rest
  have eq : EqOn loss rest U := by
    intro y hy
    change _ - _ = ∑ i,K i y
    rw [finite_mean_strain_observer P F σ j obs y (fun i => A i y) (read y hy),←charged y hy]
    abel
  exact ⟨eq,fun m => eq.iteratedFDerivWithin (𝕜:=ℝ) m⟩

/-- The exact residual seen in every material chart after placing a single
smooth partition of normal displacements. -/
def PlacedNormalRemainder {ι₀ : Type*} [Fintype ι₀]
    (F : M→Target) (σ : ℝ)
    (e : ι₀→OpenPartialHomeomorph M Model)
    (N : (i:ι₀)→NormalMeanChart Fibre qFrame F (e i) σ)
    (T : TensorSection (I:=IM) (M:=M)) (center : ι₀→Model) (width : ι₀→ℝ) : Prop :=
    ∃ part : SmoothPartitionOfUnity ι₀ IM M (univ:Set M),∃ P : ι₀→QuarticMeanField n M,
      part.IsSubordinate (fun i => nativeNormalMaterialPatch (e i) (center i) (width i/2)) ∧
      (∀ i,tsupport (P i).field⊆tsupport (part i)) ∧
      (∀ i,∀ z∈(N i).domain,(P i).field ∘ ((e i).symm : Model→M) =ᶠ[𝓝 z]
        fun t => (part i) ((e i).symm t) • (N i).position t) ∧
      ∀ (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let R := fun i => ((e i):M→Model) ∘ (obs.symm:Model→M)
        let K := fun i y => (part i (obs.symm y)) •
          ((fullKernelDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))).comp
            (meanObserverStressMap j (N i).stress (fderiv ℝ (R i) y)))
        let loss := fun y => integerFeedbackStressRead j (chartTensorField obs T y) -
          integerFeedbackStressRead j (chartTensorField obs
            (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y)
        let rest := fun y => ∑ i,K i y
        EqOn loss rest obs.target ∧ ∀ m : ℕ,EqOn (iteratedFDerivWithin ℝ m loss obs.target)
          (iteratedFDerivWithin ℝ m rest obs.target) obs.target

/-- One material partition and one family of placed fields work in all
observing charts. The target and all its derivatives retain precisely
the transported kernel residual of the same weighted charts. -/
theorem finite_placed_mean_residual {ι₀ : Type*} [Fintype ι₀]
    (F : M→Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σ≠0)
    (e : ι₀→OpenPartialHomeomorph M Model) (maximal : ∀ i,e i∈IsManifold.maximalAtlas IM ∞ M)
    (N : (i:ι₀)→NormalMeanChart Fibre qFrame F (e i) σ)
    (T : TensorSection (I:=IM) (M:=M)) (center : ι₀→Model) (width : ι₀→ℝ)
    (cover : ∀ p:M,∃ i,p∈nativeNormalMaterialPatch (e i) (center i) (width i/2))
    (inside : ∀ i,Metric.ball (center i) (width i/2)⊆(N i).domain)
    (forcing : ∀ i,EqOn (N i).forcing
      ((integerFeedbackStressRead (N i).stress) ∘ chartTensorField (e i) T) (Metric.ball (center i) (width i/2))) :
    PlacedNormalRemainder F σ e N T center width := by
  obtain ⟨part,P,sub,supp,germ,reads⟩ :=
    finite_placed_mean_demand F σ smoothF scale e maximal N T center width cover inside forcing
  refine ⟨part,P,sub,supp,germ,?_⟩
  intro j obs ho R K loss rest
  let A := fun i y => (part i (obs.symm y)) •
    ((fullRowDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))).comp
      (meanObserverStressMap j (N i).stress (fderiv ℝ (R i) y)))
  exact finite_measured_remaining_jets P T F σ j obs A K obs.target
    (fun y hy => (reads j obs ho y hy).1) (fun y hy => (reads j obs ho y hy).2)


/-- Simultaneously select the finite physical rooms, their full signed
payments, and the normal mean partition for the smoothed state's actual
forcing. All spatial derivative identities use the same finite fields. -/
theorem finite_reached_mean_residual
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (centers : «ι»→Model) (terminal : Installation.FiniteInstallationFamily.Scale) (small : (terminal:ℝ)≤1)
    (F : M→Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σ≠0)
    (T : TensorSection (I:=IM) (M:=M))
    (slot : M→«ι») (z₀ : M→Model)
    (N : ∀ x : M,NormalMeanChart Fibre qFrame F
        ((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)) σ)
    (stress : ∀ x,(N x).stress=tensor)
    (material : ∀ x,((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)).symm (z₀ x)=x)
    (inside : ∀ x,z₀ x∈(N x).domain)
    (paid : ∀ x,FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r (slot x) (N x) (z₀ x)
      (fun z => centers (slot x)+(terminal:ℝ) • z)
      (integerFeedbackStressRead tensor ∘ chartTensorField
        ((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)) T)) :
    let e := fun x => (TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)
    ∃ I : Finset M,∃ width : M→ℝ,∃ gap>0,
      (∀ x∈I,gap≤width x/2 ∧ FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
        (fields:=fields) (spray:=spray) tensor basis₀ metric coords chart law support r (slot x)
        (N x) (z₀ x) (fun z => centers (slot x)+(terminal:ℝ) • z)
        (integerFeedbackStressRead tensor ∘ chartTensorField (e x) T) (width x)) ∧
      (∀ p:M,∃ x∈I,p∈nativeNormalMaterialPatch (e x) (z₀ x) (width x/2)) ∧
      (∀ m : ℕ,∃ C≥0,∀ x∈I,∀ z∈Metric.closedBall (z₀ x) (width x),∀ k≤m,
        ‖iteratedFDeriv ℝ k (N x).frame z‖≤C ∧ ‖iteratedFDeriv ℝ k (N x).row z‖≤C ∧
        ‖iteratedFDeriv ℝ k (N x).forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k (N x).position z‖≤C) ∧
      PlacedNormalRemainder F σ (fun x:I => e x.val) (fun x:I => N x.val) T
        (fun x:I => z₀ x.val) (fun x:I => width x.val) := by
  classical
  intro e
  let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small
  let demand := fun i => integerFeedbackStressRead tensor ∘ chartTensorField (native.chart i) T
  obtain ⟨I,width,gap,pos,receipts,covers,_,prices⟩ :=
    finite_reached_normal_mean_cover (atlas:=atlas) (names:=names) (fields:=fields) (spray:=spray)
      (g:=g) tensor basis₀ metric coords chart law support r centers terminal small F σ slot z₀ N
      demand material inside paid
  refine ⟨I,width,gap,pos,receipts,covers,prices,?_⟩
  have shrink (x:I) : Metric.ball (z₀ x.val) (width x.val/2) ⊆
      Metric.closedBall (z₀ x.val) (width x.val) := by
    have h := (receipts x.val x.property).1
    exact (Metric.ball_subset_ball (show width x.val/2≤width x.val by linarith)).trans
      Metric.ball_subset_closedBall
  apply finite_placed_mean_residual F σ smoothF scale (fun x:I => e x.val)
    (fun x => native.maximal (slot x.val)) (fun x:I => N x.val) T (fun x:I => z₀ x.val)
    (fun x:I => width x.val)
  · intro p
    obtain ⟨x,hx,atx⟩ := covers p
    exact ⟨⟨x,hx⟩,atx⟩
  · exact fun x => (shrink x).trans (receipts x.val x.property).2.1
  · intro x
    rw [stress x.val]
    exact (receipts x.val x.property).2.2.1.mono (shrink x)

/-- Resolve the remaining whole covector using the actual selected
angular intensities. Their excess away from the kernel is compensated by
the normal coefficient in the same chart. -/
theorem selected_physical_mean_residual {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN) {y : Model} (hy : y∈N.domain)
    (A : PhysicalMeanCover N y hy Θ) (grade : ℕ) (C : ℝ) (T : StrongDual ℝ S₀) :
    let K := fullKernelDemand (N.metric y) (N.row y) T
    let angular := A.leading (A.selected grade C K)
    let excess := angular-K
    let coefficient := (1/2:ℝ) • metricRowCoefficient (N.metric y) (N.row y) excess
    (∀ Q∈(N.row y).ker,excess Q=0) ∧
    (fullRowDemand (N.metric y) (N.row y) T + angular - (2:ℝ) • coefficient.comp (N.row y) = T) := by
  intro K angular excess coefficient
  have zero (Q : S₀) (h : Q∈(N.row y).ker) : excess Q=0 :=
    A.selected_kills_kernel grade C K Q h
  have comp := metricRowCoefficient_comp (N.metric y) (N.positive y hy) (N.row y)
    (N.onto y hy) excess zero
  have whole := (fullDemandParts_exact (N.metric y) (N.positive y hy) (N.row y) (N.onto y hy) T).1
  refine ⟨zero,?_⟩
  apply ContinuousLinearMap.ext
  intro Q
  have slot := congrArg (fun l : StrongDual ℝ S₀ => l Q) comp
  change metricRowCoefficient (N.metric y) (N.row y) excess ((N.row y) Q)=angular Q-K Q at slot
  have sum := congrArg (fun l : StrongDual ℝ S₀ => l Q) whole
  change fullRowDemand (N.metric y) (N.row y) T Q + K Q = T Q at sum
  change fullRowDemand (N.metric y) (N.row y) T Q+angular Q-
    2*((1/2:ℝ)*metricRowCoefficient (N.metric y) (N.row y) excess ((N.row y) Q))=T Q
  rw [slot]
  linarith

/-- Use the paid coordinate collar for the computed angular difference.
The material mask can have support away from the original forcing bump. -/
def materialCollarDifferenceChart
    (N : NormalMeanChart Fibre qFrame F eN σN) (K : Set Model)
    (compact : IsCompact K) (inside : K⊆N.domain) (mask : M→ℝ)
    (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (covered : ∀ z∈N.domain,mask (eN.symm z)≠0→z∈K)
    (difference : Model→StrongDual ℝ Fibre) (smooth : ContDiffOn ℝ ∞ difference N.domain) :
    NormalMeanChart Fibre qFrame F eN σN :=
  let cut := mask ∘ (eN.symm : Model→M)
  { N with
    support := K∩tsupport cut
    compact := compact.inter_right (isClosed_tsupport cut)
    buffered := fun _ hz => inside hz.1
    forcing := fun z => -(cut z • difference z)
    forcingSmooth := (((regular.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas maximal)).contDiffOn.mono N.inside).smul smooth).neg
    vanishes := by
      intro z hz off
      have zero : cut z=0 := by
        by_contra nz
        exact off ⟨covered z hz nz,subset_tsupport cut nz⟩
      rw [zero,zero_smul,neg_zero] }


/-- The entire forcing of the compactly supported normal displacement.
Only one actual mask enters the Leibniz estimate; the uncut covector is
priced on the same observing set and at the same width. -/
theorem materialCollarDifferenceChart_forcingJet
    (N : NormalMeanChart Fibre qFrame F eN σN) (K : Set Model)
    (compact : IsCompact K) (inside : K⊆N.domain) (mask : M→ℝ)
    (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (covered : ∀ z∈N.domain,mask (eN.symm z)≠0→z∈K)
    (w : Model→StrongDual ℝ Fibre) (smooth : ContDiffOn ℝ ∞ w N.domain)
    (J : ℕ) (v : {x:ℝ // 0<x}) (Z : Set Model) (sub : Z⊆N.domain) (W B : ℝ)
    (paidMask : ForcingJet J v N.domain Z (mask ∘ (eN.symm:Model→M)) W)
    (paidDifference : ForcingJet J v N.domain Z w B) :
    ForcingJet J v N.domain Z
      (materialCollarDifferenceChart N K compact inside mask regular maximal covered w smooth).forcing
      ((2:ℝ)^J*W*B) :=
  ForcingJet.neg N.openDomain sub (ForcingJet.product N.openDomain sub paidMask paidDifference)

/-- The affine geometry and the physical tensor pay the uncut difference
first. This exposes the additional exact mask charge on the actual
normal chart with its realized row, frame and support. -/
theorem materialCollarDifferenceChart_zero_price {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (J : ℕ) (v : {x:ℝ // 0<x}) (Z : Set Model) (sub : Z⊆N.domain)
    (B₀ B₁ Bₜ : ℝ) (off : ForcingJet J v N.domain Z (N.zeroMeanOffset A) B₀)
    (response : ForcingJet J v N.domain Z (N.zeroMeanResponse A) B₁)
    (target : ForcingJet J v N.domain Z (chartTensorField eN T.val) Bₜ)
    (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (covered : ∀ z∈N.domain,mask (eN.symm z)≠0→z∈K)
    (W : ℝ) (paidMask : ForcingJet J v N.domain Z (mask ∘ (eN.symm:Model→M)) W) :
    let uncut := N.materialMeanDifference A table T C 0
    let fee := |C| *B₀+(2:ℝ)^J*B₁*(‖integerFeedbackStressRead N.stress‖*Bₜ)
    ∃ data : ForcingJet J v N.domain Z uncut fee,
      ForcingJet J v N.domain Z (materialCollarDifferenceChart N K compact inside mask regular maximal
        covered uncut data.smooth).forcing ((2:ℝ)^J*W*fee) := by
  intro uncut fee
  have data : ForcingJet J v N.domain Z uncut fee :=
    table.zeroDifference_forcingJet_of_offset_response T C J v Z sub B₀ B₁ Bₜ off response target
  exact ⟨data,materialCollarDifferenceChart_forcingJet N K compact inside mask regular maximal
    covered uncut data.smooth J v Z sub W fee paidMask data⟩

/-- The full physical strain for one grade of one material table on its
purchased collar. The displacement has support in the original mask and
the power of the normalization scale is the one in the comparison map. -/
theorem placed_material_table_difference {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (C : ℝ) (grade : ℕ) (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (covered : ∀ z∈N.domain,mask (eN.symm z)≠0→z∈K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0)
    (smooth : ContDiffOn ℝ ∞ (N.materialMeanDifference A table T C grade) N.domain) :
    let delta := N.materialMeanDifference A table T C grade
    let chart := materialCollarDifferenceChart N K compact inside mask regular maximal covered delta smooth
    ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
      (∀ z∈N.domain,P.field ∘ (eN.symm : Model→M) =ᶠ[𝓝 z] chart.position) ∧
      EqOn (integerFeedbackStressRead N.stress ∘ chartTensorField eN
        (linearStrain (I:=IM) σN F P.field)) (fun z=>-(mask (eN.symm z) • delta z)) N.domain := by
  intro delta chart
  obtain ⟨P,hP,germ⟩ := chart.exists_placed maximal
  refine ⟨P,?_,germ,?_⟩
  · apply hP.trans
    rintro _ ⟨z,hz,rfl⟩
    exact native_weight_image_support chart mask ⟨z,⟨hz,hz.2⟩,rfl⟩
  · intro z hz
    have slot (u v : Model) : chartTensorField eN (linearStrain (I:=IM) σN F P.field) z u v =
        -(mask (eN.symm z)*delta z (N.stress.symm (symmetricSquareProduct Model u v))) := by
      let Q := N.stress.symm (symmetricSquareProduct Model u v)
      have kernel : chart.kernelPart z Q ∈ (N.row z).ker := chart.kernelPart_mem hz Q
      have zero := N.materialMeanDifference_kills_kernel A table T C grade z hz _ kernel
      have h := chart.strain (P:=P) maximal smoothF scale hz (germ z hz) u v
      change _ = -(mask (eN.symm z)*delta z Q) - -(mask (eN.symm z)*delta z (chart.kernelPart z Q)) at h
      change delta z (chart.kernelPart z Q)=0 at zero
      simpa only [zero,mul_zero,neg_zero,sub_zero] using h
    change integerFeedbackStressRead N.stress (chartTensorField eN (linearStrain (I:=IM) σN F P.field) z) = _
    apply mean_stress_read_ext N.stress
    intro u v
    rw [integerFeedbackStressRead_product,slot u v,slot v u,symmetricSquareProduct_comm Model v u]
    change (-(mask (eN.symm z)*_)+ -(mask (eN.symm z)*_))/2= -(mask (eN.symm z)*_)
    ring

/-- Transport the local full leading field to every observer. Outside
the support the realized displacement has zero strain, including where
the observing chart has no overlap with the source chart. -/
theorem placed_material_observer
    (F : M→Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M Model) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (j₁ : Fibre≃ₗ[ℝ] SymmetricSquare Model) (U : Set Model) (mask : M→ℝ)
    (support : tsupport P.field⊆tsupport mask)
    (covered : tsupport mask ⊆ e.source∩e ⁻¹' U)
    (leading : Model→StrongDual ℝ Fibre)
    (localEq : ∀ y∈U,integerFeedbackStressRead j₁ (chartTensorField e
        (linearStrain (I:=IM) σ F P.field) y) + mask (e.symm y) • leading y =
        mask (e.symm y) • integerFeedbackStressRead j₁ (chartTensorField e T.val y)) :
    ∀ (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
    obs∈IsManifold.maximalAtlas IM ∞ M →
      let R := (e:M→Model) ∘ (obs.symm:Model→M)
      let cut := mask ∘ (obs.symm:Model→M)
      let total := fun y => integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) σ F P.field) y) + cut y • (leading (R y)).comp
          (meanObserverStressMap j j₁ (fderiv ℝ R y))
      let target := fun y => cut y • integerFeedbackStressRead j (chartTensorField obs T.val y)
      EqOn total target obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
        (iteratedFDerivWithin ℝ k target obs.target) obs.target := by
  intro j obs ho R cut total target
  have equality : EqOn total target obs.target := by
    intro y hy
    let p := obs.symm y
    by_cases active : p∈tsupport mask
    · obtain ⟨he₀,hU⟩ := covered active
      have back : e.symm (R y)=p := e.left_inv he₀
      let B := meanObserverStressMap j j₁ (fderiv ℝ R y)
      have strain := mean_observer_tensor_read j j₁ obs e ho he
        (linearStrain (I:=IM) σ F P.field) y hy he₀
      have trueTarget := mean_observer_tensor_read j j₁ obs e ho he T.val y hy he₀
      apply ContinuousLinearMap.ext
      intro Q
      have s := DFunLike.congr_fun strain Q
      have t := DFunLike.congr_fun trueTarget Q
      change integerFeedbackStressRead j₁ (chartTensorField e (linearStrain (I:=IM) σ F P.field) (R y)) (B Q)=_ at s
      change integerFeedbackStressRead j₁ (chartTensorField e T.val (R y)) (B Q)=_ at t
      change integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) σ F P.field) y) Q+
        mask p*(leading (R y) (B Q)) = mask p*integerFeedbackStressRead j (chartTensorField obs T.val y) Q
      rw [←s,←t]
      have h := DFunLike.congr_fun (localEq (R y) hU) (B Q)
      simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,back] using h
    · have zero : mask p=0 := by
        by_contra nz
        exact active (subset_tsupport mask nz)
      have off : p∉tsupport P.field := fun h=>active (support h)
      have zeroSlot (u v : Model) : chartTensorField obs (linearStrain (I:=IM) σ F P.field) y u v = 0 := by
        have curve := quarticMetricPath_off_support F P.field p off
          (inverseChartTangent obs y u) (inverseChartTangent obs y v)
        rw [deriv_actual_metric_path F P.field smoothF P.smooth] at curve
        change σ⁻¹*metricCrossTerm (I:=IM) F P.field p (inverseChartTangent obs y u) (inverseChartTangent obs y v)=0
        rw [curve,mul_zero]
      have zeroRow : integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) σ F P.field) y)=0 := by
        apply mean_stress_read_ext j
        intro u v
        rw [integerFeedbackStressRead_product,zeroSlot u v,zeroSlot v u]
        simp
      change integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) σ F P.field) y) +
        mask p • _ = mask p • _
      rw [zeroRow,zero,zero_smul,zero_smul,zero_add]
  exact ⟨equality,fun k => equality.iteratedFDerivWithin (𝕜:=ℝ) k⟩

/-- Place the actual smooth zero-grade difference from a prescribed table.
The same full covector identity and its derivatives hold in every
observing chart, including off the material mask. -/
theorem placed_material_table_zero {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN) (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (smooth : ContDiffOn ℝ ∞ (N.materialMeanDifference A table T C 0) N.domain)
    (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (maskSupport : tsupport mask ⊆ eN.source ∩ eN ⁻¹' K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0) :
    let e := eN
    let delta := N.materialMeanDifference A table T C 0
    let leading := N.primaryMeanLeadingOnChart A table T C
    let covered : ∀ z∈N.domain,mask (e.symm z)≠0→z∈K := fun z hz nz => by
      have h := (maskSupport (subset_tsupport mask nz)).2
      change e (e.symm z)∈K at h
      simpa only [e.right_inv (N.inside hz)] using h
    ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
      (∀ z∈N.domain,P.field ∘ (e.symm : Model→M) =ᶠ[𝓝 z]
        (materialCollarDifferenceChart N K compact inside mask regular maximal covered delta smooth).position) ∧
      ∀ (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let R := (e:M→Model) ∘ (obs.symm:Model→M)
        let cut := mask ∘ (obs.symm:Model→M)
        let total := fun y => integerFeedbackStressRead j (chartTensorField obs
          (linearStrain (I:=IM) σN F P.field) y) + cut y • (leading (R y)).comp
            (meanObserverStressMap j N.stress (fderiv ℝ R y))
        let target := fun y => cut y • integerFeedbackStressRead j (chartTensorField obs T.val y)
        EqOn total target obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
          (iteratedFDerivWithin ℝ k target obs.target) obs.target := by
  intro e delta leading covered
  let cut := mask ∘ (e.symm : Model→M)
  obtain ⟨P,support,germ,read⟩ := placed_material_table_difference N A table T C 0 K compact
    inside mask regular maximal covered smoothF scale smooth
  refine ⟨P,support,germ,?_⟩
  apply placed_material_observer F σN smoothF T P e maximal N.stress N.domain mask support
    (fun p hp => ⟨(maskSupport hp).1,inside (maskSupport hp).2⟩) leading
  intro z hz
  have coefficient : leading z-delta z=integerFeedbackStressRead N.stress (chartTensorField e T.val z) := by
    rw [← show N.readGlobalMeanTensor T z=integerFeedbackStressRead N.stress (chartTensorField e T.val z) from
      congrFun (N.readGlobalMeanTensor_eq_fixedStressRead T) z]
    simpa only [leading,NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hz] using
      (N.materialMeanDifference_coefficients A table T C ⟨z,hz⟩).1
  have strain : integerFeedbackStressRead N.stress (chartTensorField e
      (linearStrain (I:=IM) σN F P.field) z)= -(cut z • delta z) := read hz
  change _ + cut z • leading z = cut z • _
  rw [strain,←coefficient,smul_sub]
  abel


/-- The complete positive-grade diagonal on the original material chart.
Outside the domain the value is unused by any placed mask. -/
def materialPositiveTableRow {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (C : ℝ) (a : ℕ) (z : Model) : StrongDual ℝ S₀ :=
  if hz : z∈N.domain then
    let stage := constructedMeanGrade A (fun w=>N.readGlobalMeanTensor T w.val) C table.operator
    table.operator 0 (stage (a+1)).2 ⟨z,hz⟩ +
      ∑ j : Fin (a+1),table.operator (j.val+1) (stage ((a+1)-(j.val+1))).2 ⟨z,hz⟩
  else 0

theorem materialPositiveTableRow_eq {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (C : ℝ) (a : ℕ) (z : Model) (hz : z∈N.domain) :
    materialPositiveTableRow N A table T C a z=N.materialMeanDifference A table T C (a+1) z := by
  simpa only [materialPositiveTableRow,dif_pos hz] using
    (sub_eq_zero.mp ((N.materialMeanDifference_coefficients A table T C ⟨z,hz⟩).2 a))

/-- A single placement cancels the entire signed positive-grade coefficient,
including every lower input grade. The same equality is transported to
every observer, with all derivatives taken there. -/
theorem placed_material_table_succ {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ) (a : ℕ)
    (smooth : ContDiffOn ℝ ∞ (N.materialMeanDifference A table T C (a+1)) N.domain)
    (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (maskSupport : tsupport mask ⊆ eN.source ∩ eN ⁻¹' K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0) :
    let e := eN
    let delta := N.materialMeanDifference A table T C (a+1)
    let diagonal := materialPositiveTableRow N A table T C a
    let covered : ∀ z∈N.domain,mask (e.symm z)≠0→z∈K := fun z hz nz => by
      have h := (maskSupport (subset_tsupport mask nz)).2
      change e (e.symm z)∈K at h
      simpa only [e.right_inv (N.inside hz)] using h
    ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
      (∀ z∈N.domain,P.field ∘ (e.symm : Model→M) =ᶠ[𝓝 z]
        (materialCollarDifferenceChart N K compact inside mask regular maximal covered delta smooth).position) ∧
      ∀ (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let R := (e:M→Model) ∘ (obs.symm:Model→M)
        let cut := mask ∘ (obs.symm:Model→M)
        let total := fun z=>integerFeedbackStressRead j (chartTensorField obs
          (linearStrain (I:=IM) σN F P.field) z) + cut z • (diagonal (R z)).comp
            (meanObserverStressMap j N.stress (fderiv ℝ R z))
        EqOn total 0 obs.target ∧
          ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
            (iteratedFDerivWithin ℝ k (0 : Model→StrongDual ℝ S₀) obs.target) obs.target := by
  intro e delta diagonal covered
  obtain ⟨P,support,germ,reads⟩ := placed_material_table_difference N A table T C (a+1) K compact
    inside mask regular maximal covered smoothF scale smooth
  let zeroTensor : SymmetricTensorSection (I:=IM) (M:=M) := ⟨fun _=>0,fun _=>⟨fun _ _=>rfl⟩⟩
  have zeroRead (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model) (z : Model) :
      integerFeedbackStressRead j (chartTensorField obs zeroTensor.val z)=0 := by
    apply mean_stress_read_ext j
    intro u v
    rw [integerFeedbackStressRead_product]
    change ((0:ℝ)+0)/2=0
    norm_num
  have localRead (z : Model) (hz : z∈N.domain) :
      integerFeedbackStressRead N.stress (chartTensorField e (linearStrain (I:=IM) σN F P.field) z) +
        mask (e.symm z) • diagonal z =
          mask (e.symm z) • integerFeedbackStressRead N.stress (chartTensorField e zeroTensor.val z) := by
    have strain : integerFeedbackStressRead N.stress (chartTensorField e (linearStrain (I:=IM) σN F P.field) z) =
        -(mask (e.symm z) • delta z) := reads hz
    rw [strain,show diagonal z=delta z from materialPositiveTableRow_eq N A table T C a z hz,
      zeroRead,smul_zero,neg_add_cancel]
  refine ⟨P,support,germ,?_⟩
  intro j obs ho R cut total
  have original := (placed_material_observer F σN smoothF zeroTensor P e maximal N.stress N.domain mask support
    (fun p hp => ⟨(maskSupport hp).1,inside (maskSupport hp).2⟩) diagonal localRead j obs ho).1
  have all : EqOn total 0 obs.target := by
    intro z hz
    calc
      total z = cut z • integerFeedbackStressRead j (chartTensorField obs zeroTensor.val z) := original hz
      _ = 0 := by rw [zeroRead,smul_zero]
  exact ⟨all,fun k=>all.iteratedFDerivWithin (𝕜:=ℝ) k⟩

/-- The total normal displacement reads as the sum of its full
constituent stress covectors in any one observing chart. -/
theorem finite_placed_tensor_read {I : Type*} [Fintype I]
    (F : M→Target) (σ : ℝ) (P : I→QuarticMeanField n M)
    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (e : OpenPartialHomeomorph M Model) (y : Model) :
    integerFeedbackStressRead j (chartTensorField e (linearStrain (I:=IM) σ F
      (finiteNormalMean Finset.univ P).field) y) =
      ∑ i,integerFeedbackStressRead j (chartTensorField e (linearStrain (I:=IM) σ F (P i).field) y) := by
  classical
  have forms : chartTensorField e (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y =
      ∑ i,chartTensorField e (linearStrain (I:=IM) σ F (P i).field) y := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.sum_apply]
    exact (finite_normal_mean_strain Finset.univ P F σ).2 (e.symm y)
      (inverseChartTangent e y v) (inverseChartTangent e y w)
  rw [forms,_root_.map_sum]

/-- Use the prescribed physical partition and the tables purchased for
its masks. One finite sum of placed fields leaves exactly the complete
transported leading fields of those tables throughout every observer. -/
theorem finite_placed_material_table_zero {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {I : Type*} [Fintype I]
    (F : M→Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σ≠0)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (e : I→OpenPartialHomeomorph M Model) (maximal : ∀ i,e i∈IsManifold.maximalAtlas IM ∞ M)
    (N : ∀ i,NormalMeanChart S₀ qFrame F (e i) σ)
    (Θ : I→Type*) [∀ i,MeasurableSpace (Θ i)]
    (A : ∀ i,(z:(N i).domain)→PhysicalMeanCover (N i) z.val z.property (Θ i))
    (table : ∀ i,MaterialPrimaryTable (A i))
    (smooth : ∀ i,ContDiffOn ℝ ∞ ((N i).materialMeanDifference (A i) (table i) T C 0) (N i).domain)
    (part : SmoothPartitionOfUnity I IM M (univ:Set M))
    (K : I→Set Model) (compacts : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆(N i).domain)
    (buffers : ∀ i,tsupport (part i)⊆(e i).source ∩ (e i) ⁻¹' K i) :
    let delta := fun i => (N i).materialMeanDifference (A i) (table i) T C 0
    let lead := fun i => (N i).primaryMeanLeadingOnChart (A i) (table i) T C
    let covered : ∀ i,∀ z∈(N i).domain,part i ((e i).symm z)≠0→z∈K i := fun i z hz nz => by
      have h := (buffers i (subset_tsupport (part i) nz)).2
      simpa only [(e i).right_inv ((N i).inside hz)] using h
    ∃ P : I→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (part i)) ∧
      (∀ i z, z∈(N i).domain → (P i).field ∘ ((e i).symm : Model→M) =ᶠ[𝓝 z]
        (materialCollarDifferenceChart (N i) (K i) (compacts i) (inside i) (part i) (part i).contMDiff
          (maximal i) (covered i) (delta i) (smooth i)).position) ∧
      ∀ (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let R := fun i => ((e i):M→Model) ∘ (obs.symm:Model→M)
        let loss := fun y => integerFeedbackStressRead j (chartTensorField obs T.val y) -
          integerFeedbackStressRead j (chartTensorField obs
            (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y)
        let paid := fun y => ∑ i,(part i (obs.symm y)) • ((lead i (R i y)).comp
          (meanObserverStressMap j (N i).stress (fderiv ℝ (R i) y)))
        EqOn loss paid obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k loss obs.target)
          (iteratedFDerivWithin ℝ k paid obs.target) obs.target := by
  classical
  intro delta lead covered
  choose P support germs observed using fun i => placed_material_table_zero (N i) (A i) (table i) T C
    (smooth i) (K i) (compacts i) (inside i) (part i) (part i).contMDiff (maximal i) (buffers i) smoothF scale
  refine ⟨P,support,germs,?_⟩
  intro j obs obsChart R loss paid
  have eq : EqOn loss paid obs.target := by
    intro y hy
    let tar := integerFeedbackStressRead j (chartTensorField obs T.val y)
    let strain := fun i => integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) σ F (P i).field) y)
    let primary := fun i => (part i (obs.symm y)) • ((lead i (R i y)).comp
      (meanObserverStressMap j (N i).stress (fderiv ℝ (R i) y)))
    have localRead (i : I) : strain i+primary i=(part i (obs.symm y)) • tar :=
      (observed i j obs obsChart).1 hy
    have masks : ∑ i,part i (obs.symm y)=1 := by
      simpa only [finsum_fintype] using part.sum_eq_one (mem_univ (obs.symm y))
    have all : (∑ i,strain i)+(∑ i,primary i)=tar := by
      rw [←Finset.sum_add_distrib,Finset.sum_congr rfl (fun i _=>localRead i),←Finset.sum_smul,masks,one_smul]
    change tar-integerFeedbackStressRead j (chartTensorField obs
      (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y)=∑ i,primary i
    rw [finite_placed_tensor_read F σ P j obs y]
    change tar-(∑ i,strain i)=∑ i,primary i
    rw [←all]
    abel
  exact ⟨eq,fun k => eq.iteratedFDerivWithin (𝕜:=ℝ) k⟩

section PlacedSpatialTable

open CriticalEmbedding.Endpoint
variable {Jₛ Pₛ : Type*} [Fintype Jₛ] [NormedAddCommGroup Pₛ] [NormedSpace ℝ Pₛ]
  [FiniteDimensional ℝ Pₛ] [MeasurableSpace Pₛ] [BorelSpace Pₛ] {Kθ : Set Pₛ}
  {Lₛ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {iₛ : «ι»}

/-- Use the same Gaussian family's plans, laws and polarization to buy
the full degree-zero difference and place the compensating displacement.
The identity on the whole observer tensor, including its spatial jets,
uses the very table whose label energies were verified. -/
theorem spatial_table_placed_zero {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (coeff : ∀ j:Jₛ,G.Coefficients j
      ((constructedMeanGrade A (fun z => N.readGlobalMeanTensor T z.val) C (G.table pol).operator 0).2))
    (order : ℕ) (raw : ContDiffOn ℝ ∞ (chartTensorField (Lₛ.chart iₛ) T.val) N.domain)
    (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (maximal : Lₛ.chart iₛ∈IsManifold.maximalAtlas IM ∞ M)
    (maskSupport : tsupport mask ⊆ (Lₛ.chart iₛ).source ∩ (Lₛ.chart iₛ) ⁻¹' K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0) :
    let e := Lₛ.chart iₛ
    let table := G.table pol
    let delta := N.materialMeanDifference A table T C 0
    let leading := N.primaryMeanLeadingOnChart A table T C
    let covered : ∀ z∈N.domain,mask (e.symm z)≠0→z∈K := fun z hz nz => by
      have h := (maskSupport (subset_tsupport mask nz)).2
      change e (e.symm z)∈K at h
      simpa only [e.right_inv (N.inside hz)] using h
    ∃ smooth : ContDiffOn ℝ ∞ delta N.domain,∃ fee≥0,
      (∀ v : {x:ℝ // 0<x},(v:ℝ)≤1→∀ b:ℝ,
        WeightedJetBound order v N.domain (chartTensorField e T.val) b →
        WeightedJetBound order v N.domain delta (fee+‖integerFeedbackStressRead N.stress‖*b)) ∧
      ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
        (∀ z∈N.domain,P.field ∘ (e.symm : Model→M) =ᶠ[𝓝 z]
          (materialCollarDifferenceChart N K compact inside mask regular maximal covered delta smooth).position) ∧
        ∀ (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
          obs∈IsManifold.maximalAtlas IM ∞ M →
          let R := (e:M→Model) ∘ (obs.symm:Model→M)
          let cut := mask ∘ (obs.symm:Model→M)
          let total := fun y => integerFeedbackStressRead j (chartTensorField obs
            (linearStrain (I:=IM) σN F P.field) y) + cut y • (leading (R y)).comp
              (meanObserverStressMap j N.stress (fderiv ℝ R y))
          let target := fun y => cut y • integerFeedbackStressRead j (chartTensorField obs T.val y)
          EqOn total target obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
            (iteratedFDerivWithin ℝ k target obs.target) obs.target := by
  intro e table delta leading covered
  obtain ⟨smooth,fee,nonneg,buy⟩ :=
    G.exists_zero_difference_price_of_chartTensor pol T C coeff order raw
  exact ⟨smooth,fee,nonneg,buy,placed_material_table_zero N A table T C smooth K compact inside
    mask regular maximal maskSupport smoothF scale⟩

/-- At positive degree the same Gaussian table pays its whole uncut
diagonal before the observing width and the final mask are supplied.
All native lower intensities refer to this table's own recursion. -/
theorem spatial_table_positive_cut_price {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ) (grade J : ℕ)
    (coeff : ∀ b : Fin ((grade+1)+1),∀ j,G.Coefficients j
      ((constructedMeanGrade A (fun z=>N.readGlobalMeanTensor T z.val) C (G.table pol).operator
        ((grade+1)-b.val)).2)) :
    let w := N.materialMeanDifference A (G.table pol) T C (grade+1)
    ∃ fee≥0,∀ v : {x:ℝ // 0<x},(v:ℝ)≤1→∀ (Z : Set Model) (sub : Z⊆N.domain),
      ∃ data : ForcingJet J v N.domain Z w fee,
        ∀ (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
          (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
          (maximal : Lₛ.chart iₛ∈IsManifold.maximalAtlas IM ∞ M)
          (covered : ∀ z∈N.domain,mask ((Lₛ.chart iₛ).symm z)≠0→z∈K) (W : ℝ),
          ForcingJet J v N.domain Z (mask ∘ ((Lₛ.chart iₛ).symm:Model→M)) W →
          ForcingJet J v N.domain Z (materialCollarDifferenceChart N K compact inside mask regular maximal
            covered w data.smooth).forcing ((2:ℝ)^J*W*fee) := by
  intro w
  obtain ⟨smooth,fee,nonneg,pay⟩ := G.exists_positive_difference_price pol T C grade coeff J
  refine ⟨fee,nonneg,?_⟩
  intro v hv Z sub
  have data : ForcingJet J v N.domain Z w fee :=
    ⟨smooth,smooth.of_le (by simp),(pay v hv).1,fun k hk z hz=>(pay v hv).2 k hk z (sub hz)⟩
  refine ⟨data,?_⟩
  intro K compact inside mask regular maximal covered W paidMask
  exact materialCollarDifferenceChart_forcingJet N K compact inside mask regular maximal
    covered w data.smooth J v Z sub W fee paidMask data


open GlobalEmbedding.Offline in
/-- The cost for the native volume integral precedes the observing scale and
set. The tensor price is needed only on that set. The returned rows represent
the diagonal of this family's own polarized table. -/
theorem spatial_uncut_zero_on_subset {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (coeff : ∀ j,G.Coefficients j
      ((constructedMeanGrade A (fun z=>N.readGlobalMeanTensor T z.val) C (G.table pol).operator 0).2))
    (order:ℕ) :
    let table := G.table pol
    let f := table.diagonalIntegrand T C 0
    ∃ fee≥0,∀ v:{s:ℝ // 0<s},(v:ℝ)≤1 →
      ∃ rows : MaterialIntegralRows order v N.domain volume f,rows.price=fee ∧
      ∀ (Z : Set Model),Z⊆N.domain → ∀ tensorFee:ℝ,
        ForcingJet order v N.domain Z (chartTensorField (Lₛ.chart iₛ) T.val) tensorFee →
        ForcingJet order v N.domain Z (N.materialMeanDifference A table T C 0)
          (fee+‖integerFeedbackStressRead N.stress‖*tensorFee) := by
  intro table f
  have data (u:Fin (0+1)) (j:Jₛ) : G.Coefficients j
      ((constructedMeanGrade A (fun z=>N.readGlobalMeanTensor T z.val) C table.operator (0-u.val)).2) := by
    simpa only [Nat.zero_sub] using coeff j
  have purchase (k:ℕ) := G.exists_diagonal_rows pol T C 0 data k
  let mean := fun z : Model => ∫ t, f t z
  have meanSmooth : ContDiffOn ℝ ∞ mean N.domain := by
    apply materialIntegral_smooth N.openDomain
    intro k
    obtain ⟨_,_,pay⟩ := (purchase k).2
    obtain ⟨r,_⟩ := pay ⟨1,one_pos⟩ le_rfl
    exact ⟨r⟩
  obtain ⟨fee,nonneg,pay⟩ := (purchase order).2
  refine ⟨fee,nonneg,?_⟩
  intro v hv
  obtain ⟨rows,hr⟩ := pay v hv
  refine ⟨rows,hr,?_⟩
  intro Z sub tensorFee tensorData
  let read := integerFeedbackStressRead N.stress
  let target := read ∘ chartTensorField (Lₛ.chart iₛ) T.val
  have targetEq : N.gradeTarget T 0=target := by
    change N.gradeTarget T 0=integerFeedbackStressRead N.stress ∘ chartTensorField (Lₛ.chart iₛ) T.val
    rw [←N.readGlobalMeanTensor_eq_fixedStressRead T]
    funext z
    simp [NormalMeanChart.gradeTarget]
  have identity : EqOn (N.materialMeanDifference A table T C 0) (fun z=>mean z-target z) N.domain := by
    intro z hz
    simpa only [targetEq] using table.difference_eq_nativeIntegral volume T C 0 (G.table_native pol)
      (purchase order).1 z hz
  have meanJet : ForcingJet order v N.domain Z mean fee := by
    rw [←hr]
    exact ⟨meanSmooth,meanSmooth.of_le (by simp),rows.weighted.1,
      fun k hk z hz => rows.weighted.2 k hk z (sub hz)⟩
  have calcJet := ForcingJet.sub N.openDomain sub meanJet
    (ForcingJet.linear N.openDomain sub read tensorData)
  exact ForcingJet.congr N.openDomain sub calcJet identity

section GridPart

open GlobalEmbedding.Offline IsManifold Installation.NativeAccelerationJets

variable [DecidableEq «ι»] {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀]
  [FiniteDimensional ℝ S₀]
variable (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (offset : «ι»→(CriticalEmbedding.E n))
  (gridWidth : {s:ℝ // 0<s}) (idx : «ι») (cell : Fin n→ℤ)
local notation "chartₚ" => site.chart idx
local notation "gridMaskₚ" => physicalGridMask site.atlas site.center site.scale offset gridWidth idx cell
local notation "gridBodyₚ" => physicalGridSourceBody site.atlas site.center site.scale offset gridWidth idx cell
variable (N : NormalMeanChart S₀ qFrame F (site.chart idx) σN)
  (K : Set (CriticalEmbedding.E n)) (compact : IsCompact K) (inner : K⊆N.domain)
  (part : M→ℝ) (regular : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ part)
  (covered : ∀ z∈N.domain,part ((site.chart idx).symm z)≠0→z∈K)
local notation "bothₚ" => (fun x : M => gridMaskₚ x * part x)
local notation "areaₚ" => ((N.domain∩gridBodyₚ)∩K)
local notation:max "paidChartₚ" w:arg hw:arg => materialCollarDifferenceChart N K compact inner bothₚ
  ((physicalGridMask_smooth site.atlas site.center site.scale offset gridWidth idx cell).mul regular)
  (nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) _ _)
  (fun z hz nz => covered z hz (right_ne_zero_of_mul nz)) w hw

/-- On the intersection of the physical cell and the refinement collar the two
cutoffs have separate prices. Outside that intersection the same forcing vanishes
in a neighborhood, so derivatives of the uncut table are needed only inside. -/
theorem material_grid_part_forcing_price (J : ℕ) (v : {s:ℝ // 0<s})
    (small : (gridWidth:ℝ)≤1) (fit : (v:ℝ)≤gridWidth)
    (w : Model→StrongDual ℝ S₀) (Qprice B : ℝ)
    (paidPart : ForcingJet J v N.domain areaₚ (part ∘ ((chartₚ).symm:Model→M)) Qprice)
    (uncut : ForcingJet J v N.domain areaₚ w B) :
    let W : ℝ := carrierObservationCutoffPrice site.atlas J
    let corrected := paidChartₚ w uncut.smooth
    ForcingJet J v N.domain N.domain corrected.forcing ((2:ℝ)^J*((2:ℝ)^J*W*Qprice)*B) := by
  intro W corrected
  have sub : areaₚ⊆N.domain := fun _ h => h.1.1
  have grid := normalMean_physical_mask_jets site offset gridWidth idx cell J v small fit
    N.domain N.openDomain N.inside
  have localGrid : ForcingJet J v N.domain areaₚ
      (gridMaskₚ ∘ ((chartₚ).symm:Model→M)) W :=
    ⟨grid.smooth,grid.budget.1,grid.budget.2.1,fun k hk z hz => grid.budget.2.2 k hk z (sub hz)⟩
  have both : ForcingJet J v N.domain areaₚ (bothₚ ∘ ((chartₚ).symm:Model→M))
      ((2:ℝ)^J*W*Qprice) := ForcingJet.product N.openDomain sub localGrid paidPart
  have restricted : ForcingJet J v N.domain areaₚ corrected.forcing
      ((2:ℝ)^J*((2:ℝ)^J*W*Qprice)*B) :=
    ForcingJet.neg N.openDomain sub (ForcingJet.product N.openDomain sub both uncut)
  refine ⟨corrected.forcingSmooth,corrected.forcingSmooth.of_le (by simp),restricted.budget.2.1,?_⟩
  intro k hk z hz
  by_cases present : z∈areaₚ
  · exact restricted.budget.2.2 k hk z present
  have vanish : corrected.forcing =ᶠ[𝓝 z] (0 : Model→StrongDual ℝ S₀) := by
    by_cases physical : z∈gridBodyₚ
    · have out : z∉K := fun h => present ⟨⟨hz,physical⟩,h⟩
      filter_upwards [N.openDomain.mem_nhds hz,compact.isClosed.isOpen_compl.mem_nhds out] with a ha hK
      have zero : part ((chartₚ).symm a)=0 := by
        by_contra ne
        exact hK (covered a ha ne)
      change -((gridMaskₚ ((chartₚ).symm a)*part ((chartₚ).symm a)) • w a)=0
      rw [zero,mul_zero,zero_smul,neg_zero]
    · filter_upwards [physicalGridMask_native_germ_off site offset gridWidth idx cell
        (N.inside hz) physical] with a zero
      change gridMaskₚ ((chartₚ).symm a)=0 at zero
      change -((gridMaskₚ ((chartₚ).symm a)*part ((chartₚ).symm a)) • w a)=0
      rw [zero,zero_mul,zero_smul,neg_zero]
  rw [(vanish.iteratedFDeriv ℝ k).eq_of_nhds]
  exact ((ForcingJet.zero (n:=n) (V:=StrongDual ℝ S₀) (N:=J) (ell:=v)
    (U:=N.domain) (Z:=N.domain)).budget.2.2 k hk z hz).trans restricted.budget.2.1

/-- Place the one displacement for the actual material table. Its support is
in both physical masks. Each subsequent velocity estimate uses the same field,
native frame and grade, even if the refinement meets only part of the grid cell. -/
theorem placed_grid_part_material_table {Θ₀ : Type*} [MeasurableSpace Θ₀]
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ₀) (table : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (scalar : ℝ) (grade : ℕ)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (nonzero : σN≠0)
    (smooth : ContDiffOn ℝ ∞ (N.materialMeanDifference A table T scalar grade) N.domain) :
    let w := N.materialMeanDifference A table T scalar grade
    let corrected := paidChartₚ w smooth
    let cols := fun (j:Fin qFrame) (z:Model) => N.frame z (EuclideanSpace.single j 1)
    let Fc := F ∘ ((chartₚ).symm:Model→M)
    ∃ P : QuarticMeanField n M, tsupport P.field⊆tsupport gridMaskₚ∩tsupport part ∧
      (∀ z∈N.domain,P.field ∘ ((chartₚ).symm:Model→M) =ᶠ[𝓝 z] corrected.position) ∧
      EqOn (integerFeedbackStressRead N.stress ∘ chartTensorField chartₚ
        (linearStrain (I:=IM) σN F P.field))
        (fun z=>-((gridMaskₚ ((chartₚ).symm z)*part ((chartₚ).symm z)) • w z)) N.domain ∧
      ∀ (J:ℕ) (v:{s:ℝ // 0<s}), (gridWidth:ℝ)≤1 → (v:ℝ)≤gridWidth →
      ∀ Qprice B upper lower frame : ℝ,∀ row:Fin qFrame→ℝ,0<lower →
      ForcingJet (J+1) v N.domain areaₚ (part ∘ ((chartₚ).symm:Model→M)) Qprice →
      ForcingJet (J+1) v N.domain areaₚ w B →
      (∀ j, ContDiffOn ℝ ∞ (normalizedNormalShapeRow σN Fc (cols j)) N.domain) →
      (∀ z∈N.domain, normalRowEntryMap σN Fc cols z ∈ FirstJetClass.firstJets upper lower) →
      (∀ j, WeightedJetBound (J+1) v N.domain (normalizedNormalShapeRow σN Fc (cols j)) (row j)) →
      JetBudget (J+1) v N.domain N.domain N.frame frame →
      let W : ℝ := carrierObservationCutoffPrice site.atlas (J+1)
      let rawFee := (2:ℝ)^(J+1)*((2:ℝ)^(J+1)*W*Qprice)*B
      ∃ cost : RealizedNormalMean.SourcePrices corrected J v,
        cost.upper=upper ∧ cost.lower=lower ∧ cost.frame=frame ∧ cost.row=row ∧
        cost.forcing=‖normalMeanStressReader N.stress‖*rawFee ∧
        ForcingJet J v N.domain N.domain (fderiv ℝ (P.field ∘ ((chartₚ).symm:Model→M)))
          (cost.positionPrice corrected/(v:ℝ)) := by
  intro w corrected cols Fc
  have bothReg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ bothₚ := (physicalGridMask_smooth site.atlas site.center site.scale offset gridWidth idx cell).mul regular
  have maxChart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) (site.center idx) site.scale
  have bothCovered (z:Model) (hz:z∈N.domain) (non:bothₚ ((chartₚ).symm z)≠0) : z∈K :=
    covered z hz (fun null => non (by simp only [null,mul_zero]))
  obtain ⟨P,support,germ,strain⟩ := placed_material_table_difference N A table T scalar grade K compact
    inner bothₚ bothReg maxChart bothCovered smoothF nonzero smooth
  have maskSub : tsupport bothₚ⊆tsupport gridMaskₚ∩tsupport part := by
    apply closure_minimal _ ((isClosed_tsupport gridMaskₚ).inter (isClosed_tsupport part))
    intro x hx
    change gridMaskₚ x*part x≠0 at hx
    exact ⟨subset_tsupport gridMaskₚ (fun h => hx (by rw [h,zero_mul])),
      subset_tsupport part (fun h => hx (by rw [h,mul_zero]))⟩
  refine ⟨P,support.trans maskSub,germ,strain,?_⟩
  intro J v small fit Qprice B upper lower frame row lowerPos qjet uncut shape guard rows frameJet W rawFee
  have charge : ForcingJet (J+1) v N.domain N.domain corrected.forcing rawFee :=
    material_grid_part_forcing_price site offset gridWidth idx cell N K compact inner part regular
      covered (J+1) v small fit w Qprice B qjet uncut
  let reader := normalMeanStressReader N.stress
  have read := ForcingJet.neg N.openDomain (Set.Subset.rfl : N.domain⊆N.domain)
    (ForcingJet.linear N.openDomain (Set.Subset.rfl : N.domain⊆N.domain) reader charge)
  let cost : RealizedNormalMean.SourcePrices corrected J v := {
    upper:=upper,lower:=lower,forcing:=‖reader‖*rawFee,frame:=frame,row:=row,positive:=lowerPos,
    shape:=shape,classBound:=guard,rowJets:=rows,forcingJets:=⟨read.budget.2.1,read.budget.2.2⟩,
    frameJets:=frameJet }
  have kills (z:Model) (hz:z∈corrected.domain) (a:S₀) (ha:a∈(corrected.row z).ker) :
      corrected.forcing z a=0 := by
    change -((gridMaskₚ ((chartₚ).symm z)*part ((chartₚ).symm z))*w z a)=0
    rw [show w z a=0 from N.materialMeanDifference_kills_kernel A table T scalar grade z hz a ha,mul_zero,neg_zero]
  exact ⟨cost,rfl,rfl,rfl,rfl,rfl,RealizedNormalMean.placed_native_velocity corrected cost P kills germ⟩

/-- Grade zero of a polarized Gaussian family. The displacement is placed before
the derivative order or observing width is chosen. At each order its native-volume
rows pay the uncut diagonal, with the physical tensor measured only on the common
observation body. Both cutoff prices then enter the same displacement estimate. -/
theorem spatial_grid_part_zero_velocity
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=site) (i:=idx) A Jₛ)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (scalar:ℝ)
    (coeff : ∀ j,G.Coefficients j
      ((constructedMeanGrade A (fun z=>N.readGlobalMeanTensor T z.val) scalar (G.table pol).operator 0).2))
    (smoothTensor : ContDiffOn ℝ ∞ (chartTensorField chartₚ T.val) N.domain)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (nonzero : σN≠0) :
    let table := G.table pol
    let w := N.materialMeanDifference A table T scalar 0
    let cols := fun (j:Fin qFrame) (z:Model) => N.frame z (EuclideanSpace.single j 1)
    let Fc := F ∘ ((chartₚ).symm:Model→M)
    ∃ smooth : ContDiffOn ℝ ∞ w N.domain,let corrected := paidChartₚ w smooth
    ∃ P : QuarticMeanField n M, tsupport P.field⊆tsupport gridMaskₚ∩tsupport part ∧
      (∀ z∈N.domain,P.field ∘ ((chartₚ).symm:Model→M) =ᶠ[𝓝 z] corrected.position) ∧
      EqOn (integerFeedbackStressRead N.stress ∘ chartTensorField chartₚ
        (linearStrain (I:=IM) σN F P.field))
        (fun z=>-((gridMaskₚ ((chartₚ).symm z)*part ((chartₚ).symm z)) • w z)) N.domain ∧
      ∀ J:ℕ,∃ diagonalFee≥0,∀ v:{s:ℝ // 0<s},(gridWidth:ℝ)≤1 → (v:ℝ)≤gridWidth →
        ∃ rows : MaterialIntegralRows (J+1) v N.domain volume (table.diagonalIntegrand T scalar 0),
          rows.price=diagonalFee ∧ ∀ Qprice tensorFee upper lower frame : ℝ,∀ row:Fin qFrame→ℝ,0<lower →
          ForcingJet (J+1) v N.domain areaₚ (part ∘ ((chartₚ).symm:Model→M)) Qprice →
          ForcingJet (J+1) v N.domain areaₚ (chartTensorField chartₚ T.val) tensorFee →
          (∀ j,ContDiffOn ℝ ∞ (normalizedNormalShapeRow σN Fc (cols j)) N.domain) →
          (∀ z∈N.domain,normalRowEntryMap σN Fc cols z ∈ FirstJetClass.firstJets upper lower) →
          (∀ j,WeightedJetBound (J+1) v N.domain (normalizedNormalShapeRow σN Fc (cols j)) (row j)) →
          JetBudget (J+1) v N.domain N.domain N.frame frame →
          let B := diagonalFee+‖integerFeedbackStressRead N.stress‖*tensorFee
          let W : ℝ := carrierObservationCutoffPrice site.atlas (J+1)
          let charge := (2:ℝ)^(J+1)*((2:ℝ)^(J+1)*W*Qprice)*B
          ∃ cost : RealizedNormalMean.SourcePrices corrected J v,
            cost.upper=upper ∧ cost.lower=lower ∧ cost.frame=frame ∧ cost.row=row ∧
            cost.forcing=‖normalMeanStressReader N.stress‖*charge ∧
            ForcingJet J v N.domain N.domain (fderiv ℝ (P.field ∘ ((chartₚ).symm:Model→M)))
              (cost.positionPrice corrected/(v:ℝ)) := by
  intro table w cols Fc
  have smooth := (G.exists_zero_difference_price_of_chartTensor pol T scalar coeff 0 smoothTensor).1
  refine ⟨smooth,?_⟩
  intro corrected
  obtain ⟨P,supp,germ,strain,placement⟩ := placed_grid_part_material_table site offset gridWidth idx cell
    N K compact inner part regular covered A table T scalar 0 smoothF nonzero smooth
  refine ⟨P,supp,germ,strain,?_⟩
  intro J
  obtain ⟨fee,nonneg,price⟩ := spatial_uncut_zero_on_subset N A G pol T scalar coeff (J+1)
  refine ⟨fee,nonneg,?_⟩
  intro v small fit
  obtain ⟨rows,same,tableData⟩ := price v (fit.trans small)
  refine ⟨rows,same,?_⟩
  intro Qprice tensorFee upper lower frame row pos qjet raw geometry classBound rowJets frameJets B W charge
  have body : areaₚ⊆N.domain := fun _ hz=>hz.1.1
  exact placement J v small fit Qprice B upper lower frame row pos qjet
    (tableData areaₚ body tensorFee raw) geometry classBound rowJets frameJets

/-- Read the actual square partition in every chart of the physical grid.
After the partition and compact observation bodies are fixed, one scale pays all
refinement derivatives. The physical grid mask keeps its original atlas price at
every admissible grid spacing. The refined masks sum to that same mask in every
derivative order on the solving domain. -/
theorem finite_refined_physical_mask_jets {I : Type*} [Fintype I]
    (P : SmoothPartitionOfUnity I IM M (univ:Set M)) (sourceChart : I→OpenPartialHomeomorph M Model)
    (source : ∀ j,tsupport (P j:M→ℝ)⊆(sourceChart j).source)
    (tested : «ι»→Set Model) (closed : ∀ i,IsCompact (tested i))
    (inTarget : ∀ i,tested i⊆(site.chart i).target) (J:ℕ) :
    let Q := materialSquarePartition P
    ∃ late>0,∀ (i:«ι») (o:«ι»→Model) (b₁:{s:ℝ // 0<s}) (m₁:Fin n→ℤ)
      (v:{s:ℝ // 0<s}),(b₁:ℝ)≤1 → (v:ℝ)≤b₁ → (v:ℝ)≤late →
      ∀ (O Z:Set Model),IsOpen O → O⊆(site.chart i).target → Z⊆O∩tested i →
      let e := site.chart i
      let «π» := physicalGridMask site.atlas site.center site.scale o b₁ i m₁
      let cut := «π» ∘ (e.symm:Model→M)
      let part := fun j => (Q j:M→ℝ) ∘ (e.symm:Model→M)
      let cellWeight := fun j z => cut z * part j z
      let W : ℝ := carrierObservationCutoffPrice site.atlas J
      (∀ j,ForcingJet J v O Z (part j) 1 ∧ ForcingJet J v O Z (cellWeight j) ((2:ℝ)^J*W)) ∧
      (∀ z,∑ j,cellWeight j z=cut z) ∧
      ∀ k z,z∈O → ∑ j,iteratedFDeriv ℝ k (cellWeight j) z=iteratedFDeriv ℝ k cut z := by
  classical
  intro Q
  have supp (j:I) : tsupport (Q j:M→ℝ)⊆(sourceChart j).source := by
    simpa only [Q,materialSquarePartition_tsupport] using source j
  have atlasChart (i:«ι») : site.chart i∈IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have estimate (i:«ι») : ∃ B>0,∀ (z:Model),z∈tested i → ∀ j:I,∀ k≤J,
      ‖iteratedFDeriv ℝ k ((Q j:M→ℝ) ∘ ((site.chart i).symm:Model→M)) z‖≤B := by
    obtain ⟨back,_,_,_,prices⟩ := material_partition_observer_jets Q sourceChart supp
      (site.chart i) (atlasChart i)
    obtain ⟨B,pos,price⟩ := prices (tested i) (closed i) (inTarget i) J
    exact ⟨B,pos,fun z hz j k hk => by simpa only [back j] using price z hz j k hk⟩
  choose B Bpos price using estimate
  let total := 1+∑ i,B i
  have positive : 0<total := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (Bpos i).le)
  refine ⟨min 1 (1/total),lt_min zero_lt_one (one_div_pos.mpr positive),?_⟩
  intro i o b₁ m₁ v small fit width O Z op inside testedZ e «π» cut part cellWeight W
  have grid := normalMean_physical_mask_jets site o b₁ i m₁ J v small fit O op inside
  have sub : Z⊆O := fun _ hz => (testedZ hz).1
  have gridPrice : ForcingJet J v O Z cut W :=
    ⟨grid.smooth,grid.budget.1,grid.budget.2.1,fun k hk z hz => grid.budget.2.2 k hk z (sub hz)⟩
  have one : (v:ℝ)≤1 := width.trans (min_le_left _ _)
  have vb : (v:ℝ)*total≤1 := (le_div_iff₀ positive).mp (width.trans (min_le_right _ _))
  have btotal : B i≤total := (Finset.single_le_sum (fun j _ => (Bpos j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  have regularPart (j:I) : ContDiffOn ℝ ∞ (part j) O :=
    (((Q j).contMDiff).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (atlasChart i))).contDiffOn.mono inside
  have partFee (j:I) : ForcingJet J v O Z (part j) 1 := by
    refine ⟨regularPart j,(regularPart j).of_le (by simp),zero_le_one,?_⟩
    intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (Q.nonneg j (e.symm z))]
      exact Q.le_one j (e.symm z)
    | succ l =>
      have power : (v:ℝ)^(l+1)≤(v:ℝ) := by
        simpa only [pow_one] using
          (pow_le_pow_of_le_one v.property.le one (Nat.succ_le_succ (Nat.zero_le l)))
      exact (mul_le_mul power ((price i z (testedZ hz).2 j _ hk).trans btotal)
        (norm_nonneg _) v.property.le).trans vb
  have totalMask (z:Model) : ∑ j,cellWeight j z=cut z := by
    change ∑ j,cut z * Q j (e.symm z)=cut z
    rw [←Finset.mul_sum]
    have unity : ∑ j,Q j (e.symm z)=1 := by
      simpa only [finsum_fintype] using Q.sum_eq_one (Set.mem_univ (e.symm z))
    rw [unity,mul_one]
  refine ⟨fun j => ⟨partFee j,?_⟩,totalMask,?_⟩
  · simpa only [mul_one] using (ForcingJet.product op sub gridPrice (partFee j))
  · intro k z hz
    have regs (j:I) (_:j∈(Finset.univ:Finset I)) : ContDiffAt ℝ k (cellWeight j) z :=
      ((grid.smooth.mul (regularPart j)).contDiffAt (op.mem_nhds hz)).of_le (by simp)
    rw [←iteratedFDeriv_fun_sum_apply regs,show (fun y => ∑ j,cellWeight j y)=cut from funext totalMask]


end GridPart

end PlacedSpatialTable
end RealizedRowPart
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
