import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory
import CriticalEmbedding.Coefficients.NativeOriginalMaterialSpectralRoom
import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature
import CriticalEmbedding.Endpoint.FixedMomentPrimary
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Convergence.PhysicalPacketTransitions
import GlobalEmbedding.Paper.SmoothSymmetricSquareTransport
import GlobalEmbedding.Paper.SymmetricSquareMapProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The stress operator and full spatial first jet of the comparison
map used in a physical transfer block, measured in the original polar
frame. The argument uses the fixed two-column allowance. -/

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
local instance shapeMeasuredRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
local instance shapeMeasuredSqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
local instance shapeMeasuredCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

theorem measuredPairDistance {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (v w : X × Y) {r : ℝ} :
    _root_.Dist.dist v w ≤ r ↔ ‖v.1 - w.1‖ ≤ r ∧ ‖v.2 - w.2‖ ≤ r := by
  change max (_root_.Dist.dist v.1 w.1) (_root_.Dist.dist v.2 w.2) ≤ r ↔ _
  rw [max_le_iff, dist_eq_norm v.1 w.1, dist_eq_norm v.2 w.2]

theorem measuredOperatorBall {X : Type*} [NormedAddCommGroup X]
    {x y : X} {r : ℝ} : x ∈ Metric.ball y r ↔ ‖x-y‖ < r := by
  rw [Metric.mem_ball, dist_eq_norm x y]

theorem measuredOperatorDistance {X : Type*} [NormedAddCommGroup X]
    {x y : X} {r : ℝ} : _root_.Dist.dist x y ≤ r ↔ ‖x-y‖ ≤ r := by
  rw [dist_eq_norm x y]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
local instance shapeMeasuredOldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
local instance shapeMeasuredOldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
local instance shapeMeasuredOldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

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
abbrev smoothedRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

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

abbrev smoothedWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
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

local instance shapeMeasuredNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels innerDebitₚ
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
abbrev smoothedChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation:max "pull" i:arg => smoothedChartPull atlas i
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» innerDebitₚ z m raw ε copyWeightsₚ
  (pull i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData pulseTableₚ (pull i)) (terminalDebitChartData innerDebitₚ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (preterminalMapₚ ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget Installation.PulseStageMetricBudget
abbrev smoothedAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (ratio oldCap : ℝ) (c : CriticalEmbedding.E n')
    (r : FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    t := ratio, eOld := oldCap, center := c,scale := r,μ := μ,C := held,
    domain := (fun y => c+(r:ℝ) • y) ⁻¹' U,observations := (fun y => c+(r:ℝ) • y) ⁻¹' K}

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
local instance shapeMeasuredSprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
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

/-- The actual smoothed pair is formed with the native transfer atlas
of this same chart center and absolute terminal scale. -/
def OriginalSmoothedShapeAt (a : M) (centers : «ι»→Model) (start : Local)
    (small : (terminalWidth:ℝ)≤1) (stage : ℕ) (state : State) (radius : ℝ) : Prop :=
  let i := rooms.chart a
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i (w.point)
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let D₀ := originalTransferDemand g (installedPosition Fout state.position σ) σ state.amplitude
  let nativeAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  let pair := smoothedCorrectionPair (blocks.block stage).grade β nativeAtlas.part nativeAtlas.chart nativeAtlas.cutoff state.position D₀
  let Fbar := installedPosition Fout pair.1 σ
  let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
  let fbar := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
  let moved := carrierTransportedFrame f₀ fbar (terminalCarrierFrame w frame)
  let shape := physicalMaterialShapeRow material w.μ fbar moved (terminalHeldStrength frame w.C)
  let model := terminalModelShape material w frame
  ∀ y∈V,∀ target : Shape × (Model →L[ℝ] Shape),
    _root_.Dist.dist (physicalShapeJetAt model y) target≤radius/4 →
    _root_.Dist.dist (physicalShapeJetAt shape y) target<radius

/-- On a true preselected polar room every native point in the working
set belongs to the observation set used to buy the reference jet. -/
theorem polar_native_room_observed (a : M) (centers : «ι»→Model) (e : Installation.FiniteInstallationFamily.Scale) :
    let i := rooms.chart a
    (fun y : Model => centers i+(e:ℝ) • y) ⁻¹' roomBase a ⊆ atlas.observationSet centers e i := by
  intro i y hy
  have hr := rooms.positive a
  have room : centers i+(e:ℝ) • y∈Metric.closedBall (atlas.chart i a) (rooms.radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (show rooms.radius a/8≤rooms.radius a by linarith) hy)
  have cutoff := (rooms.supported a _ room).2.1
  change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) e)
  rw [nativeOuterCutoff_tsupport]
  exact subset_tsupport _ (cutoff.trans_ne one_ne_zero)

include hh in
/-- The low state norm and the entered amplitude pay the actual
smoothing kernel. The physical and native versions of the pair agree
before either its tensor or its map is used. -/
theorem funded_smoothed_shape_on_state (a : M) (centers : «ι»→Model) (start : Local)
    (small : (terminalWidth:ℝ)≤1) (μpos : 0<αt) (μone : αt≤1)
    (radius cap₂ guard : ℝ) (pos : 0<guard) (guarded : guard≤cap₂)
    (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas material radius cap₂)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (metric : CurrentPhysicalEllipticity g Fout)
    (reference : NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout)
    (stage : ℕ) (state : State) (budget : ℕ→ℝ)
    (entered : state.amplitude≤finiteExitCap atlas blocks budget guard pos stage)
    (low : ‖state.low atlas centers terminalWidth‖≤guard) :
    let i := rooms.chart a
    OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
    OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      material i a (centers i) start radius →
    OriginalSmoothedShapeAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      material blocks a centers start small stage state radius := by
  intro i columnsAt jetAt
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i (w.point)
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let demand := originalTransferDemand g (installedPosition Fout state.position σ) σ state.amplitude
  let nativeAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  have paid := physicalUniformThreshold_buffer atlas blocks.block budget guard pos stage state.positive
    (entered.trans (finiteExitCap_le_uniform atlas blocks budget guard pos stage)) state.width_pos state.width_le_one
  have nativeEq := smoothedCorrectionPair_eq_physical atlas centers terminalWidth (blocks.block stage).grade
    (show 0<β from paid.1) state.position demand
  have obs : V⊆atlas.observationSet centers terminalWidth i :=
    polar_native_room_observed (U:=U) rooms a centers terminalWidth
  have op : IsOpen V := Metric.isOpen_ball.preimage
    (continuous_const.add (continuous_const.smul continuous_id))
  let native := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
  have baseJets (y : Model) (hy : y∈V) :
      ‖iteratedFDeriv ℝ 2 native y‖≤2 ∧ ‖iteratedFDeriv ℝ 3 native y‖≤2 := by
    obtain ⟨two,three⟩ := reference i y (obs hy)
    exact ⟨two.trans (by norm_num),three.trans (by norm_num)⟩
  have useRoom := early centers terminalWidth small αt μpos μone Fout state.position smooth state.smooth
    metric.relative (low.trans guarded) (blocks.block stage).grade β paid.1 paid.2.2 demand i V op obs
    baseJets (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C) columnsAt
  intro _ w₁ V₁ working localFrame width' nativeSlope demand' G' pair Fbar f₀ fbar moved shape model y hy target inside
  have reached := jetAt y hy
  have claim := useRoom y hy reached.1 target (reached.2.2.2 target inside).le
  dsimp only [shape,moved,fbar,Fbar,pair,G',demand',width',nativeSlope]
  rw [nativeEq]
  exact claim


/-- The analytic budget refined at a fixed center works for every
state there. It simultaneously controls the demand tables and all the
smoothed normal rows on the polar cover of the same installed map. -/
def OriginalRefinedShapeStates
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard)
    (starts : «ι»→Model→Local) (L α₀ radius : ℝ) : Prop :=
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,
    ∃ budget : ℕ→ℝ,(∀ j,0<budget j ∧ budget j≤requestCaps j) ∧ budget 0=requestCaps 0 ∧
    installedQuarticAmplitude atlas blocks budget guard positive=
      installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
    EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
    ∀ j (state : State),PhysicalIterationStandard atlas centers terminalWidth small blocks.block g
      Fout ((terminalWidth:ℝ)*αt) j state →
      state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
      state.amplitude≤finiteExitCap atlas blocks budget guard positive j →
      ‖state.low atlas centers terminalWidth‖≤guard →
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ guard j state ∧
      ∀ a∈rooms.centers,
        OriginalSmoothedShapeAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
          (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
          material blocks a centers (starts (rooms.chart a) (centers (rooms.chart a))) small j state radius

include hh in
theorem original_refined_shape_states
    (requestCaps : ℕ→ℝ) (fundedInitial : ∀ j,0<requestCaps j) (guard : ℝ) (positive : 0<guard)
    (starts : «ι»→Model→Local) (L α₀ radius cap₂ : ℝ)
    (μpos : 0<αt) (μone : αt≤1) (guarded : guard≤cap₂)
    (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas material radius cap₂)
    (heightOk : OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies))
    (entrance : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=blocks) (analytic:=requestCaps) (hα:=fundedInitial) (guard:=guard) (hg:=positive))
    (first : OriginalInstalledFirstTable (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
      (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive))
    (analyticAt : OriginalMeasuredAnalyticAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (guard:=guard) (hg:=positive) L α₀)
    (allRooms : ∀ a∈rooms.centers,∀ center : Model,
      let i := rooms.chart a
      let win := starts i center
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center win ∧
      OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
        material i a center win radius) :
    OriginalRefinedShapeStates (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      material blocks requestCaps guard positive starts L α₀ radius := by
  intro centers
  obtain ⟨small,budget,paid,atZero,same,refTables,buy⟩ := analyticAt centers
  obtain ⟨_,_,_,elliptic,_,_⟩ := entrance centers
  refine ⟨small,budget,paid,atZero,same,refTables,?_⟩
  intro j state standard requestCaps₀ entered low
  refine ⟨buy j state standard requestCaps₀ entered low,?_⟩
  intro a ha
  let i := rooms.chart a
  obtain ⟨cols,jet⟩ := allRooms a ha (centers i)
  exact funded_smoothed_shape_on_state (place:=place) (hh:=hh) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (spray:=spray)
    (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (cap:=cap) (fund:=fund) (τ:=τ) (terminalWidth:=terminalWidth)
    material blocks a centers (starts i (centers i)) small μpos μone radius cap₂ guard positive
    guarded early heightOk.1 elliptic (first centers).1 j state budget entered low cols jet


section OriginalFrozenTarget

/-- The comparison operator uses the same smoothed pair as the physical
iteration, with the carried frame transported from its installed map. -/
def originalSmoothedPolarOperator (a : M) (centers : «ι»→Model) (start : Local)
    (small : (terminalWidth:ℝ)≤1) (stage : ℕ) (state : State) : Model→Shape :=
  let i := rooms.chart a
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i (w.point)
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let demand := originalTransferDemand g (installedPosition Fout state.position σ) σ state.amplitude
  let nativeAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  let pair := smoothedCorrectionPair (blocks.block stage).grade β nativeAtlas.part
    nativeAtlas.chart nativeAtlas.cutoff state.position demand
  let Fbar := installedPosition Fout pair.1 σ
  let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
  let fbar := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
  let moved := carrierTransportedFrame f₀ fbar (terminalCarrierFrame w frame)
  physicalMaterialShapeRow material w.μ fbar moved (terminalHeldStrength frame w.C)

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

include hh in
/-- The complete jet estimate is evaluated at the exact physical point
and consumed by the already purchased smoothing comparison. -/
theorem funded_polar_smoothed_target
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (x : M) :
    ∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
      let i := rooms.chart a
      let e := extChartAt IM (chart i)
      let validCutoff : tsupport (atlas.cutoff i)⊆e.target := by
        simpa only [←charts i] using atlas.supportCutoff i
      let rates := fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
        smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
        (originalCutoffBody_compact atlas chart i validCutoff)
        (originalCutoffBody_source atlas chart i validCutoff)
      let fee := completePacketOutputBound bCount ((2*n-1)-n) *
        (rates.1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
          (terminalWidth:ℝ)*(seeds.framePrice href immRef chart charts a)*rates.2)
      ∃ hy : centers i+(terminalWidth:ℝ) • y∈e.target,
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧ e.symm (centers i+(terminalWidth:ℝ) • y)=x ∧
        atlas.chart i x∈roomBase a ∧
        ∀ (start : Local) (small : (terminalWidth:ℝ)≤1) (stage : ℕ) (state : State) (radius : ℝ),
          shapeAt₀ terminalWidth a centers start small stage state radius →
          fee≤radius/4 →
          _root_.Dist.dist (physicalShapeJetAt (smoothed₀ terminalWidth a centers start small stage state) y)
            (originalModel₀ terminalWidth i a (centers i) y,
              originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<radius := by
  obtain ⟨a,member,supply⟩ := funded_polar_complete_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ href solve hs rangeχ marked immRef rad geom rot hd hflag hsite smoothWeight chart charts x
  refine ⟨a,member,?_⟩
  intro centers
  obtain ⟨y,hy,value,physical,inside,serve⟩ := supply centers
  refine ⟨y,hy,value,physical,inside,?_⟩
  intro start small stage state radius actual paid
  have native_inside :
      y∈(funded (rooms.chart a) (centers (rooms.chart a)) start).point ⁻¹' roomBase a := by
    change centers (rooms.chart a)+(terminalWidth:ℝ) • y∈roomBase a
    rw [value]
    exact inside
  exact actual y native_inside _ (((serve start).1).trans paid)

/-- Pay the complete output error at one fixed ratio. Its definition uses only the original cutoff atlas, before the
polar frame derivative price contributes to the absolute width bound. -/
theorem original_smoothed_target_width
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (radius : ℝ) (positive : 0<radius) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun h x => (fields.2.1 h x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 validCutoff
      outputPrice (radius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧ ∃ last>0,∀ e : Installation.FiniteInstallationFamily.Scale,(e:ℝ)/(pulseWidth:ℝ)<early.choose → (e:ℝ)<last →
      ∀ x : M,∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
        let i := rooms.chart a
        centers i+(e:ℝ) • y=atlas.chart i x ∧
          (extChartAt IM (chart i)).symm (centers i+(e:ℝ) • y)=x ∧
          ∀ (start : Local) (small : (e:ℝ)≤1) (stage : ℕ) (state : State),
            shapeAt₀ e a centers start small stage state radius →
            _root_.Dist.dist (physicalShapeJetAt (smoothed₀ e a centers start small stage state) y)
              (originalModel₀ e i a (centers i) y,
                originalFast₀ e basis₀ (chart i) a (centers i) y)<radius := by
  intro validCutoff outputPrice early
  obtain ⟨last,lastPositive,pay⟩ := early.choose_spec.2 rooms.centers rooms.chart
    (seeds.framePrice href immRef chart charts)
    (fun a _ => (seeds.framePrice_pos href immRef chart charts a).le)
  refine ⟨early.choose_spec.1,last,lastPositive,?_⟩
  intro e ratio narrow x
  obtain ⟨a,member,supply⟩ := funded_polar_smoothed_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e) (blocks:=blocks)
    tensor basis₀ href solve hs rangeχ marked immRef rad geom rot hd hflag hsite
    smoothWeight chart charts x
  refine ⟨a,member,?_⟩
  intro centers
  obtain ⟨y,hy,value,physical,inside,serve⟩ := supply centers
  refine ⟨y,value,physical,?_⟩
  intro start small stage state actual
  exact serve start small stage state radius actual (pay e pulseWidth ratio narrow a member).le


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

private theorem native_output_count (n m h : ℕ) (pos : 0<n)
    (count_eq : m+1=(n-1).choose 2) (rowCount : h=m+(1+((2*n-1)-n))) :
    (n+1).choose 2=h+n := by
  have step (k : ℕ) : (k+1).choose 2=k.choose 2+k := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  cases n with
  | zero => omega
  | succ k =>
    have one := step k
    have two := step (k+1)
    simp only [Nat.succ_sub_one] at count_eq
    omega

include tensor in
theorem original_output_dimension (x : M) (basis₀ : Basis (Fin n) ℝ Model)
    (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal)) :
    finrank ℝ Fibre=finrank ℝ ObsOut+finrank ℝ Model := by
  let hx := mem_extChartAt_source (I:=IM) x
  let eqv : Fibre ≃ₗ[ℝ] (Fin ((n+1).choose 2) → ℝ) :=
    (originalChartTensorEquiv tensor hx).symm.trans (originalStressCoordinates basis₀ hx)
  have rank : finrank ℝ Fibre=(n+1).choose 2 :=
    eqv.finrank_eq.trans (by simp)
  have rowCount := Fintype.card_congr names
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at rowCount
  simpa only [finrank_euclideanSpace_fin] using rank.trans (native_output_count n bCount qFrame pos «D».heldCount rowCount)

/-- The original marked unit stresses and both signed Gaussian menus buy
one tolerance for all chart cores and every late normal frame.  The
material metric, base spray and Fourier coefficients are fixed before
the polar frame and the two terminal widths enter. -/
theorem FiniteGaussianChartRooms.original_signed_sampling_radius
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (cores : «ι»→Set M)
    (compact : ∀ i,IsCompact (cores i)) (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart cores inside
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (unitShell basis₀ (chart i) (cores i)) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (unitShell basis₀ (chart i) (cores i)) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    let shell := fun i => unitShell basis₀ (chart i) (cores i)
    let base := fun (i : «ι») (w : ObsHost) => (extChartAt IM (chart i)).symm w.1.1
    let value := fun (i : «ι») (w : ObsHost) => nominalShape basis₀ (chart i) w.1
    let jet := fun (i : «ι») (w : ObsHost) => nominalJet basis₀ (chart i) w.1
    ∃ R>0,∀ i (sg : ℝ),sg=1 ∨ sg= -1 →
      ∃ rooms : Finset (ReferenceOutputRoom f (shell i) (base i) names),
        (∀ w∈shell i,∃ room∈rooms,w∈room.core) ∧ ∀ r,0<r → r≤R → ∀ room∈rooms,
          r≤room.margin ∧ room.sampled tensor metric coords (value i) (jet i) Prod.snd (fun _ => sg)
            (law i) (support i) r := by
  intro shell base value jet
  classical
  cases isEmpty_or_nonempty M with
  | inl empty =>
    exact ⟨1,zero_lt_one,fun i => (empty.false (chart i)).elim⟩
  | inr nonempty =>
    have data (i : «ι») := FiniteGaussianChartRooms.nominal_unit_sampling_fields
      (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
      (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
      (bounded:=fun h x => (fields.2.1 h x).2) (j:=tensor) g imm old regular order rawRadius κ jets total
      geometry hr hk chart cores compact inside menus i geom smooth hf hd hsf hds solved names metric positive coords
    apply finite_original_signed_reference_sampling href imm chart (fun _ (w : ObsHost) => w.1.1)
      (fun _ => contDiff_fst.comp contDiff_fst) shell (fun i => (data i).1) (fun i => (data i).2.1)
      names tensor metric positive coords (original_output_dimension («D»:=«D») tensor nonempty.some basis₀ names)
      value jet (fun _ => Prod.snd) (fun i => (data i).2.2.1) (fun i => (data i).2.2.2.1)
      (fun _ => continuous_snd.continuousOn) _ g law haar support supports
    intro i w hw sg hs
    let x := base i w
    obtain ⟨frame,_,_,_⟩ := (exists_registered_local_weak_frame f href imm x).2.2
    exact ⟨frame x,(data i).2.2.2.2 sg hs w hw (frame x)⟩


local notation:max "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation:max "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x
local notation:max "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation:max "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (smoothedRawDecode (n:=n) q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,pulseSpeedₚ x)

include hh rawSmooth in
/-- Evaluate an already elected chart-and-sign book at the actual last
polar point.  The closed pulse representative is used for the book while
the equality of full operators uses the reached, unreduced pulse phase. -/
theorem original_reference_terminal_pair
    (basis₀ : Basis (Fin n) ℝ Model)
    (i : «ι») (c a : M) (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (materialCore : Set M) (inside : materialCore⊆(extChartAt IM c).source)
    (center y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x : M) (actual : (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx : x∈materialCore) (tested : Old x)
    : let w : ObsHost := (terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested)
      let x₁ := (extChartAt IM c).symm w.1.1
      let carrier := completeObservationMap names (Nrm x₁) (seeds.basis a x₁)
      (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ c a center y)=
        (carrier.comp (nominalShape basis₀ c w.1),
          ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) carrier).comp (nominalJet basis₀ c w.1)) := by

  intro w x₁ fr
  let base := fun v : ObsHost => (extChartAt IM c).symm v.1.1
  let packet := nominalShape basis₀ c
  let angular := nominalJet basis₀ c
  let canonical := ((extChartAt IM c) x,angleMark terminalWidth x,realPhase x)
  have same : (packet w.1,angular w.1)=(packet canonical,angular canonical) :=
    nominalPacket_on_closed_representative basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray q (fun h x => (fields.2.1 h x).2) c tensor
      ((extChartAt IM c) x) (angleMark terminalWidth x) (realPhase x)
  have atBase : base w=x := (extChartAt IM c).left_inv (inside mx)
  let carrier := fun u₀ : M => completeObservationMap names (Nrm u₀) (seeds.basis a u₀)
  have frozen := original_polar_frozen_packet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i c a chart center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  have pair : (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ c a center y)=
      ((carrier (base w)).comp (packet w.1),
        ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) (carrier (base w))).comp (angular w.1)) := by
    have valueEq : packet w.1=packet canonical := congrArg Prod.fst same
    have jetEq : angular w.1=angular canonical := congrArg Prod.snd same
    rw [atBase,valueEq,jetEq]
    let fixedAt (v : M) := (((carrier v).comp (packet ((extChartAt IM c) v,angleMark terminalWidth v,realPhase v))),
      ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) (carrier v)).comp
        (angular ((extChartAt IM c) v,angleMark terminalWidth v,realPhase v)))
    exact (Prod.ext frozen.1 frozen.2).trans (congrArg fixedAt actual)
  exact pair

include hh rawSmooth in
/-- Spend an already chosen early operator price on the actual seed frame and the
same reached pulse. The chosen number is explicit across families of late seeds. -/
theorem original_complete_first_pair_price_at (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (K₁:ℝ)
    (bought : ∀ (trm:Installation.FiniteInstallationFamily.Scale) (i:«ι») (x:M),x∈originalCutoffBody atlas chart i →
      ∀ (t:ℝ) (frame:CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
        let w := ((extChartAt IM (chart i)) x,angleMark trm x,t)
        let T := completeObservationMap names (Nrm x) frame
        ‖T.comp (nominalShape basis₀ (chart i) w)‖≤K₁ ∧
        ‖((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) T).comp (nominalJet basis₀ (chart i) w)‖≤K₁) :
    ∀ (trm:Installation.FiniteInstallationFamily.Scale) (a:M),let i:=rooms.chart a
      ∀ (center y:Model),let point:=center+(trm:ℝ) • y
      point∈roomBase a →
      ‖originalModel₀ trm i a center y‖≤K₁ ∧ ‖originalFast₀ trm basis₀ (chart i) a center y‖≤K₁ := by
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  let body := originalCutoffBody atlas chart
  have inside (i:«ι») : body i⊆(extChartAt IM (chart i)).source := originalCutoffBody_source atlas chart i (cut i)
  intro trm a i center y point inner
  let c:=chart i
  let x:=(extChartAt IM c).symm point
  have big : point∈Metric.closedBall (atlas.chart i a) (rooms.radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [rooms.positive a]) inner)
  have atCut : point∈tsupport (atlas.cutoff i) := subset_tsupport _ ((rooms.supported a _ big).2.1.trans_ne one_ne_zero)
  have hy : point∈(extChartAt IM c).target := cut i atCut
  have mx : x∈body i := ⟨point,atCut,rfl⟩
  let p := ((extChartAt IM c) x,angleMark trm x,nominalPulseRepresentative (realPhase x))
  let carrier := fun o:M => completeObservationMap names (Nrm o) (seeds.basis a o)
  have both := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
    (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=trm)
    tensor basis₀ i c a (charts i) (body i) (inside i) center y hy solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw x rfl mx (0:Old x)
  change (originalModel₀ trm i a center y,originalFast₀ trm basis₀ c a center y)=
    ((carrier ((extChartAt IM c).symm ((extChartAt IM c) x))).comp (nominalShape basis₀ c p),
      ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) (carrier ((extChartAt IM c).symm ((extChartAt IM c) x)))).comp
        (nominalJet basis₀ c p)) at both
  rw [(extChartAt IM c).left_inv (inside i mx)] at both
  have costs := bought trm i x mx (nominalPulseRepresentative (realPhase x)) (seeds.basis a x)
  exact ⟨(congrArg (fun v : (Fibre→L[ℝ]ObsOut)×(Model→L[ℝ]Fibre→L[ℝ]ObsOut) => ‖v.1‖) both).le.trans costs.1,
    (congrArg (fun v : (Fibre→L[ℝ]ObsOut)×(Model→L[ℝ]Fibre→L[ℝ]ObsOut) => ‖v.2‖) both).le.trans costs.2⟩

include hh rawSmooth in
/-- The original complete operator pair at the reached point has one price across the
preferred chart cores. The new terminal scale, observing center and seed frame are
used only when this price is spent. -/
theorem original_complete_first_pair_price (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h)) :
    ∃ K₁>0,∀ (trm:Installation.FiniteInstallationFamily.Scale) (a:M),let i:=rooms.chart a
      ∀ (center y:Model),let point:=center+(trm:ℝ) • y
      point∈roomBase a →
      ‖originalModel₀ trm i a center y‖≤K₁ ∧ ‖originalFast₀ trm basis₀ (chart i) a center y‖≤K₁ := by
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  let body := originalCutoffBody atlas chart
  have inside (i:«ι») : body i⊆(extChartAt IM (chart i)).source := originalCutoffBody_source atlas chart i (cut i)
  obtain ⟨K₁,positive,buy⟩ := nominalPacket_complete_first_price basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) tensor chart body
    (fun i=>originalCutoffBody_compact atlas chart i (cut i)) inside hw rawSmooth hd hsf hds solve.2.1
  refine ⟨K₁,positive,?_⟩
  exact original_complete_first_pair_price_at (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw K₁
    (fun trm i x hx t frame => buy trm i x hx t names frame)

include hh rawSmooth in
theorem original_reference_cell_on_terminal_jet
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (i : «ι») (c a : M) (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (materialCore : Set M) (inside : materialCore⊆(extChartAt IM c).source)
    (center y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x : M) (actual : (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx : x∈materialCore) (tested : Old x)
    (r sg : ℝ) (law : (unitShell basis₀ c materialCore) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (unitShell basis₀ c materialCore) → ∀ d,Set (NativeMarkSource 96 d))
    (room : ReferenceOutputRoom f (unitShell basis₀ c materialCore)
      (fun w : ObsHost => (extChartAt IM c).symm w.1.1) names)
    (hit : ((terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested):ObsHost)∈room.core)
    (paidRoom : room.sampled tensor metric coords (fun w => nominalShape basis₀ c w.1)
      (fun w => nominalJet basis₀ c w.1) Prod.snd (fun _ => sg) law support r)
    (shape : Fibre →L[ℝ] ObsOut) (deriv : Model →L[ℝ] Fibre →L[ℝ] ObsOut)
    («near» : _root_.Dist.dist (shape,deriv) (originalModel₀ terminalWidth i a center y,
      originalFast₀ terminalWidth basis₀ c a center y)≤r) :
    let w : ObsHost := (terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested)
    room.serves tensor metric coords
      (fun v => nominalShape basis₀ c v.1) (fun v => nominalJet basis₀ c v.1)
      Prod.snd (fun _ => sg) law support r w shape deriv := by
  intro w
  let base := fun v : ObsHost => (extChartAt IM c).symm v.1.1
  let packet := nominalShape basis₀ c
  let angular := nominalJet basis₀ c
  have pair := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i c a chart materialCore inside center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite
    smooth x actual mx tested
  change (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ c a center y)=
    ((completeObservationMap names (Nrm (base w)) (seeds.basis a (base w))).comp (packet w.1),
     ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut)
       (completeObservationMap names (Nrm (base w)) (seeds.basis a (base w)))).comp (angular w.1)) at pair
  apply room.serves_late_jet tensor metric coords (fun z => packet z.1) (fun z => angular z.1)
    Prod.snd (fun _ => sg) law support r paidRoom w hit names (seeds.basis a (base w)) shape deriv
  rw [←pair]
  exact «near»

include hh rawSmooth in
theorem original_reference_cell_on_terminal_jet_near
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (i : «ι») (c a : M) (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (materialCore : Set M) (inside : materialCore⊆(extChartAt IM c).source)
    (center y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x : M) (actual : (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx : x∈materialCore) (tested : Old x)
    (r sg : ℝ) (law : (unitShell basis₀ c materialCore) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (unitShell basis₀ c materialCore) → ∀ d,Set (NativeMarkSource 96 d))
    (room : ReferenceOutputRoom f (unitShell basis₀ c materialCore)
      (fun w : ObsHost => (extChartAt IM c).symm w.1.1) names)
    (hit : ((terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested):ObsHost)∈room.core)
    (paidRoom : room.sampled tensor metric coords (fun w => nominalShape basis₀ c w.1)
      (fun w => nominalJet basis₀ c w.1) Prod.snd (fun _ => sg) law support r)
    (shape : Fibre →L[ℝ] ObsOut) (deriv : Model →L[ℝ] Fibre →L[ℝ] ObsOut)
    (v : Fibre) (stressNear : ‖v-originalChartTensorEquiv tensor (inside mx) tested‖<r)
    («near» : _root_.Dist.dist (shape,deriv) (originalModel₀ terminalWidth i a center y,
      originalFast₀ terminalWidth basis₀ c a center y)<r) :
    let w : ObsHost := (terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested)
    room.servesNear tensor metric coords
      (fun v => nominalShape basis₀ c v.1) (fun v => nominalJet basis₀ c v.1)
      Prod.snd (fun _ => sg) law support r w shape deriv v := by
  intro w
  let base := fun v : ObsHost => (extChartAt IM c).symm v.1.1
  let packet := nominalShape basis₀ c
  let angular := nominalJet basis₀ c
  have pair := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i c a chart materialCore inside center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite
    smooth x actual mx tested
  change (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ c a center y)=
    ((completeObservationMap names (Nrm (base w)) (seeds.basis a (base w))).comp (packet w.1),
     ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut)
       (completeObservationMap names (Nrm (base w)) (seeds.basis a (base w)))).comp (angular w.1)) at pair
  apply room.servesNear_late_jet tensor metric coords (fun z => packet z.1) (fun z => angular z.1)
    Prod.snd (fun _ => sg) law support r paidRoom w hit names (seeds.basis a (base w)) shape deriv v stressNear
  rw [←pair]
  exact «near»

local notation:max "materialBody" chart:arg i:arg => originalCutoffBody atlas chart i
local notation:max "roomShell" basis₀:arg chart:arg i:arg => unitShell basis₀ (chart i) (materialBody chart i)
local notation:max "outputRoom" basis₀:arg chart:arg i:arg =>
  ReferenceOutputRoom f (roomShell basis₀ chart i) (fun w : ObsHost => (extChartAt IM (chart i)).symm w.1.1) names

/-- The cell book fixes the original Haar laws and compact sampling supports
for both signs.  The same book is used at all reached solution states. -/
def originalTerminalOrbitBook (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ) : Prop :=
  ∀ i (sg : ℝ),sg=1 ∨ sg= -1 → ∃ J : Finset (outputRoom basis₀ chart i),
    (∀ w∈roomShell basis₀ chart i,∃ room∈J,w∈room.core) ∧ ∀ room∈J,r≤room.margin ∧
      room.sampled tensor metric coords (fun w => nominalShape basis₀ (chart i) w.1)
        (fun w => nominalJet basis₀ (chart i) w.1) Prod.snd (fun _ => sg) (law i) (support i) r

/-- The original chart and the two signs each have a finite set of rooms.
The source, Haar law, angular arity and perturbation window of every
center in a room are chosen before a terminal frame is supplied. -/
structure OriginalTerminalTemplates (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (law : (i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support : (i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d)) (r:ℝ) where
  rooms : (i:«ι»)→Bool→Finset (outputRoom basis₀ chart i)
  cover : ∀ i s w,w∈roomShell basis₀ chart i → ∃ R∈rooms i s,w∈R.core
  margin : ∀ i s (R:rooms i s),r≤R.val.margin
  template : ∀ i s (R:rooms i s),ReferenceOutputRoom.SamplingTemplate R.val tensor metric coords
    (fun w => nominalShape basis₀ (chart i) w.1) (fun w => nominalJet basis₀ (chart i) w.1)
    Prod.snd (fun _ => if s then (1:ℝ) else -1) (law i) (support i) r

/-- Forget the extra tests while retaining the precise sources, centers, signed
cells, laws and compact supports in this menu. -/
theorem OriginalTerminalTemplates.orbitBook
    {basis₀:Basis (Fin n) ℝ Model} {chart:«ι»→M}
    {metric:Fibre≃L[ℝ]StrongDual ℝ Fibre} {coords:Basis (Fin n) ℝ Model}
    {law:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d)}
    {support:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d)} {r:ℝ}
    (book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r) :
    originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r := by
  have signed (i:«ι») (side:Bool) :
      ∃ J:Finset (outputRoom basis₀ chart i),
        (∀ w∈roomShell basis₀ chart i,∃ room∈J,w∈room.core) ∧
        ∀ room∈J,r≤room.margin ∧ room.sampled tensor metric coords
          (fun w=>nominalShape basis₀ (chart i) w.1) (fun w=>nominalJet basis₀ (chart i) w.1)
          Prod.snd (fun _=>if side then (1:ℝ) else -1) (law i) (support i) r := by
    refine ⟨book.rooms i side,book.cover i side,?_⟩
    intro room hr
    let R:book.rooms i side:=⟨room,hr⟩
    let T:=book.template i side R
    exact ⟨book.margin i side R,T.null,T.covector,T.source,T.specified,T.centers,T.cell,T.window,
      T.positive,T.cover,T.paid⟩
  intro i sg hs
  rcases hs with rfl | rfl
  · simpa using signed i true
  · simpa using signed i false

theorem originalTerminalOrbitBook.templates (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (law : (i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support : (i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d)) (r:ℝ)
    (bought : originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart metric coords law support r) :
    Nonempty (OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart metric coords law support r) := by
  classical
  let sign (s:Bool) : ℝ := if s then 1 else -1
  have hsign (s:Bool) : sign s=1 ∨ sign s= -1 := by cases s <;> simp [sign]
  choose rooms cover paid using fun (i:«ι») (s:Bool) => bought i (sign s) (hsign s)
  refine ⟨⟨rooms,cover,fun i s R => (paid i s R.val R.property).1,?_⟩⟩
  intro i s R
  exact Classical.choice (R.val.sampling_template tensor metric coords
    (fun w => nominalShape basis₀ (chart i) w.1) (fun w => nominalJet basis₀ (chart i) w.1)
    Prod.snd (fun _ => sign s) (law i) (support i) r (paid i s R.val R.property).2)

end OriginalReferenceSampling
end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
