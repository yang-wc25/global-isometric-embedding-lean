import CriticalEmbedding.Coefficients.NativeMeasuredTerminalColumns
import CriticalEmbedding.Coefficients.NativePolarOperatorPrice
import CriticalEmbedding.Coefficients.NativeNamedAnalyticWindow
import CriticalEmbedding.Coefficients.NativeFundedReferenceGrade
import CriticalEmbedding.Convergence.UniformPhysicalThresholds
import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Convergence.PhysicalPacketTransitions

/-! Comparison of the measured polar jet with the original smooth target.
The chart pullback, column frame and lifted window follow NativeMeasuredTerminalColumns. -/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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

open Incidence.ActualCopies DirectedMasterFunding CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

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
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev smoothedPolarRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (smoothedPolarRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev smoothedPolarWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => smoothedPolarWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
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
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev smoothedPolarChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => smoothedPolarChartPull atlas i
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget Installation.PulseStageMetricBudget
private abbrev smoothedPolarAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (ratio oldCap : ℝ) (c : CriticalEmbedding.E n')
    (r : FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    t := ratio, eOld := oldCap, center := c,scale := r,μ := μ,C := held,
    domain := (fun y => c+(r:ℝ) • y) ⁻¹' U,observations := (fun y => c+(r:ℝ) • y) ⁻¹' K}

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => smoothedPolarAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)
open SignedPencils.P04 Installation.TerminalShapeBudget GlobalEmbedding.NormalPolar

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation "roomAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "coreAt" a:arg => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "fraction" => (fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation "actualFrame" a:arg i:arg pointFn:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) pointFn
local notation "critValid" => Iff.mpr (critical_history_valid «D» h₇ innerData columns u height s) valid
local notation "critDoors" => Iff.mpr (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp) doors
open Correction.Phase1
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame
open MeasureTheory
open scoped MeasureTheory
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
  let frame := actualFrame a i w.point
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
  ∀ y∈V,∀ target : (Str →L[ℝ] CriticalEmbedding.E qFrame) × (Model →L[ℝ] (Str →L[ℝ] CriticalEmbedding.E qFrame)),
    _root_.Dist.dist (physicalShapeJetAt model y) target≤radius/4 →
    _root_.Dist.dist (physicalShapeJetAt shape y) target<radius

/-- On a true preselected polar room every native point in the working
set belongs to the observation set used to buy the reference jet. -/
theorem polar_native_room_observed (a : M) (centers : «ι»→Model) (e : FiniteInstallationFamily.Scale) :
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

set_option maxHeartbeats 1600000 in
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
  let frame := actualFrame a i w.point
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let demand := originalTransferDemand g (installedPosition Fout state.position σ) σ state.amplitude
  let nativeAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  have bufferOK := physicalUniformThreshold_buffer atlas blocks.block budget guard pos stage state.positive
    (entered.trans (finiteExitCap_le_uniform atlas blocks budget guard pos stage)) state.width_pos state.width_le_one
  have nativeEq := smoothedCorrectionPair_eq_physical atlas centers terminalWidth (blocks.block stage).grade
    (show 0<β from bufferOK.1) state.position demand
  have obs : V⊆atlas.observationSet centers terminalWidth i :=
    polar_native_room_observed (U:=U) rooms a centers terminalWidth
  have affine_cont : Continuous (fun y : Model => centers i + (terminalWidth : ℝ) • y) :=
    continuous_const.add (continuous_id.const_smul (terminalWidth : ℝ))
  have op : IsOpen V := (show IsOpen (roomBase a) from Metric.isOpen_ball).preimage affine_cont
  let native := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
  have baseJets (y : Model) (hy : y∈V) :
      ‖iteratedFDeriv ℝ 2 native y‖≤2 ∧ ‖iteratedFDeriv ℝ 3 native y‖≤2 := by
    obtain ⟨two,three⟩ := reference i y (obs hy)
    exact ⟨two.trans (by norm_num),three.trans (by norm_num)⟩
  have useRoom := early centers terminalWidth small αt μpos μone Fout state.position smooth state.smooth
    metric.relative (low.trans guarded) (blocks.block stage).grade β bufferOK.1 bufferOK.2.2 demand i V op obs
    baseJets (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C) columnsAt
  intro _ w₁ V₁ working localFrame width' nativeSlope demand' G' pair Fbar f₀ fbar moved shape model y hy target inside
  have reached := jetAt y hy
  have claim := useRoom y hy reached.1 target (reached.2.2.2 target inside).le
  -- Only the smoothed position enters this jet. Transport the assertion
  -- along its equality, keeping the original frame and observation fixed.
  let test := fun W : M → Target =>
    let refMap := nativePosition ((installedPosition Fout W σ) ∘ (pull i)) (centers i) terminalWidth
    let movedFrame := carrierTransportedFrame native refMap (terminalCarrierFrame w frame)
    let row := physicalMaterialShapeRow material w.μ refMap movedFrame (terminalHeldStrength frame w.C)
    _root_.Dist.dist (physicalShapeJetAt row y) target < radius
  exact Eq.mpr (congrArg test (congrArg Prod.fst nativeEq)) claim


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
  obtain ⟨small,budget,budgetOK,atZero,same,refTables,buy⟩ := analyticAt centers
  obtain ⟨_,_,_,elliptic,_,_⟩ := entrance centers
  refine ⟨small,budget,budgetOK,atZero,same,refTables,?_⟩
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
    (small : (terminalWidth:ℝ)≤1) (stage : ℕ) (state : State) : Model → (Str →L[ℝ] CriticalEmbedding.E qFrame) :=
  let i := rooms.chart a
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i w.point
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

local notation "originalModel₀" e:arg i:arg a:arg center:arg =>
  originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=e) tensor i a center
local notation "originalFast₀" e:arg basis₀:arg c:arg a:arg center:arg y:arg =>
  originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=e) tensor basis₀ c a center y
local notation "smoothed₀" e:arg a:arg centers:arg start:arg small:arg stage:arg state:arg =>
  originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor blocks a centers start small stage state
local notation "shapeAt₀" e:arg a:arg centers:arg start:arg small:arg stage:arg state:arg radius:arg =>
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
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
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
        change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target
        rw [← charts i]
        exact atlas.supportCutoff i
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
            ((originalModel₀ terminalWidth i a (centers i)) y,
              originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<radius := by
  obtain ⟨a,member,supply⟩ := funded_polar_complete_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ href solve hs rangeχ marked immRef rad geom rot hd hflag hsite smoothWeight chart charts x
  refine ⟨a,member,?_⟩
  intro centers
  obtain ⟨y,hy,value,unproject,inside,serve⟩ := supply centers
  refine ⟨y,hy,value,unproject,inside,?_⟩
  intro start small stage state radius actual feeOK
  have native_inside :
      y∈(funded (rooms.chart a) (centers (rooms.chart a)) start).point ⁻¹' roomBase a := by
    change centers (rooms.chart a)+(terminalWidth:ℝ) • y∈roomBase a
    rw [value]
    exact inside
  exact actual y native_inside _ (((serve start).1).trans feeOK)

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
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (radius : ℝ) (positive : 0<radius) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      rw [← charts i]
      exact atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun h x => (fields.2.1 h x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 validCutoff
      outputPrice (radius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧ ∃ last>0,∀ e : FiniteInstallationFamily.Scale,(e:ℝ)/(pulseWidth:ℝ)<early.choose → (e:ℝ)<last →
      ∀ x : M,∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
        let i := rooms.chart a
        centers i+(e:ℝ) • y=atlas.chart i x ∧
          (extChartAt IM (chart i)).symm (centers i+(e:ℝ) • y)=x ∧
          ∀ (start : Local) (small : (e:ℝ)≤1) (stage : ℕ) (state : State),
            shapeAt₀ e a centers start small stage state radius →
            _root_.Dist.dist (physicalShapeJetAt (smoothed₀ e a centers start small stage state) y)
              ((originalModel₀ e i a (centers i)) y,
                originalFast₀ e basis₀ (chart i) a (centers i) y)<radius := by
  intro validCutoff outputPrice early
  obtain ⟨ratioPositive,last,lastPositive,pay⟩ :=
    OriginalPolarSeeds.original_terminal_width («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=height) (h₀:=s) (h₇:=h₇)
    (hu:=place.smooth) (heightSmooth:=hh) (hi:=place.immersive) (door:=place.door) (weak:=weak)
    (fields:=fields) (names:=names) (rooms:=rooms) (seeds:=seeds)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    tensor basis₀ href immRef rawSmooth hd hflag hsite solve.2.1 smoothWeight chart charts
    outputPrice (radius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
  refine ⟨ratioPositive,last,lastPositive,?_⟩
  intro e ratio narrow x
  obtain ⟨a,member,supply⟩ := funded_polar_smoothed_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e) (blocks:=blocks)
    tensor basis₀ href solve hs rangeχ marked immRef rad geom rot hd hflag hsite
    smoothWeight chart charts x
  refine ⟨a,member,?_⟩
  intro centers
  obtain ⟨y,hy,value,unproject,inside,serve⟩ := supply centers
  refine ⟨y,value,unproject,?_⟩
  intro start small stage state actual
  exact serve start small stage state radius actual (pay e pulseWidth ratio narrow a member).le

end OriginalFrozenTarget
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
