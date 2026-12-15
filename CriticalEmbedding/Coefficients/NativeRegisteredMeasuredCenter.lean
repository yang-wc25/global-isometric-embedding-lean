import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape
import CriticalEmbedding.Coefficients.NativeRegisteredRoomCenters
import CriticalEmbedding.Coefficients.NativePrepaidAffineRows
import CriticalEmbedding.Coefficients.NativeRegisteredCurvatureElection

/-!
# The physical measurement before normalization

At the fixed owner, the complete terminal invoice controls the same two
rows used by the native state. The central reader detects the transported
columns before the affine chart is chosen.
-/

noncomputable section
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.FirstJetClass GlobalEmbedding.NormalPolar
open Incidence.ActualCopies DirectedMasterFunding CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation:max "Model" => CriticalEmbedding.E n
local notation:max "IM" => 𝓘(ℝ,Model)
local notation:max "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation:max "Amb" => ReferenceAmbient n
local notation:max "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation:max "Nrm" => normalSpace (I := IM) f
open CategoryTheory
open scoped Manifold
local notation:max "Label" => Fin (4*n)
local notation:max "Raw" => (Label → FourEnergy →L[ℝ] Amb)
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation:max "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation:max "orderₚ" => (materialPulseInterval 4).2.1.le
local notation:max "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation:max "Site" => RetainedSite n («D».beforePulse+1)
local notation:max "Q" => ((n-2)*(n-1)/2)
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse

variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation:max "H₁" => Hdebit ε ratios rp rt strength
local notation:max "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation:max "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : Placed)

local notation:max "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation:max "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation:max "physicalHeight" => inventoryHeight «D» height
local notation:max "initial" => referenceGraph u physicalHeight s
local notation:max "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation:max "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
local notation:max "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation:max "αp" => (A*rp)
local notation:max "αt" => (A*rt)
local notation:max "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Scale) (pulseWidth : Scale)
local notation:max "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤bCount,ProjectionDoor (n := n) (st j).F (st (j+1)).F)
local notation:max "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation:max "prior" => st bCount
local notation:max "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation:max "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation:max "table" => Th time
local notation:max "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))
variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Scale)
local notation:max "ψ" => originalPaidCopyWeight core copies
local notation:max "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation:max "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation:max "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation:max "paid" => criticalHistoryColumns «D» h₇ columns
local notation:max "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation:max "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation:max "Target" => CriticalEmbedding.E (criticalDim n)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation:max "Cells" => physicalTerminalLabels H₁
local notation:max "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation:max "pull" i:arg => ((atlas.chart i).symm : Model → M)
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

variable {atlas}
variable (U : PrefixChartCollars atlas bCount)
variable (fund cap τ : ℝ)
local notation:max "prepared" i:arg y:arg start:arg => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation:max "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

open SignedPencils.P04 Installation.TerminalShapeBudget
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation:max "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation:max "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation:max "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇ place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) (w).point
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
open Installation.PulseStageMetricBudget
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable (blocks : PhysicalTransferBlocks atlas)
local notation:max "State" => PhysicalIterationState (n:=n) (M:=M)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)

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

local notation:max "ObsOut" => CriticalEmbedding.E qFrame
local notation:max "ObsRaw" => (CriticalEmbedding.E (bCount+1) × Amb)

private theorem center_column_injective
    (a : ℝ) (fn : Model → Target) (moved : Model → ObsOut →L[ℝ] Target)
    (gain : Model → ObsOut →L[ℝ] ObsOut) (y : Model)
    (smooth : ContDiffAt ℝ ∞ fn y)
    (onto : Surjective (physicalMaterialShapeRow tensor a fn moved gain y)) :
    Injective ((moved y).comp (gain y)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let row := physicalMaterialShapeRow tensor a fn moved gain
  let test := ((InnerProductSpace.toDual ℝ ObsOut v).comp (row y)).toLinearMap.comp
    tensor.symm.toLinearMap
  have zero : test.comp (symmetricSquareQuotient Model) = 0 := by
    apply TensorProduct.ext'
    intro u₁ u₂
    have shape := physicalMaterialShapeRow_read tensor a fn moved gain smooth u₁ u₂
    change inner ℝ v (row y (tensor.symm (symmetricSquareProduct Model u₁ u₂))) = 0
    change row y (tensor.symm (symmetricSquareProduct Model u₁ u₂)) = _ at shape
    rw [shape,real_inner_smul_right,((moved y).comp (gain y)).adjoint_inner_right,
      hv,inner_zero_left,mul_zero]
  have all (t : SymmetricSquare Model) : test t = 0 := by
    induction t using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun zero t
  obtain ⟨x,hx⟩ := onto v
  change row y x = v at hx
  have zeroInner := all (tensor x)
  change inner ℝ v (row y (tensor.symm (tensor x))) = 0 at zeroInner
  rw [tensor.symm_apply_apply,hx] at zeroInner
  exact (inner_self_eq_zero (𝕜:=ℝ)).mp zeroInner

private theorem center_column_from_reading
    {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
    (w : Window Reg La Do Co n (criticalDim n) (criticalDim n))
    (frame : OldFrame n (criticalDim n) qFrame)
    (f₀ f₁ : Model → Target) (y : Model)
    (one : 1 ≤ w.C)
    (image : LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y))
    (cut : ∀ k, frame.kind k = .ordinary → 0 ≤ frame.cutoff k y ∧ frame.cutoff k y ≤ 1)
    (mid : fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y)
    (smooth : ContDiffAt ℝ ∞ f₁ y) :
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let gain := terminalHeldStrength frame w.C
    let column := (moved y).comp (gain y)
    Surjective (physicalMaterialShapeRow tensor w.μ f₁ moved gain y) →
    ‖column‖ ≤ 1 ∧ ∀ v, w.C⁻¹*‖v‖ ≤ ‖column v‖ := by
  intro moved gain column onto
  have inj := center_column_injective tensor w.μ f₁ moved gain y smooth onto
  have bounds := terminal_frame_from_funded_normals w frame f₀ f₁ y one image cut mid inj
  exact ⟨bounds.1,fun v ↦ (bounds.2 v).1⟩

local notation:max "nominalShape" b₀:arg c:arg =>
  nominalPacketShape b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor
local notation:max "nominalJet" b₀:arg c:arg =>
  nominalPacketDerivative b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor

include hh in
private theorem measured_pair_at_fixed_owner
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
    (a x : M) (centers : «ι» → Model) (start : Local)
    (small : (terminalWidth:ℝ) ≤ 1) (stage : ℕ) (state : State) (tol δkernel : ℝ)
    (fit : tol ≤ δkernel)
    (rank : ∀ i, NominalFullRowRankAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight radius₁ B spray q (fun h x ↦ (fields.2.1 h x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i) qFrame δkernel)
    (actual : shapeAt₀ terminalWidth a centers start small stage state tol) :
    let cut (i : «ι») : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i ↦ fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x ↦ (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (cut i))
      (originalCutoffBody_source atlas chart i (cut i))
    let i := rooms.chart a
    let y := (terminalWidth:ℝ)⁻¹ • (atlas.chart i x-centers i)
    let field := smoothed₀ terminalWidth a centers start small stage state
    let mark := ((extChartAt IM (chart i)) x,
      centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (terminalWidth:ℝ) x,
      (pulseWidth:ℝ)⁻¹*innerData.pulsePhase x)
    let carrier := completeObservationMap names (Nrm x) (seeds.basis a x)
    let nominal := (carrier.comp (nominalShape basis₀ (chart i) mark),
      ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) carrier).comp
        (nominalJet basis₀ (chart i) mark))
    x ∈ (atlas.chart i).source →
    atlas.chart i x ∈ roomBase a →
    completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates i).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href immRef chart charts a)*(rates i).2) ≤ tol/4 →
    _root_.dist (field y,fderiv ℝ field y) nominal < tol ∧ Surjective (field y) := by
  intro cut rates i y field mark carrier nominal source inner paidAt
  let e := extChartAt IM (chart i)
  have value : centers i+(terminalWidth:ℝ) • y = atlas.chart i x := by
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ terminalWidth.property.ne',one_smul]
    exact (add_comm _ _).trans (sub_add_cancel _ _)
  have point : centers i+(terminalWidth:ℝ) • y ∈ roomBase a := by
    rw [value]
    exact inner
  have closed : centers i+(terminalWidth:ℝ) • y ∈
      Metric.closedBall (atlas.chart i a) (rooms.radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (show rooms.radius a/8 ≤ rooms.radius a by linarith only [rooms.positive a]) point)
  have cutoff : centers i+(terminalWidth:ℝ) • y ∈ tsupport (atlas.cutoff i) :=
    subset_tsupport _ ((rooms.supported a _ closed).2.1.trans_ne one_ne_zero)
  have hy : centers i+(terminalWidth:ℝ) • y ∈ e.target := cut i cutoff
  have coord : e.symm (centers i+(terminalWidth:ℝ) • y) = x := by
    change (extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y) = x
    rw [value,←charts i]
    exact (atlas.chart i).left_inv source
  have mx : x ∈ originalCutoffBody atlas chart i := ⟨_,cutoff,coord⟩
  have inside := originalCutoffBody_source atlas chart i (cut i)
  have pay := funded_polar_cutoff_full_jet_at_seed_price
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=height) (h₀:=s)
    (h₇:=h₇) (hu:=place.smooth) (heightSmooth:=hh) (hi:=place.immersive) (door:=place.door)
    (weak:=weak) (fields:=fields) (radii:=width) (slopes:=α) (rp:=pulseWidth) (up:=αp)
    (polarGap:=doors) (names:=names) (rooms:=rooms) (seeds:=seeds)
    (Radii:=radius₁) (baseField:=B) (spray:=spray) (parameter:=q)
    (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor href rawSmooth solve.2.1 hs rangeχ marked basis₀ g immRef rad geom rot
    hd hflag hsite smoothWeight chart charts a
  have sheet := pay.2 (centers i) terminalWidth y hy (Metric.ball_subset_closedBall point)
  have positive := fundedObservationPrices_positive basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun h x ↦ (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
    smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
    (originalCutoffBody_compact atlas chart i (cut i)) inside
  have operator := ElectedFullJetReadAt.complete_operator
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s)
    (hu:=place.smooth) (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive)
    (door:=place.door) (weak:=weak) (fields:=fields)
    (radii:=width) (slopes:=α) (rp:=pulseWidth) (up:=αp) (gap:=doors)
    (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
    (Radii:=radius₁) (baseField:=B) (spray:=spray) (parameter:=q)
    (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor basis₀ (chart i) (centers i) terminalWidth y hy (rates i).1 (rates i).2
    (seeds.framePrice href immRef chart charts a)
    positive.1.le positive.2.le pay.1.le sheet
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  have debt := funded_terminal_model_operator_distance
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed)
    (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) tensor basis₀ i (chart i) a (charts i) (centers i)
    start V V y hy _ _ _ operator
  have approx : _root_.dist (field y,fderiv ℝ field y)
      (originalModel₀ terminalWidth i a (centers i) y,
       originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y) < tol :=
    actual y point _ (debt.trans paidAt)
  let fixedAt (p : M) :=
    let coordinate := ((extChartAt IM (chart i)) p,
      centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (terminalWidth:ℝ) p,
      (pulseWidth:ℝ)⁻¹*innerData.pulsePhase p)
    let read := completeObservationMap names (Nrm p) (seeds.basis a p)
    (read.comp (nominalShape basis₀ (chart i) coordinate),
      ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) read).comp
        (nominalJet basis₀ (chart i) coordinate))
  have frozen := original_polar_frozen_packet (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) (centers i) y hy solve hs rangeχ marked
    immRef rad geom rot hd hflag hsite smoothWeight
  have same : (originalModel₀ terminalWidth i a (centers i) y,
      originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y) = nominal :=
    (Prod.ext frozen.1 frozen.2).trans (congrArg fixedAt coord)
  have close : _root_.dist (field y,fderiv ℝ field y) nominal < tol := by
    rw [←same]
    exact approx
  have rowNear : ‖field y-nominal.1‖ ≤ δkernel := by
    rw [←dist_eq_norm]
    exact (le_max_left _ (_root_.dist (fderiv ℝ field y) nominal.2)).trans (close.le.trans fit)
  refine ⟨close,?_⟩
  exact original_terminal_full_rank_at (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (rp:=pulseWidth) (Radii:=radius₁)
    (baseField:=B) (spray:=spray) (parameter:=q) (bounded:=fun h x ↦ (fields.2.1 h x).2)
    (c:=chart i) (j:=tensor) g (originalCutoffBody atlas chart i) inside rawSmooth solve.2.1
    δkernel (rank i) x mx (inside mx) terminalWidth names (seeds.basis a x) (field y) rowNear

include hh in
/-- First fix all terminal columns on the paid physical rooms. Every
admissible state then supplies the measurement of the original owner at
its native image. The same measurement gives full rank and the original
strength lower bound on its transported columns. -/
theorem registered_measured_at_room_centers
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
    (tol δkernel : ℝ) (fit : tol ≤ δkernel)
    (rank : ∀ i, NominalFullRowRankAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight radius₁ B spray q (fun h x ↦ (fields.2.1 h x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i) qFrame δkernel)
    (starts : «ι» → Model → Local)
    (laws : ∀ a ∈ rooms.centers, ∀ center : Model, let i := rooms.chart a
      let start := starts i center
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
        i a center start ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
        i a center start ∧
      OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
        tensor i a center start tol)
    (μpos : 0 < αt) (μone : αt ≤ 1) (cap₂ guard : ℝ) (posGuard : 0 < guard)
    (guarded : guard ≤ cap₂)
    (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (metric : CurrentPhysicalEllipticity g Fout) :
    let cut (i : «ι») : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i ↦ fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x ↦ (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (cut i))
      (originalCutoffBody_source atlas chart i (cut i))
    (∀ a ∈ rooms.centers, let i := rooms.chart a
      completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates i).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href immRef chart charts a)*(rates i).2) ≤ tol/4) →
    let slot := rooms.registered_room_centers.choose
    ∀ (centers : «ι» → Model) (small : (terminalWidth:ℝ) ≤ 1),
      NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout →
    ∀ (stage : ℕ) (state : State) (budget : ℕ → ℝ) (L α₀ : ℝ) (order : ℕ),
      state.amplitude ≤ finiteExitCap atlas blocks budget guard posGuard stage →
      ‖state.low atlas centers terminalWidth‖ ≤ guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard
        stage order state →
    let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let σ := (terminalWidth:ℝ)*αt
    let demand := originalTransferDemand g (installedPosition Fout state.position σ) σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part
      native.chart native.cutoff state.position demand
    let Fbar := installedPosition Fout pair.1 σ
    ∀ x : M, let i := rooms.chart (slot x)
      let y := (terminalWidth:ℝ)⁻¹ • (atlas.chart i x-centers i)
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (terminalWidth:ℝ) x
      let pulseTime := (pulseWidth:ℝ)⁻¹*innerData.pulsePhase x
      ∃ (frames : (p : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm p)
        (original : Model → ObsOut →L[ℝ] Target)
        (gain : Model → ObsOut →L[ℝ] ObsOut),
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let fn := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let moved := carrierTransportedFrame f₀ fn original
      let column := (moved y).comp (gain y)
      let measured := physicalMaterialShapeRow tensor αt fn moved gain
      let mark := ((extChartAt IM (chart i)) x,angle,pulseTime)
      let read := completeObservationMap names (Nrm x) (frames x)
      let nominal := (read.comp (nominalShape basis₀ (chart i) mark),
        ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) read).comp
          (nominalJet basis₀ (chart i) mark))
      ‖column‖ ≤ 1 ∧ (∀ v, strength⁻¹*‖v‖ ≤ ‖column v‖) ∧
        _root_.dist (measured y,fderiv ℝ measured y) nominal < tol := by
  intro cut rates charges slot centers small reference stage state budget L α₀ order
    entered low source native β σ demand pair Fbar x i y angle pulseTime
  let a := slot x
  let start := starts i (centers i)
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i w
  let base := terminalCarrierFrame w frame
  let gain := terminalHeldStrength frame w.C
  have fixed := rooms.registered_room_centers.choose_spec
  have member : a ∈ rooms.centers := fixed.1 x
  obtain ⟨normals,columnsAt,jetAt⟩ := laws a member (centers i)
  have actual := funded_smoothed_shape_on_state (place:=place) (hh:=hh) (width:=width)
    (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (U:=U) (cap:=cap) (fund:=fund) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor blocks a centers start small μpos μone tol cap₂ guard posGuard guarded early smooth
    metric reference stage state budget entered low columnsAt jetAt
  have physicalAt := fixed.2.1 x
  obtain ⟨close,onto⟩ := measured_pair_at_fixed_owner
    (place:=place) (hh:=hh) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
    (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (U:=U) (cap:=cap) (fund:=fund) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=tensor) (blocks:=blocks) basis₀ href solve hs rangeχ marked immRef rad geom rot hd hflag hsite
    smoothWeight chart charts a x centers start small stage state tol δkernel fit rank actual
    physicalAt.1 physicalAt.2.1 (charges a member)
  refine ⟨seeds.basis a,base,gain,?_⟩
  intro f₀ fn moved column measured mark read nominal
  have position := fixed.2.2 centers terminalWidth small x
  have yV : y ∈ V := position.2.2.2.2.1
  have target : y ∈ (native.chart i).target := position.2.2.1
  have supplied := source.native_source small
  have chartSmooth := (prepaid_physical_chart_immersion Fbar supplied.1 supplied.2.1
    (native.chart i) (native.maximal i)).1
  have fnSmooth : ContDiffAt ℝ ∞ fn y := by
    let G := Fbar ∘ ((native.chart i).symm : Model → M)
    have op : ContDiffAt ℝ ∞ G y :=
      chartSmooth.contDiffAt ((native.chart i).open_target.mem_nhds target)
    have offset : ContDiffAt ℝ ∞ (fun _ : Model ↦ Fbar ((pull i) (centers i))) y :=
      contDiffAt_const
    exact (op.sub offset).const_smul ((terminalWidth:ℝ)⁻¹)
  obtain ⟨strengthEq,one,old⟩ := normals
  obtain ⟨image,cutoff,mid⟩ := old y yV
  have bound := center_column_from_reading tensor w frame f₀ fn y one image cutoff mid fnSmooth onto
  refine ⟨bound.1,?_,close⟩
  intro v
  have scale : w.C = strength := strengthEq
  have estimate : w.C⁻¹*‖v‖ ≤ ‖column v‖ := bound.2 v
  rw [scale] at estimate
  exact estimate

#print axioms registered_measured_at_room_centers

section MeasurementPrices

open scoped NNReal
local notation:max "ord" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t
local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation:max "col" held:arg v:arg pl:arg =>
  actualGraphColumns (recipe held) f v physicalHeight s (pl).immersive (pl).door weak member₄
local notation:max "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation:max "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation:max "fullMenu" => physicalTerminalLabels (Hdebit ε (fun _ => 1) 1 1 1)
local notation:max "seedsFor" held:arg v:arg pl:arg cover:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields v height s h₇
    (pl).smooth hh (pl).immersive (pl).door cover names

private theorem registered_pulse_axis_prices
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i))
    (ranged : ∀ i,Set.range (χ i)⊆Icc 0 1)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (G : ℕ) (held R B₀ a₀ column : ℝ) (hR : 2 ≤ R) (ha₀ : 0 < a₀) (hcol : 0 < column) :
    ∃ axisPrice > (0:ℝ), ∃ axisMax > (0:ℝ),
    ∀ (τ : ℝ) (t : Fin (bCount+1) → ℝ) (A : ℝ), 0 < A → A ≤ axisMax →
    ∀ (fee η : ℝ) (u : M → Amb)
      (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
    ∃ seeds : seedsFor held u pl rooms, ∃ baseMax > (0:ℝ),
    ∀ (grade : ℕ) (entry stages : ℝ) (base : Scale), (base:ℝ) ≤ baseMax → (base:ℝ) ≤ 1 →
    ∀ (width : Fin bCount → Scale) (p e : Scale),
    let bank := criticalHistoryColumns «D» h₇ (col held u pl)
    let F := criticalF u
    NativePrefixPayment U (recipe held) bank F grade t τ (entry/4) A base width p e →
    ∀ err : ℝ, PrefixInitialData U (recipe held) bank F G A base B₀ a₀ R err →
    FixedPrefixChartPrices U (recipe held) bank F G t τ (entry/4) A
      base width p B₀ a₀ stages column err →
    ∀ cap : ℝ, (∀ i,PrefixChartReadings (recipe held) bank F (atlas.chart i) (U.patch i) G width p
      (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) B₀ a₀ column cap) →
    OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
      G held τ t A fee η u pl seeds base width p axisPrice := by
  let d₁ := recipe held
  have phaseSmooth := contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨axisPrice,haxis,axisMax,hAxisMax,buyAxes⟩ := rooms.axis_pulse_prices (k:=4) (q:=qFrame)
    G d₁.phase d₁.pulsePhase (fun j => phaseSmooth j.castSucc) (phaseSmooth (Fin.last bCount))
    B₀ a₀ R column ha₀ hR hcol.le
  have boundCut (j : Fin bCount) (x : M) : |fraction j x|≤1 := by
    have h := donorFraction_range χ ranged upperSiteLabel j.castSucc x
    simpa only [abs_of_nonneg h.1] using h.2
  obtain ⟨cutMax,hcutMax,_,cutPaid⟩ := rooms.cutoff_price G fraction
    (fun j => donorFraction_smooth χ regular upperSiteLabel j.castSucc) boundCut
  refine ⟨axisPrice,haxis,axisMax,hAxisMax,?_⟩
  intro τ t A posA pulseA fee η u pl
  obtain ⟨seeds⟩ := exists_original_polar_seeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names refSmooth refImm
  let F := criticalF u
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  have valid₀ := actualGraphColumns_valid d₁ f u physicalHeight s pl.smooth (inventoryHeight_smooth «D» hh)
    pl.immersive pl.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  have good := (critical_history_valid «D» h₇ d₁ (col held u pl) u height s).mpr valid₀
  obtain ⟨basisMax,hbasis,basisRows⟩ := rooms.axis_initial_width (d:=d₁) (b:=bank)
    seeds.critical pl.graph_smooth seeds.regular G
  refine ⟨seeds,min cutMax basisMax,lt_min hcutMax hbasis,?_⟩
  intro grade entry stages base boundBase unitBase width p e bank₀ F₀ payment err initialRows fixed cap reads
  have preCut := boundBase.trans (min_le_left _ _)
  have preBasis := boundBase.trans (min_le_right _ _)
  have physicalRates := paid_chart_rate_identities U d₁ bank F grade t τ (entry/4)
    A base width p e payment
  let slope := A/(base:ℝ)
  have ordinaryRates : (fun i : Fin bCount => A*prefixRatio t i.castSucc)=(fun i => slope*(width i:ℝ)) :=
    physicalRates.1
  have pulseRate : A*(pulseR t)=slope*(p:ℝ) := physicalRates.2.1
  have readSlope i : PrefixChartReadings d₁ bank F (atlas.chart i) (U.patch i) G width p
      (fun i => slope*(width i:ℝ)) (slope*(p:ℝ)) slope B₀ a₀ column cap := by
    rw [←ordinaryRates,←pulseRate]
    exact reads i
  have past (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin bCount := ⟨j,by omega⟩
      rw [show j+1=l.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have paidCut := cutPaid p ((payment.pulse_nesting.trans (past bCount le_rfl)).trans preCut)
  have post := buyAxes d₁ bank F rfl rfl good seeds.critical base width p A err stages cap unitBase
    posA pulseA payment.ordinary_nesting payment.pulse_nesting initialRows
    (fun i => fixed.1 i bCount le_rfl) readSlope
  intro a mem proj cd cb init axis priorRun postRun
  have stage := rooms.stage_collars a
  have inside := stage.2.2.2.2.2.2.1 0
  have startsInChart := stage.2.2.2.2.2.2.2.2.1
  have support := stage.2.2.2.2.2.2.2.2.2
  have toInitial :
      Metric.ball (atlas.chart (rooms.chart a) a) (FundedPolarChartCover.collarRadius (rooms.radius a) 0)
        ⊆ U.domain (rooms.chart a) 0 := fun x hx =>
    U.patch_subset_domain _ (Nat.zero_le bCount) ((support x (startsInChart (inside hx))).1)
  have input := ordinary_start_in_room (initialRows (rooms.chart a)).1 toInitial
  have seedRows := basisRows base preBasis a mem slope B₀ a₀ R err hR input
  have axisRowsPaid := post a mem seedRows
  constructor
  · simpa only [priorRun,postRun,ordinaryRates,pulseRate] using axisRowsPaid
  · exact paidCut a

/-- Purchase the common smoothing guard before choosing the prefix charts.
The strength floor, ratio and amplitude caps precede the graph. The paid
axes of this graph then determine one base width cap for every member of
the fixed cover and every later choice of centers. -/
theorem registered_measured_center_prices
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i))
    (ranged : ∀ i,Set.range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (tol : ℝ) (htol : 0 < tol) :
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂ ∧
    ∀ (collar : PrefixChartCollars atlas bCount)
      (cover : FundedPolarChartCover atlas collar (referencePolarPatch f))
      (shapeOrder : ℕ), 1 ≤ shapeOrder →
    ∀ charge : ℝ, 0 ≤ charge →
    ∃ minimum ≥ (1:ℝ), ∀ (program : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ),
    (∀ k, 0 < analytic k) → ∀ (guard : ℝ) (hg : 0 < guard) (G : ℕ), shapeOrder+1 ≤ G →
    let entry := installedQuarticAmplitude atlas program analytic guard hg
    ∀ held ≥ minimum, ∀ (R upper lower column : ℝ), 2 ≤ R → 0 < lower → 0 < column →
    ∀ (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (bill : ℝ), 0 ≤ bill →
    ∃ ratioCap > (0:ℝ), ∃ amplitudeCap > (0:ℝ),
    ∀ τ ∈ Ioc (0:ℝ) 1, τ ≤ ratioCap → ∀ t : Fin (bCount+1) → ℝ,
    (∀ i,t i ∈ Ioc (0:ℝ) 1) → ∀ A ∈ Ioc (0:ℝ) amplitudeCap,
    ∀ (fee η : ℝ) (u : M → Amb)
      (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
    ∃ seeds : seedsFor held u pl cover, ∃ bound > (0:ℝ), ∀ base : Scale,
    (base:ℝ) ≤ bound → (base:ℝ) ≤ 1 → ∀ (width : Fin bCount → Scale) (p e : Scale),
    let bank := criticalHistoryColumns «D» h₇ (col held u pl)
    let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
      (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
    NativePrefixPayment collar (recipe held) bank (criticalF u) (program.block 0).grade t τ
      (entry/4) A base width p e →
    ∀ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
    OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) →
    ∀ (err stages : ℝ), PrefixInitialData collar (recipe held) bank (criticalF u)
      G A base upper lower R err →
    FixedPrefixChartPrices collar (recipe held) bank (criticalF u) G t τ (entry/4) A
      base width p upper lower stages column err →
    ∀ cap : ℝ, cap ≤ τ^2*(entry/4)/((bCount:ℝ)+2) →
    (∀ i, PrefixChartReadings (recipe held) bank (criticalF u) (atlas.chart i) (collar.patch i) G width p
      (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) →
    ∀ (fund : ℝ) (starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
      (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)),
    (∀ i center, FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=collar) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
      i center (starts i center) shapeOrder (hist i) (fees i) bill) →
    (∀ a ∈ cover.centers, ∀ center : Model, let i := cover.chart a
      let start := starts i center
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=p) (names:=names)
        (rooms:=cover) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=collar) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
        i a center start ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=p) (names:=names)
        (rooms:=cover) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=collar) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
        i a center start ∧
      OriginalPolarShapeJetAt (width:=width) (pulseWidth:=p) (names:=names)
        (rooms:=cover) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=collar) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
        tensor i a center start tol) ∧
    let cut (i : «ι») : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i ↦ fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x ↦ (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (cut i))
      (originalCutoffBody_source atlas chart i (cut i))
    (∀ a ∈ cover.centers, let i := cover.chart a
      completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates i).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
       (e:ℝ)*(seeds.framePrice href immRef chart charts a)*(rates i).2) ≤ tol/4) := by
  classical
  obtain ⟨cap₂,positive,unit,early⟩ := exists_original_two_column_smoothing
    (q:=qFrame) g atlas tensor tol htol
  refine ⟨cap₂,positive,unit,early,?_⟩
  intro collar cover shapeOrder shapePositive charge chargeNonnegative
  let Idx:=↥cover.centers
  let ec (a:Idx):=atlas.chart (cover.chart a.1)
  let K (a:Idx):=Metric.closedBall ((ec a) a.1) (cover.radius a.1/8)
  let Ω (a:Idx):=Metric.ball ((ec a) a.1) (cover.radius a.1/4)
  have nested (a:Idx) : K a ⊆ Ω a := by
    have inside : cover.radius a.1/8 < cover.radius a.1/4 := by
      linarith only [cover.positive a.1]
    exact Metric.closedBall_subset_ball inside
  have target (a:Idx):Ω a⊆(ec a).target:=by
    intro x hx
    have hr:=cover.positive a.1
    have inside:=cover.supported a.1 x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show cover.radius a.1/4≤cover.radius a.1 by linarith only [hr]) hx))
    exact collar.patch_target _ inside.1
  obtain ⟨minimum,oneMinimum,summer⟩:=exists_elected_shape_atlas_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (h:=qFrame) tensor rawSmooth ec (fun a=>atlas.smoothChart (cover.chart a.1))
    shapeOrder shapePositive K Ω (fun _=>isCompact_closedBall _ _) (fun _=>Metric.isOpen_ball)
    nested target (fun _=>charge) (fun _=>tol) (fun _=>chargeNonnegative) (fun _=>htol)
  refine ⟨minimum,oneMinimum,?_⟩
  intro program analytic hα guard hg G enough entry held large R upper lower column hR hl hcol
    hist fees bill hb
  have hc := hcol.le
  obtain ⟨axisPrice,axisPos,axisMax,hAxisMax,buyAxes⟩ := registered_pulse_axis_prices
    (U:=collar) (rooms:=cover) (names:=names) (hh:=hh) (fields:=fields)
    (sf:=sf) (g₀:=g₀) (g:=g) (h₇:=h₇) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    href immRef regular ranged solve G held R upper lower column hR hl hcol
  have hx := axisPos.le
  let costs:=fun a:↥cover.centers=>fundedShapePrices (fees (cover.chart a.1)) (hist (cover.chart a.1))
    shapeOrder bCount qFrame upper lower hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ 2
  obtain ⟨tiny,htiny,late,hlate,shape⟩:=summer held large costs
  obtain ⟨reader,threshold,readerPos,thresholdPos,columnFit,t₀,posT,aMax,posA,_,_,spend⟩:=
    finite_two_column_schedule (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame)
      (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2)
      costs axisPrice tiny late hx htiny hlate
  let validCut (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  let outputPrice:=completePacketOutputBound bCount ((2*n-1)-n)
  let ratioPurchase:=original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _=>1)
    (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
    (fun i x=>(fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 validCut
    outputPrice (tol/4) (completePacketOutputBound_pos _ _).le (div_pos htol (by norm_num))
  have ratioPositive:0<ratioPurchase.choose:=ratioPurchase.choose_spec.1
  refine ⟨min t₀ (ratioPurchase.choose/2),lt_min posT (half_pos ratioPositive),
    min axisMax aMax,lt_min hAxisMax posA,?_⟩
  intro τ hτ under t ht A hA fee η u pl
  have scheduleRatio := under.trans (min_le_left _ _)
  have ratioSmall : τ < ratioPurchase.choose := lt_of_le_of_lt
    (under.trans (min_le_right _ _)) (half_lt_self ratioPositive)
  obtain ⟨seeds,baseMax,hbaseMax,axisAt⟩ := buyAxes τ t A hA.1
    (hA.2.trans (min_le_left _ _)) fee η u pl
  obtain ⟨_,last,lastPos,allCenters⟩ := seeds.original_terminal_width
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    tensor basis₀ href immRef rawSmooth hd hflag hsite solve.2.1 smoothWeight chart charts
    outputPrice (tol/4) (completePacketOutputBound_pos _ _).le (div_pos htol (by norm_num))
  refine ⟨seeds,min baseMax (last/2),lt_min hbaseMax (half_pos lastPos),?_⟩
  intro base small unitBase width p e bank run payment doors heightOk err stages init fixed cap oldBound
    reads fund starts components
  have rates := paid_chart_rate_identities collar (recipe held) bank (criticalF u) (program.block 0).grade
    t τ (entry/4) A base width p e payment
  have past (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin bCount := ⟨j,by omega⟩
      rw [show j+1=l.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have pulse : (p:ℝ)≤base := payment.pulse_nesting.trans (past bCount le_rfl)
  have ratio : (e:ℝ)/(p:ℝ)=τ := rates.2.2.2.symm
  have terminal : (e:ℝ)≤p := by
    simpa only [one_mul] using (div_le_iff₀ p.property).mp (ratio.trans_le hτ.2)
  have lastHalf := small.trans (min_le_right _ _)
  have smaller := lt_of_le_of_lt (terminal.trans (pulse.trans lastHalf)) (half_lt_self lastPos)
  refine ⟨?_,?_⟩
  · have ampOne : entry≤1 := (installedQuarticAmplitude_spec atlas program analytic hα guard hg).2.1.le
    have spendHere := spend τ A entry cap t ⟨hτ.1,scheduleRatio⟩
      ⟨hA.1,hA.2.trans (min_le_right _ _)⟩ ht ampOne oldBound
    have axes := axisAt (program.block 0).grade entry stages base (small.trans (min_le_left _ _))
      unitBase width p e payment err init fixed cap reads
    have heldPos : 0 < held := zero_lt_one.trans_le (oneMinimum.trans large)
    have preg := original_prefix_smooth_immersions (hh:=hh) (place:=pl)
      (width:=width) (pulseWidth:=p) (doors:=doors) href immRef regular ranged heldPos solve
      (bCount+1) le_rfl
    intro a ha center
    let k : ↥cover.centers := ⟨a,ha⟩
    let i := cover.chart a
    have amounts := spendHere.2 k
    obtain ⟨post,cuts⟩ := axes a ha
    exact funded_measured_columns_and_jet_with_normals (hh:=hh) (place:=pl)
      (width:=width) (pulseWidth:=p) (names:=names) (rooms:=cover) (seeds:=seeds)
      (doors:=doors) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (U:=collar) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=e) tensor a center (starts i center)
      shapeOrder shapePositive enough (A/(base:ℝ)) upper lower (div_pos hA.1 base.property) hl
      ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ (hist i) (fees i) tol tiny late (threshold k) (reader k)
      regular ranged outer layer solve heightOk.1 preg.1 preg.2 rates.1 rates.2.1 rates.2.2.1 rates.2.2.2
      (pulse.trans unitBase) spendHere.1 amounts.1 amounts.2.1 amounts.2.2.1 amounts.2.2.2
      (shape k) (columnFit k) (components i center) (reads i) post cuts
  · intro cut amounts a ha
    exact (allCenters e p (ratio.trans_lt ratioSmall) smaller a ha).le

#print axioms registered_measured_center_prices


section ExecutedCenters

open SpatialGridPriceBook
local notation:max "Pos" => {t : ℝ // 0 < t}
variable [DecidableEq «ι»] {RunColumn BasisIndex : Type*}
  [NormedAddCommGroup RunColumn] [NormedSpace ℝ RunColumn]
  [Fintype BasisIndex] [DecidableEq BasisIndex]
  (dual : Module.Basis BasisIndex ℝ (StrongDual ℝ Model))
  (axis : Module.Basis BasisIndex ℝ RunColumn)
  (windows : MixedPriceGeometry atlas)
  (support : MaterialPhaseCollar atlas windows.window)
  (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
private local instance (priority := 2100) centerChartFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

private local instance (priority := 2100) centerRunTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)


/-- Use the actual spatial booking to fix the graph, carried columns and
terminal observations together. The two room prices see the original
prefix projection and the same graph. The base may subsequently be
requested below any positive bound. Both the execution and every
observed state use this base and these doors. -/
theorem RegisteredCurvatureOffer.with_measured_centers
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i))
    (ranged : ∀ i,Set.range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (tol : ℝ) (htol : 0 < tol) (δkernel : ℝ) (fit : tol ≤ δkernel)
    (rank : ∀ i, NominalFullRowRankAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight radius₁ B spray q (fun h x ↦ (fields.2.1 h x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i) qFrame δkernel)
    (offer : RegisteredCurvatureOffer (qFrame:=qFrame) (hh:=hh) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (χ:=χ) (fields:=fields) tensor dual axis windows support cut hcb hdb) :
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂ ∧
    ∀ {Test : Type*} [Fintype Test] {radius : ℝ} (hr : 0 < radius), radius ≤ cap₂ →
    ∀ (loss : ℕ → SamplingLosses Test) (floor : ℕ → ℝ) (rawRate : ℕ → Pos) (conversion : Pos),
    let minimum := fun i ↦ max 1 (floor i)
    let booked := offer hr loss floor rawRate conversion
    let orders := booked.choose
    ∀ requested : ℕ,
    let order := nativeProtectedOrder n requested
    let geometry := booked.choose_spec requested
    let collar := geometry.choose
    let charge := geometry.choose_spec.choose
    let chartQuote := geometry.choose_spec.choose_spec.2
    let chartPrice := chartQuote.choose
    let motion := chartQuote.choose_spec.2
    let L := motion.choose
    let exponent := motion.choose_spec.choose
    let guard := motion.choose_spec.choose_spec.choose
    let hg := motion.choose_spec.choose_spec.choose_spec.choose
    let motionSpec := motion.choose_spec.choose_spec.choose_spec.choose_spec
    let costs := motionSpec.2.2.2.2
    let lowCost := costs.choose
    let slopeCost := costs.choose_spec.2.choose
    let highCost := costs.choose_spec.2.choose_spec.choose
    let costSpec := costs.choose_spec.2.choose_spec.choose_spec
    let metric := costSpec.2.choose
    let mpos := costSpec.2.choose_spec.choose
    let metricSpec := costSpec.2.choose_spec.choose_spec
    0 < charge ∧ 0 < chartPrice ∧ 0 < L ∧ 0 < exponent ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g atlas cut h₇ hcb hdb radius ∧ guard ≤ cap₂ ∧
    0 < lowCost ∧ (∀ r d, 1 ≤ slopeCost r d ∧ 0 < highCost r d) ∧
    metric ≤ 1/2 ∧ WeightMetricAllowance g atlas metric ∧
    ∀ cover : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∀ {Tag : Type*} [Fintype Tag] (menu : HistoryMenu Tag Test) (required : HistoryFloor),
    let taken := metricSpec.2.2 menu required
    let plan := taken.choose
    let allowed := QuotedModeEntry (q:=qFrame) tensor dual axis atlas windows support orders loss minimum rawRate conversion
    let billed := HistoryModeEntry (q:=qFrame) tensor dual axis atlas windows support orders loss minimum rawRate conversion
      (HistoryMenu.tariff menu) required
    let receipt := MenuReceipt (q:=qFrame) tensor dual axis atlas windows support orders loss minimum rawRate conversion
      menu required
    plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, billed i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      (∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        receipt i (index i) other) ∧
      (∀ r, samplingAt (q:=qFrame) tensor dual axis atlas windows plan r =
        earlySampling (q:=qFrame) tensor dual axis atlas windows r (loss r)) ∧
      ∃ blocks : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices blocks (registeredBlockComparison plan) (registeredBlockVelocity plan) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      let G := max (order+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
      1 ≤ (registeredMenuError plan 0 1:ℝ) ∧ (4:ℝ)*1 ≤ ((blocks.block 0).comparisonPrice:ℝ) ∧
      max 1 (blocks.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
        (gap : ℕ → Fin 3 → Pos) (request : ℕ → Pos),
      let common := fun r ↦ registeredReceiverCap (q:=qFrame) tensor dual axis atlas windows support
        plan r (packet r) (owner r) (gap r)
      let commonPos := fun r ↦ (registered_receiver_cap_spec (q:=qFrame) tensor dual axis atlas windows support
        plan r (packet r) (owner r) (gap r)).1
      let submit := fun r ↦ min (request r : ℝ) (common r)
      let req := fun r ↦ lt_min (request r).property (commonPos r)
      let accepted := weightInitialAllowance submit limit
      let acceptPos := weightInitialAllowance_pos req hlim
      let ask := weightInitialAllowance accepted metric
      let positive := weightInitialAllowance_pos acceptPos mpos
      let paidRun := nativeFirstGridBudget atlas blocks ask common guard hg
      let paidPos := fun k ↦ (nativeFirstGridBudget_bounds atlas blocks ask common positive commonPos guard hg k).1
      let h := installedQuarticAmplitude atlas blocks paidRun guard hg
      let spec := nativeFirstGridBudget_entrance atlas blocks ask common positive commonPos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paidRun metric = paidRun ∧
      let firstTolerance := nativeFirstMetricPrice atlas (blocks.block 1).grade ⟨1,zero_lt_one⟩ ⟨h,spec.1⟩
      ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let fineAmp := installedQuarticAmplitude atlas blocks fine guard hg
      (∀ k, fine k ≤ paidRun k) ∧ (∀ k, 0 < k → fine k = paidRun k) ∧
      weightInitialAllowance fine metric = fine ∧ fineAmp ≤ h ∧ fineAmp/h ≤ (firstTolerance:ℝ) ∧
      let fineRequest := weightInitialAllowance fine metric
      let hp := weightInitialAllowance_pos finePos mpos
      let entrance := installedQuarticAmplitude atlas blocks fineRequest guard hg
    ∃ threshold≥(1:ℝ),∀ held≥threshold,
    ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
    ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
    ∃ hessian > (0:ℝ), ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
    ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
    ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
      ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
      let μ := A*(termR τ t)
      ∃ (slopePos : 0 < μ) (unit : μ ≤ 1),
      ∃ seeds : seedsFor held u pl cover, ∀ bound > (0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u μ entrance (blocks.block 0).grade base ∧
      ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
        let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
        let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
          (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
        NativePrefixPayment collar (recipe held) bank₀ (criticalF u) (blocks.block 0).grade t τ (entrance/4) A base width p e ∧
        ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
          let last := registeredInstalledTerminal (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (e:ℝ)≤bound ∧ (e:ℝ)≤1 ∧
          ∃ installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=fineRequest) (hα:=hp)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ,
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j≤G, ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((e:ℝ)*μ) last
              (atlas.nativeCharts centers e i)) y‖ ≤ installedQuarticAmplitude atlas blocks fine guard hg) ∧
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j : ℕ, 1≤j → j≤G → ‖iteratedFDeriv ℝ (j+1)
              (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖≤1/2) ∧
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=paidRun) (hα:=paidPos)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ ∧
          (∀ centers : «ι» → Model, ∀ i y, y ∈ atlas.observationSet centers e i →
            ∀ k ≤ order, ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
              (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖ ≤
                chartPrice+1+(if k=0 then hessian else 1)) ∧
          (∀ centers : «ι» → Model, ∀ he : (e:ℝ) ≤ 1,
            (∀ i y, y ∈ atlas.observationSet centers e i → ∀ k ≤ (blocks.block 0).grade,
              ‖iteratedFDeriv ℝ k (chartTensorField (atlas.nativeCharts centers e i)
                (originalTransferDemand g last ((e:ℝ)*μ) h).val) y‖ ≤ (firstTolerance:ℝ)) ∧
            RegisteredMovingOutcome (q:=qFrame) tensor dual axis atlas windows support g plan
              blocks loss menu index packet owner gap L exponent guard hg metric accepted paidRun common h start
              last installed.1 e μ slopePos unit centers he order chartPrice lowCost slopeCost highCost) ∧
          OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
            (analytic:=fineRequest) (hα:=hp) (guard:=guard) (hg:=hg) ∧
          OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
          ∃ err : ℝ,PrefixInitialData collar (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
            FixedPrefixChartPrices collar (recipe held) bank₀ (criticalF u) G t τ (entrance/4) A
              base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entrance/4)/((bCount:ℝ)+2) ∧
            (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (collar.patch i) G width p
              (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
            ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n), (∀ i center,
              FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
                (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
                (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                (U:=collar) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
                i center (starts i center) order (hist i) (fees i) bill) ∧
              (∀ a ∈ cover.centers, ∀ center : Model, let i := cover.chart a
                let start := starts i center
                OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=p) (names:=names)
                  (rooms:=cover) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
                  (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                  (U:=collar) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
                  i a center start ∧
                OriginalPolarColumnsAt (width:=width) (pulseWidth:=p) (names:=names)
                  (rooms:=cover) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
                  (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                  (U:=collar) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
                  i a center start ∧
                OriginalPolarShapeJetAt (width:=width) (pulseWidth:=p) (names:=names)
                  (rooms:=cover) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
                  (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                  (U:=collar) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
                  tensor i a center start tol) ∧
              let cutIn (i : «ι») : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
                simpa only [←charts i] using atlas.supportCutoff i
              let rates := fun i ↦ fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
                weight (fun h x ↦ (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
                smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
                (originalCutoffBody_compact atlas chart i (cutIn i))
                (originalCutoffBody_source atlas chart i (cutIn i))
              (∀ a ∈ cover.centers, let i := cover.chart a
                completePacketOutputBound bCount ((2*n-1)-n) *
                ((rates i).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
                 (e:ℝ)*(seeds.framePrice href immRef chart charts a)*(rates i).2) ≤ tol/4) ∧
              let slot := cover.registered_room_centers.choose
              ∀ (centers : «ι» → Model) (small : (e:ℝ) ≤ 1),
              ∀ (stage : ℕ) (state : State) (budget : ℕ → ℝ) (depth : ℕ),
                state.amplitude ≤ finiteExitCap atlas blocks budget guard hg stage →
                ‖state.low atlas centers e‖ ≤ guard →
                PhysicalCorrectionOrderAt atlas centers e blocks.block g last μ L exponent guard
                  stage depth state →
              let native := TransferAtlas.ofBufferedScalarAtlas atlas centers e small
              let β := state.width*state.amplitude^(blocks.block stage).ε
              let σ := (e:ℝ)*μ
              let demand := originalTransferDemand g (installedPosition last state.position σ) σ state.amplitude
              let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part
                native.chart native.cutoff state.position demand
              let Fbar := installedPosition last pair.1 σ
              ∀ x : M, let i := cover.chart (slot x)
                let y := (e:ℝ)⁻¹ • (atlas.chart i x-centers i)
                let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
                let pulseTime := (p:ℝ)⁻¹*(recipe held).pulsePhase x
                ∃ (frames : (p : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm p)
                  (original : Model → ObsOut →L[ℝ] Target)
                  (gain : Model → ObsOut →L[ℝ] ObsOut),
                let f₀ := nativePosition (last ∘ (pull i)) (centers i) e
                let fn := nativePosition (Fbar ∘ (pull i)) (centers i) e
                let moved := carrierTransportedFrame f₀ fn original
                let column := (moved y).comp (gain y)
                let measured := physicalMaterialShapeRow tensor μ fn moved gain
                let mark := ((extChartAt IM (chart i)) x,angle,pulseTime)
                let read := completeObservationMap names (Nrm x) (frames x)
                let nominal := (read.comp (nominalShape basis₀ (chart i) mark),
                  ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) read).comp
                    (nominalJet basis₀ (chart i) mark))
                ‖column‖ ≤ 1 ∧ (∀ v, held⁻¹*‖v‖ ≤ ‖column v‖) ∧
                  _root_.dist (measured y,fderiv ℝ measured y) nominal < tol := by
  classical
  obtain ⟨cap₂,pos₂,unit₂,early,schedule⟩ := registered_measured_center_prices
    (atlas:=atlas) (names:=names) (hh:=hh) (fields:=fields) (tensor:=tensor)
    (spray:=spray) (q:=q) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (g₀:=g₀) (g:=g) (h₇:=h₇) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    basis₀ href solve immRef regular ranged outer layer hd hflag hsite smoothWeight chart charts tol htol
  refine ⟨cap₂,pos₂,unit₂,early,?_⟩
  intro Test testFinite radius hr allowedRadius loss floor rawRate conversion minimum booked orders
    requested order geometry collar charge chartQuote chartPrice motion L exponent guard hg motionSpec
    costs lowCost slopeCost highCost costSpec metric mpos metricSpec
  have chargePos : 0 < charge := geometry.choose_spec.choose_spec.1
  have guarded : guard ≤ cap₂ := motionSpec.2.2.1.trans allowedRadius
  refine ⟨chargePos,chartQuote.choose_spec.1,motionSpec.1,motionSpec.2.1,motionSpec.2.2.1,
    motionSpec.2.2.2.1,guarded,costs.choose_spec.1,costSpec.1,metricSpec.1,metricSpec.2.1,?_⟩
  intro cover
  have orderPos : 1 ≤ order := le_max_left _ _
  obtain ⟨floorHeld,oneHeld,bookHeld⟩ := schedule collar cover order orderPos charge chargePos.le
  intro Tag tagFinite menu required taken plan allowed billed receipt
  obtain ⟨initialPaid,possible,marked,index,receipts,stable,sampling,blocks,ticket,observe,
    firstFee,comparison,enough,limit,hlim,limitOne,atPacket⟩ := taken.choose_spec
  refine ⟨initialPaid,possible,marked,index,receipts,stable,sampling,blocks,ticket,observe,?_⟩
  intro G
  have orderRoom : order+1 ≤ G := le_max_left _ _
  have two : 2 ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨firstFee,comparison,enough,limit,hlim,limitOne,?_⟩
  intro packet owner gap request common commonPos submit req accepted acceptPos ask positive paidRun
    paidPos h spec start
  obtain ⟨paidMetric,fine,finePos,below,later,same,closer,ratio,threshold,large,elect⟩ :=
    atPacket packet owner gap request
  refine ⟨paidMetric,?_⟩
  intro firstTolerance
  refine ⟨fine,finePos,?_⟩
  intro fineAmp
  refine ⟨below,later,same,closer,ratio,?_⟩
  intro fineRequest hp entrance
  refine ⟨max threshold floorHeld,large.trans (le_max_left _ _),?_⟩
  intro held high
  have nativeFloor := (le_max_left _ _).trans high
  have roomFloor := (le_max_right _ _).trans high
  have one : 1 ≤ held := oneHeld.trans roomFloor
  obtain ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,H,hH,atRatio⟩ :=
    elect held nativeFloor
  obtain ⟨roomRatio,posRatio,roomAmp,posAmp,buyGraph⟩ :=
    bookHeld blocks fineRequest hp guard hg G orderRoom held roomFloor
      initialPrice upper lower column hi hl hc hist fees bill hb
  refine ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,H,hH,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,within,t,ht,maxA,hmax,under,narrow,fee,hfee,atAmplitude⟩ :=
    atRatio (min ratioCap roomRatio) (lt_min ratioPos posRatio)
      (min amplitudeCap roomAmp) (lt_min ampPos posAmp)
  refine ⟨τ,hτ,within.trans (min_le_left _ _),t,ht,maxA,hmax,under.trans (min_le_left _ _),
    narrow,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,slopePos,unit,atBase⟩ := atAmplitude A hA
  obtain ⟨seeds,roomWidth,posWidth,buyWidth⟩ := buyGraph τ hτ (within.trans (min_le_right _ _)) t ht A
    ⟨hA.1,hA.2.le.trans (under.trans (min_le_right _ _))⟩ fee η u pl
  refine ⟨η,hη,u,pl,?_⟩
  intro μ
  refine ⟨slopePos,unit,seeds,?_⟩
  intro bound widthPos
  obtain ⟨base,small,baseOne,tables,width,p,e,payment,doors,controlled,bounded,installed,
    measured,positiveRows,replay,divided,execution,correction,heightOk,err,init,fixed,
    cap,oldBound,readings,starts,components⟩ :=
    atBase (min bound roomWidth) (lt_min widthPos posWidth)
  obtain ⟨laws,charges⟩ :=
    buyWidth base (small.trans (min_le_right _ _)) baseOne width p e payment doors heightOk
      err stages init fixed cap oldBound readings fund starts components
  refine ⟨base,small.trans (min_le_left _ _),baseOne,tables,width,p,e,?_⟩
  intro bank₀ run
  refine ⟨payment,doors,?_⟩
  intro last
  refine ⟨controlled.trans (min_le_left _ _),bounded,installed,measured,positiveRows,replay,divided,
    execution,correction,heightOk,err,init,fixed,cap,oldBound,readings,starts,components,laws,?_⟩
  intro cutIn rates
  refine ⟨charges,?_⟩
  intro slot centers smallEnd stage state budget depth entered low source
  obtain ⟨_,_,_,elliptic,_⟩ := installed.2.2.2.2 centers
  have reference : NativeReferenceSecondThird atlas centers e (1/2) last := by
    intro i y seen
    exact ⟨positiveRows centers i y seen 1 le_rfl ((by decide : 1 ≤ 2).trans two),
      positiveRows centers i y seen 2 (by decide) two⟩
  exact registered_measured_at_room_centers
    (place:=pl) (hh:=hh) (width:=width) (pulseWidth:=p)
    (names:=names) (rooms:=cover) (seeds:=seeds) (doors:=doors)
    (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (U:=collar) (cap:=cap) (fund:=fund) (τ:=τ) (terminalWidth:=e)
    (tensor:=tensor) (blocks:=blocks)
    basis₀ href solve one ranged (fun i => (layer i).1) immRef rad geom rot
    hd hflag hsite smoothWeight chart charts tol δkernel fit rank starts laws
    slopePos unit cap₂ guard hg guarded early installed.1 elliptic charges centers smallEnd reference
    stage state budget L exponent depth entered low source

#print axioms RegisteredCurvatureOffer.with_measured_centers

end ExecutedCenters

end MeasurementPrices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
