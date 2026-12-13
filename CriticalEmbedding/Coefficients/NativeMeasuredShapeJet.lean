import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativeElectedShapeJetWindow
import CriticalEmbedding.Coefficients.NativeReachedPacketObservation

/-! The actual terminal stress jet on a purchased room of the
original polar atlas. Its model and row derivative are compared in the
same stress coordinates. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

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
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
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

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => IM.prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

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
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physicalGraphₜ" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=H₁.family a x v w)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : Placed)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1


local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Scale) (pulseWidth : Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤bCount,ProjectionDoor (n := n) (st j).F (st (j+1)).F)
local notation "rows" => historyDebit (n := n) innerData columns initial width α pulseWidth αp
local notation "slope" => historySlope α αp
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "pulseSpeedₜ" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulseSpeedₜ x))
local notation "table" => Th time
local notation:max "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((table).residualGram H₁ A x v w) +
  ∑ i∈H₁.axes,formalTrigMean ((table).masterGram H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (st j).F)
local notation "errs" => ActualMetricHistory.stageError moves rows slope

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (pulseSpeedₜ x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "historyColumnsₜ" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData historyColumnsₜ physicalGraphₜ width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "pull" i => ((atlas.chart i).symm : Model → M)
local notation "chartBill" i => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))


variable {atlas}
variable (U : PrefixChartCollars atlas bCount)
local notation "Pheight" => criticalHeightReadout n h₇
local notation "path" => nativeInstalledHistory innerData historyColumnsₜ physicalGraphₜ width α pulseWidth αp Fout

local notation:max "Receipt" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=materialRawDecode q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation:max "prepared" i:arg y:arg start:arg => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation:max "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)


open SignedPencils.P04 Installation.TerminalShapeBudget
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation "roomAt" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "coreAt" a => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "roomBase" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation:max "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) (w).point
local notation "critValid" => (critical_history_valid «D» h₇ innerData columns u height s).mpr valid
local notation "critDoors" => (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp).mpr doors


open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare Model)
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame

/-- The installed critical map is recorded as its centered native
position in the same chart and with the same physical reference frame. -/
def OriginalPolarShapeJetAt (i : «ι») (a : M) (center : Model) (start : Local) (radius : ℝ) : Prop :=
  let w₀ := funded i center start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i w
  let nativeF := nativePosition (Fout ∘ (pull i)) center terminalWidth
  let shape := physicalMaterialShapeRow material w.μ nativeF (terminalCarrierFrame w frame)
    (terminalHeldStrength frame w.C)
  let model := terminalModelShape material w frame
  ∀ y∈V,DifferentiableAt ℝ shape y ∧ DifferentiableAt ℝ model y ∧
    _root_.Dist.dist (physicalShapeJetAt shape y) (physicalShapeJetAt model y)<radius/2 ∧
    ∀ target : Shape × (Model →L[ℝ] Shape),_root_.Dist.dist (physicalShapeJetAt model y) target≤radius/4 →
      _root_.Dist.dist (physicalShapeJetAt shape y) target<3*radius/4

include hh in
/-- Spend the elected room of the original numerical table, using
the positivity, named rows and centering of the selected material
program. The normal operator is evaluated at the actual terminal map. -/
theorem funded_measured_jet_in_room {i : «ι»} (a : M) (center : Model) (start : Local) (j : ℕ)
    (price : ShapePrices) (radius tiny late : ℝ)
    (room : ElectedShapeChartRoom («D»:=«D») (spray:=spray) (q:=materialRawDecode q) (seed:=seed)
      (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (h:=qFrame)
      material (atlas.chart i) rawSmooth j (coreAt a) (roomAt a) charge radius strength price tiny late)
    (smoothPre : ContMDiff IM 𝓘(ℝ,Target) ∞ pre) (injPre : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) pre x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (small : αt≤tiny) (error : cap+τ+αt≤late) :
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    V⊆w₀.domain →
    Nonempty (ShapeInputs j (coreAt a) (roomAt a) (fun _ => charge) price w (actualFrame a i w)) →
    OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) material i a center start radius := by
  intro w₀ V w inside inputs
  obtain ⟨given⟩ := inputs
  have parts := contMDiff_pi_module_iff.mp solve.2.1
  have phases (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using parts (Fin.last bCount)
    · simpa only [Fin.lastCases_castSucc] using parts j.castSucc
  have affine : Continuous (fun z : Model => center+(terminalWidth:ℝ) • z) :=
    continuous_const.add (continuous_const.smul continuous_id)
  have os : IsOpen (prepared i center start).domain := (U.patch_open i).preimage affine
  have maps : MapsTo (prepared i center start).point (prepared i center start).domain (atlas.chart i).target :=
    fun _ hz => U.patch_target i hz
  exact room ratios rp rt time lastLift paidPhase paidStrength ψ pre (prepared i center start)
    (fun _ => fund) (fun _ => pulseWidth) V V (actualFrame a i w) A rfl rfl small error given
    smoothPre injPre phases os maps inside


section ExactOriginalModel

local notation "originalTarget" => CriticalEmbedding.E ((2*n-1)+(bCount+1))
local notation "originalCarry" => realize_carries innerData columns initial width α pulseWidth αp valid doors (bCount+1)
local notation "originalSplit" => realizedTerminalSplit innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α pulseWidth αp doors
local notation "originalPulse" => fun x : M =>
  pulseK innerData columns prior (x,(pulseWidth:ℝ)⁻¹*innerData.pulsePhase x)

/-- A finite-index transport acts on both the old frame and the actual
packet before the reader is applied. The equality is of whole functions. -/
private theorem carried_recipe_model_index
    {n₁ m₁ k₁ q₁ a₁ b₁ : ℕ} {M₁ Rest₁ Reg Res Ord Mode Site₁ : Type*}
    [Fintype Reg] {W : CriticalEmbedding.E n₁ → Type*}
    [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
    (h : a₁=b₁) (names₁ : Fin q₁≃Fin m₁⊕(Unit⊕Rest₁))
    (data₁ : Recipe M₁ m₁ k₁) (cutoff : Fin m₁→M₁→ℝ)
    (inv : CriticalEmbedding.E n₁→M₁) (point : CriticalEmbedding.E n₁→CriticalEmbedding.E n₁)
    (axes : CriticalEmbedding.E n₁→CriticalEmbedding.E q₁→ₗᵢ[ℝ] CriticalEmbedding.E a₁)
    (pulse : M₁→CriticalEmbedding.E a₁)
    (T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n₁) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m₁+1)) Mode Site₁ (CriticalEmbedding.E n₁))
    (L : ∀ x,WithLp 2 (CriticalEmbedding.E (m₁+1)×W x)→ₗᵢ[ℝ] CriticalEmbedding.E a₁)
    (strength₁ : ℝ) (center : CriticalEmbedding.E n₁) (scale : Scale) :
    let J₀ := blockIndexIsometry h
    let F := recipeTerminalFrame names₁ data₁ cutoff inv point axes pulse
    let F' := recipeTerminalFrame names₁ data₁ cutoff inv point
      (fun y => J₀.toLinearIsometry.comp (axes y)) (fun x => J₀ (pulse x))
    let packet := carriedMainPacket T H L id
    let packet' := carriedMainPacket T H (fun x => J₀.toLinearIsometry.comp (L x)) id
    (fun y => F'.model strength₁ point y+
      readTensor (F'.reader strength₁ y) (packetAcceleration packet' center scale y)) =
      (fun y => F.model strength₁ point y+
        readTensor (F.reader strength₁ y) (packetAcceleration packet center scale y)) := by
  subst b₁
  rfl

/-- The original-coordinate full model uses the same seed, installed
ordinary stages, incoming pulse, Fourier table and material parameter. -/
def originalPolarTerminalModel (i : «ι») (a : M) (center : Model) : Model→Shape :=
  let inv := pull i
  let point := fun y : Model => center+(terminalWidth:ℝ) • y
  let frame := recipeTerminalFrame names innerData fraction inv point
    (fun y => recipeCarriedAxes initial (seeds.original a) (st (bCount+1)) originalCarry (inv (point y)))
    originalPulse
  let packet := carriedMainPacket (terminalFourierChartData table inv)
    (terminalDebitChartData H₁ inv) (fun v => originalSplit (inv v)) id
  fun y => terminalTensorStressRead material
    (frame.model strength point y+readTensor (frame.reader strength y)
      (packetAcceleration packet center terminalWidth y))

local notation:max "originalModel" i:arg a:arg center:arg =>
  originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=terminalWidth) material i a center

include hh in
/-- The paid critical-coordinate model is exactly the original full model.
No restriction to the kernel, individual rows or a single base point is used. -/
theorem funded_terminal_model_original (i : «ι») (a : M) (center : Model) (start : Local)
    (V K : Set Model) :
    let w := workingShapeWindow (funded i center start) V K
    terminalModelShape material w (actualFrame a i w)=originalModel i a center := by
  intro w
  have cost_eq : w.C=strength := rfl
  have center_eq : w.center=center := rfl
  have scale_eq : w.scale=terminalWidth := rfl
  have point_eq : w.point=(fun y : Model => center+(terminalWidth:ℝ) • y) := rfl
  have main_eq : w.main=carriedMainPacket (terminalFourierChartData table (pull i))
      (terminalDebitChartData H₁ (pull i))
      (fun v => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp (originalSplit ((pull i) v))) id := rfl
  have frame_eq := measured_polar_frame_eq «D» raw z m ρ θ ds χ ε strength weight weak fields
    u height s h₇ place.smooth hh place.immersive place.door rooms names seeds
    width α pulseWidth αp doors a (pull i) w.point
  change (fun y => terminalTensorStressRead material
    ((actualFrame a i w).model w.C w.point y+
      readTensor ((actualFrame a i w).reader w.C y)
        (packetAcceleration w.main w.center w.scale y)))=originalModel i a center
  rw [frame_eq]
  simp only [cost_eq,center_eq,scale_eq,point_eq,main_eq]
  have exact_tensor := carried_recipe_model_index (inventory_target_size «D» h₇)
    names innerData fraction (pull i) (fun y : Model => center+(terminalWidth:ℝ) • y)
    (fun y => recipeCarriedAxes initial (seeds.original a) (st (bCount+1)) originalCarry
      ((pull i) (center+(terminalWidth:ℝ) • y)))
    originalPulse (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun v => originalSplit ((pull i) v)) strength center terminalWidth
  have exact_read := congrArg
    (fun F : Model→HeldShapeTensor n qFrame => fun y => terminalTensorStressRead material (F y)) exact_tensor
  simpa only [originalPolarTerminalModel,inventoryGraphCoordinates_index «D» h₇] using exact_read

include hh in
/-- Equality survives ordinary differentiation on every point of the native
chart, with no differentiability premise or pointwise substitution. -/
theorem funded_terminal_model_full_jet (i : «ι») (a : M) (center : Model) (start : Local)
    (V K : Set Model) :
    let w := workingShapeWindow (funded i center start) V K
    physicalShapeJetAt (terminalModelShape material w (actualFrame a i w)) =
      physicalShapeJetAt (originalModel i a center) := by
  intro w
  exact congrArg (fun model : Model→Shape => physicalShapeJetAt model)
    (funded_terminal_model_original (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) material i a center start V K)


section FullOriginalOperator

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)

local notation "Shape₀" => Fibre→L[ℝ] CriticalEmbedding.E qFrame
local notation "Paid₀" => CriticalEmbedding.E (bCount+1)
local notation "Phi₀" => masterSlowMap (fundedTorusAxis n) raw
local notation:max "model₀" i:arg a:arg center:arg =>
  originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=terminalWidth) tensor i a center

/-- The fast part is the angular derivative of the original packet, read
through the actual frame at the same material point. -/
def originalPolarFastOperator (basis₀ : Module.Basis (Fin n) ℝ Model) (c a : M)
    (center y : Model) : Model→L[ℝ] Shape₀ :=
  let inv := (extChartAt IM c).symm
  let x := inv (center+(terminalWidth:ℝ) • y)
  let carrier := completeObservationMap names (Nrm x) (seeds.basis a x)
  let u₀ := (extChartAt IM c) x
  let angle := centeredMaterialAngle Phi₀ (terminalWidth:ℝ) x
  let phase := Phi₀ ∘ inv
  let packet := originalHistoryPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    radius₁ B spray q c innerData columns initial prior valid carry pulseWidth
  let join := joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
    (chartMaterialStressFrame tensor basis₀ c).symm.toContinuousLinearMap
  let angular := join.comp ((fderiv ℝ (packet u₀) angle).comp (fderiv ℝ phase u₀))
  (ContinuousLinearMap.compL ℝ Fibre (Paid₀×Amb) (CriticalEmbedding.E qFrame) carrier).comp angular

local notation:max "fast₀" basis₀:arg c:arg a:arg center:arg y:arg =>
  originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=terminalWidth) tensor basis₀ c a center y

local notation:max "fullAt₀" basis₀:arg c:arg a:arg center:arg y:arg hy:arg P:arg V:arg L:arg =>
  ElectedFullOperatorAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s)
    (hu:=place.smooth) (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door)
    (weak:=weak) (fields:=fields) (radii:=width) (slopes:=α) (rp:=pulseWidth) (up:=αp) (gap:=doors)
    (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor basis₀ c center terminalWidth y hy P V L

include hh in
/-- The already proved whole-operator estimate supplies the product jet
distance for the actual critical model, with its value fixed exactly. -/
theorem funded_terminal_model_operator_distance (basis₀ : Module.Basis (Fin n) ℝ Model)
    (i : «ι») (c a : M) (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (center : Model) (start : Local) (V K : Set Model) (y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target) (P valuePrice framePrice : ℝ)
    (full : fullAt₀ basis₀ c a center y hy P valuePrice framePrice) :
    let w := workingShapeWindow (funded i center start) V K
    _root_.Dist.dist (physicalShapeJetAt (terminalModelShape tensor w (actualFrame a i w)) y)
      (model₀ i a center y,fast₀ basis₀ c a center y) ≤
      completePacketOutputBound bCount ((2*n-1)-n) *
        (P*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
          (terminalWidth:ℝ)*framePrice*valuePrice) := by
  intro w
  have model_eq := funded_terminal_model_original (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor i a center start V K
  rw [model_eq]
  have inv_eq : (pull i)=((extChartAt IM c).symm : Model→M) :=
    congrArg (fun e : PartialEquiv M Model => (e.symm : Model→M)) chart
  have bound : ‖fderiv ℝ (model₀ i a center) y-fast₀ basis₀ c a center y‖ ≤
      completePacketOutputBound bCount ((2*n-1)-n) *
        (P*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
          (terminalWidth:ℝ)*framePrice*valuePrice) := by
    simpa only [ElectedFullOperatorAt,originalPolarTerminalModel,originalPolarFastOperator,inv_eq] using full
  change max (_root_.Dist.dist (model₀ i a center y) (model₀ i a center y))
    (_root_.Dist.dist (fderiv ℝ (model₀ i a center) y) (fast₀ basis₀ c a center y)) ≤ _
  rw [dist_self,dist_eq_norm,max_eq_right (norm_nonneg _)]
  exact bound

include hh in
/-- Consume the genuine installed-to-model comparison and the full fast
operator at one observation. The installation error remains the previously
purchased cap plus ratio plus terminal amplitude. -/
theorem OriginalPolarShapeJetAt.frozen_target
    (basis₀ : Module.Basis (Fin n) ℝ Model) (i : «ι») (c a : M)
    (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (center : Model) (start : Local) (radius : ℝ)
    (real : OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      tensor i a center start radius)
    (y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (P valuePrice framePrice : ℝ)
    (full : fullAt₀ basis₀ c a center y hy P valuePrice framePrice)
    (paid : completePacketOutputBound bCount ((2*n-1)-n) *
      (P*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
        (terminalWidth:ℝ)*framePrice*valuePrice)≤radius/4) :
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let frame := actualFrame a i w
    let shape := physicalMaterialShapeRow tensor w.μ
      (nativePosition (Fout ∘ (pull i)) center terminalWidth)
      (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
    y∈V →
      DifferentiableAt ℝ shape y ∧
      _root_.Dist.dist (physicalShapeJetAt shape y) (model₀ i a center y,fast₀ basis₀ c a center y)<3*radius/4 := by
  intro w₀ V w frame shape inside
  have actual := real y inside
  have model_distance := funded_terminal_model_operator_distance (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ i c a chart center start V V y hy P valuePrice framePrice full
  exact ⟨actual.1,actual.2.2.2 _ (model_distance.trans paid)⟩


include hh in
/-- The original polar cover supplies the complete target estimate at every
material point. The same point and the same chosen frame are then used by
the actual installed comparison; no model-distance premise is accepted. -/
theorem funded_polar_complete_target
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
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
    ∃ a∈rooms.centers,∀ center : «ι»→Model,∃ y : Model,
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
      ∃ hy : center i+(terminalWidth:ℝ) • y∈e.target,
        center i+(terminalWidth:ℝ) • y=atlas.chart i x ∧ e.symm (center i+(terminalWidth:ℝ) • y)=x ∧
        atlas.chart i x∈roomBase a ∧
        ∀ start : Local,
          let w₀ := funded i (center i) start
          let V := w₀.point ⁻¹' roomBase a
          let w := workingShapeWindow w₀ V V
          let frame := actualFrame a i w
          let shape := physicalMaterialShapeRow tensor w.μ
            (nativePosition (Fout ∘ (pull i)) (center i) terminalWidth)
            (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
          _root_.Dist.dist (physicalShapeJetAt (terminalModelShape tensor w frame) y)
            (model₀ i a (center i) y,fast₀ basis₀ (chart i) a (center i) y)≤fee ∧
          ∀ radius : ℝ,
            OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
              (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
              tensor i a (center i) start radius →
            fee≤radius/4 →
            DifferentiableAt ℝ shape y ∧
              _root_.Dist.dist (physicalShapeJetAt shape y)
                (model₀ i a (center i) y,fast₀ basis₀ (chart i) a (center i) y)<3*radius/4 := by
  obtain ⟨a,member,supply⟩ := funded_polar_material_operator_price
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=height) (h₀:=s) (h₇:=h₇)
    (hu:=place.smooth) (heightSmooth:=hh) (hi:=place.immersive) (door:=place.door)
    (weak:=weak) (fields:=fields) (radii:=width) (slopes:=α) (rp:=pulseWidth) (up:=αp) (polarGap:=doors)
    (names:=names) (rooms:=rooms) (seeds:=seeds)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor href rawSmooth solve.2.1 hs rangeχ marked basis₀ g immRef rad geom rot hd hflag hsite
    smoothWeight chart charts x
  refine ⟨a,member,?_⟩
  intro center
  obtain ⟨y,hy,value,physical,inside,reads,operator⟩ := supply center terminalWidth
  refine ⟨y,hy,value,physical,inside,?_⟩
  intro start
  let i := rooms.chart a
  let w₀ := funded i (center i) start
  let V := w₀.point ⁻¹' roomBase a
  have native_inside : y∈V := by
    change center i+(terminalWidth:ℝ) • y∈roomBase a
    rw [value]
    exact inside
  have distance := funded_terminal_model_operator_distance (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) (center i) start V V y hy _ _ _ operator
  refine ⟨distance,?_⟩
  intro radius real paid
  exact OriginalPolarShapeJetAt.frozen_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) (center i) start radius real y hy _ _ _ operator paid native_inside


include hh rawSmooth in
/-- The frozen value and fast derivative are the complete free material
packet at the actual angular lift and incoming pulse phase. This identity
precedes any periodic reduction or choice of an early signed cell. -/
theorem original_polar_frozen_packet
    (basis₀ : Module.Basis (Fin n) ℝ Model) (i : «ι») (c a : M)
    (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (center y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h)) :
    let x := (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)
    let u₀ := (extChartAt IM c) x
    let angle := centeredMaterialAngle Phi₀ (terminalWidth:ℝ) x
    let pulse := (pulseWidth:ℝ)⁻¹*innerData.pulsePhase x
    let point := (u₀,angle,pulse)
    let free := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q c
    let join := joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
      (chartMaterialStressFrame tensor basis₀ c).symm.toContinuousLinearMap
    let carrier := completeObservationMap names (Nrm x) (seeds.basis a x)
    let insert := (ContinuousLinearMap.inr ℝ Model ((Fin (n/20)→ℝ)×ℝ)).comp
      (ContinuousLinearMap.inl ℝ (Fin (n/20)→ℝ) ℝ)
    let speed := fderiv ℝ (Phi₀ ∘ (extChartAt IM c).symm) u₀
    model₀ i a center y=carrier.comp (join (free point)) ∧
      fast₀ basis₀ c a center y=
        (ContinuousLinearMap.compL ℝ Fibre (Paid₀×Amb) (CriticalEmbedding.E qFrame) carrier).comp
          (join.comp ((fderiv ℝ free point).comp (insert.comp speed))) := by
  intro x u₀ angle pulse point free join carrier insert speed
  have hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
  have at_inv : (extChartAt IM c).symm u₀=x := (extChartAt IM c).left_inv hx
  have at_center : u₀=center+(terminalWidth:ℝ) • y := (extChartAt IM c).right_inv hy
  let history := originalHistoryPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    radius₁ B spray q c innerData columns initial prior valid carry pulseWidth
  let observed := centeredShapeObservation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    radius₁ B spray q c innerData columns initial prior valid carry pulseWidth tensor (terminalWidth:ℝ) x
  have packetAt (β : Fin (n/20)→ℝ) : free (u₀,β,pulse)=history u₀ β := by
    have exactValue := freeMaterialPacket_on_history basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q c
      innerData columns initial prior valid carry pulseWidth rfl u₀ β
    simpa only [at_inv] using exactValue
  have packetFn : (fun β : Fin (n/20)→ℝ => free (u₀,β,pulse))=history u₀ :=
    funext packetAt
  constructor
  · have original := elected_model_observation_germ_with_frame
      («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s)
      (hu:=place.smooth) (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door)
      (weak:=weak) (fields:=fields) (radii:=width) (slopes:=α) (rp:=pulseWidth) (up:=αp) (gap:=doors)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (same:=seeds.original_columns a) (horizontal:=seeds.horizontal_read a)
      (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
      (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
      tensor rawSmooth solve.2.1 hs rangeχ marked basis₀ g immRef rad geom rot c center terminalWidth y hy
    have inv_eq : (pull i)=((extChartAt IM c).symm : Model→M) :=
      congrArg (fun e : PartialEquiv M Model => (e.symm : Model→M)) chart
    have value : model₀ i a center y=carrier.comp (observed (center+(terminalWidth:ℝ) • y)) := by
      simpa only [originalPolarTerminalModel,inv_eq] using original.2.1
    have centered : observed u₀=join (history u₀ angle) := by
      change join (history u₀ (angle+(terminalWidth:ℝ)⁻¹ •
        ((Phi₀ ∘ (extChartAt IM c).symm) u₀-Phi₀ x)))=_
      rw [Function.comp_apply,at_inv,sub_self,smul_zero,add_zero]
    rw [←at_center] at value
    exact value.trans (congrArg (fun Z : Fibre→L[ℝ] (Paid₀×Amb) => carrier.comp Z)
      (centered.trans (congrArg join (packetAt angle).symm)))
  · let Ω := (extChartAt IM c).target ×ˢ
      (univ : Set ((Fin (n/20)→ℝ)×ℝ))
    have openΩ : IsOpen Ω := (isOpen_extChartAt_target (I:=IM) c).prod isOpen_univ
    have atΩ : point∈Ω := ⟨(extChartAt IM c).map_source hx,mem_univ _⟩
    have regular := freeMaterialPacket_smooth basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q c
      smoothWeight rawSmooth hd hflag hsite solve.2.1
    have differentiated : DifferentiableAt ℝ free point :=
      (regular.contDiffAt (openΩ.mem_nhds atΩ)).differentiableAt (by simp)
    have insideDerivative := (hasFDerivAt_const (𝕜:=ℝ) angle u₀).prodMk
      ((hasFDerivAt_id (𝕜:=ℝ) angle).prodMk (hasFDerivAt_const (𝕜:=ℝ) angle pulse))
    have restriction : HasFDerivAt (fun β : Fin (n/20)→ℝ => free (u₀,β,pulse))
        ((fderiv ℝ free point).comp insert) angle := by
      convert differentiated.hasFDerivAt.comp angle insideDerivative using 1 <;>
        ext v <;> rfl
    have angularDerivative : fderiv ℝ (history u₀) angle=(fderiv ℝ free point).comp insert := by
      rw [←packetFn]
      exact restriction.fderiv
    change (ContinuousLinearMap.compL ℝ Fibre (Paid₀×Amb) (CriticalEmbedding.E qFrame) carrier).comp
      (join.comp ((fderiv ℝ (history u₀) angle).comp speed))=_
    rw [angularDerivative]
    rfl

end FullOriginalOperator

end ExactOriginalModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
