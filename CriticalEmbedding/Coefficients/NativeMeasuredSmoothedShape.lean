import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory

/-! The stress operator and full spatial first jet of the comparison
map used in a physical transfer block, measured in the original polar
frame. The argument uses the fixed two-column allowance. -/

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
local notation "accel" B q y i => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e ratios p t cost => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B spray q pulse => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse


variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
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
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "table" => Th time
local notation "zeroValue" x v w => (formalTrigMean ((table).residualGram H₁ A x v w) +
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
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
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
local notation "startAt" i win fund rad => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i win fund rad => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))


variable {atlas}
variable (U : PrefixChartCollars atlas bCount)
local notation "Pheight" => criticalHeightReadout n h₇
local notation "path" => nativeInstalledHistory innerData paid physical width α pulseWidth αp Fout

local notation "Receipt" i J U₀ init history lead tail =>
  ElectedTerminalReceiptAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=materialRawDecode q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i y start => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i y start => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)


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
local notation "actualFrame" a i w => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) (w).point
local notation "critValid" => (critical_history_valid «D» h₇ innerData columns u height s).mpr valid
local notation "critDoors" => (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp).mpr doors


open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare Model)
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
  let frame := actualFrame a i w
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
    dist (physicalShapeJetAt model y) target≤radius/4 →
    dist (physicalShapeJetAt shape y) target<radius

/-- On a true preselected polar room every native point in the working
set belongs to the observation set used to buy the reference jet. -/
private theorem polar_native_room_observed (a : M) (centers : «ι»→Model) (e : Scale) :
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
  let frame := actualFrame a i w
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
      state.amplitude≤installedQuarticAmplitude atlas blocks requestCaps guard positive →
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
  exact funded_smoothed_shape_on_state (hh:=hh) (place:=place) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (spray:=spray)
    (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (cap:=cap) (fund:=fund) (τ:=τ) (terminalWidth:=terminalWidth)
    material blocks a centers (starts i (centers i)) small μpos μone radius cap₂ guard positive
    guarded early heightOk.1 elliptic (first centers).1 j state budget entered low cols jet

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
