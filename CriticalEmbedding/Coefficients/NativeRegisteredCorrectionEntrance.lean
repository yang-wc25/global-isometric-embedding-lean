import CriticalEmbedding.Coefficients.NativeFundedTerminalMapRegularity

/-! The installed correction entrance for the elected pulse and funded
terminal map on the original atlas. A native window uses the outer
cutoff support itself and the material preimage of its working collar.
The only late terminal estimates required from the finite schedule are
the primitive window estimates and their scalar history bound. -/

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

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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
private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B q y i => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e ratios p t cost => electedInnerDebit D raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B spray q pulse => electedFourierTable D raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse


variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin D.beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=H₁.family a x v w)

variable {b D raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : Placed)

local notation "innerData" => innerPulseRecipe D raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight D height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth D hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1


local notation "α" => (fun i : Fin D.beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => D.beforePulse
variable (width : Fin D.beforePulse → Scale) (pulseWidth : Scale)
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
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates D h₇ ∘ (st j).F)
local notation "errs" => ActualMetricHistory.stageError moves rows slope

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates D h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth D hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms D.name core d ds) (terminalWidth : Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength D χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) D H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns D h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "pull" i => ((atlas.chart i).symm : Model → M)
local notation "chartBill" i => nativeInvoicePlan (N := criticalDim n) D z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i win fund rad => withRegisteredNativeInvoice (N := criticalDim n) D H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i win fund rad => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "grade" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry entrySpec.1 entrySpec.2.1
local notation "Prefix" a => nativePrefixGramError innerData paid physical width α pulseWidth αp (atlas.chart a)
local notation "receipt" i U charge hist c₀ c₁ held =>
  ElectedTerminalReceiptAt (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := materialRawDecode q)
    (atlas := atlas) i grade U (fun _ => charge) hist c₀ c₁ held

include hα rawSmooth core copies in
/-- The bound on all copy charges and the lower threshold on the held
strength precede the history prices. The tolerance for the sum of
the three remaining errors follows those prices. -/
theorem original_funded_entry_allowance
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | χ j x=1})
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (U : ι → Set Model) (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target) :
    ∃ charge>0,∃ minimum≥(1:ℝ),∀ held≥minimum,∀ hist : ι → HistoryPrices,
      ∃ budget>0,∃ c₀ c₁ : ℝ,
        (∀ a,receipt a (U a) charge (hist a) c₀ c₁ held) ∧
        ∀ error≤budget,c₀/held^2+c₁*error≤entry/4 := by
  obtain ⟨charge,hcharge,_,c₀,_,first⟩ := elected_funded_atlas_receipt
    (atlas := atlas) (seed := seed) (B := B) (spray := spray) (q := materialRawDecode q)
    (weight := weight) (weak := weak) (fields := fields) (core := core) (copies := copies)
    rawSmooth hsf hds hd marked hn hz grade U opened seen target
  obtain ⟨minimum,one,limit⟩ := terminal_receipt_error_allowance c₀ entry entrySpec.1
  refine ⟨charge,hcharge,minimum,one,?_⟩
  intro held big hist
  obtain ⟨c₁,pos,paid⟩ := first held (one.trans big) hist
  obtain ⟨budget,small,works⟩ := limit held big c₁ pos
  exact ⟨budget,small,c₀,c₁,paid,works⟩

/-- Align a registered base window at the actual material center; its
observations are the full original cutoff support in those coordinates. -/
def alignNativeWindow {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (c : CriticalEmbedding.E n')
    (s : Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with center := c,scale := s,μ := μ,C := held,
    domain := (fun y => c+(s:ℝ) • y) ⁻¹' U,observations := (fun y => c+(s:ℝ) • y) ⁻¹' K}

variable (centers : ι → Model) (U : ι → Set Model)
  (base : ι → Local) (fund : ∀ i,(chartBill i).Entry → ℝ) (rad : ∀ i,(chartBill i).Entry → Scale)
local notation "aligned" i => alignNativeWindow (base i) (centers i) terminalWidth αt strength (U i)
  (tsupport (atlas.cutoff i))
local notation "work" i => workAt i (aligned i) (fund i) (rad i)

include hh in
/-- In the native correction entrance the former smoothness,
identification of local maps, scaled mean, center offset, residual
jet bound and observation coverage now follow from the registered
window on this very inventory graph. -/
theorem registered_original_correction_entry
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap)
    (slopePos : 0<αt) (unit : αt≤1) (down : (terminalWidth:ℝ)≤pulseWidth) (small : (terminalWidth:ℝ)≤1)
    (slowRadius : ℝ) (within : (terminalWidth:ℝ)≤slowRadius)
    (tables : RawHorizontalNativeTables atlas g₀ (H₁.family A) u αt entry grade slowRadius)
    (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a) (target : ∀ a,U a⊆(atlas.chart a).target)
    (cost : ℝ) (low : cost≤entry/4) (early : ∀ a,JetBudget grade pulseWidth (U a) (U a) (Prefix a) (cost*αt^2))
    (hist : ι → HistoryPrices) (charge budget c₀ c₁ : ℝ)
    (reserved : ∀ a,receipt a (U a) charge (hist a) c₀ c₁ strength)
    (allowance : ∀ e≤budget,c₀/strength^2+c₁*e≤entry/4)
    (validWindow : ∀ a,(work a).Valid grade (tsupport (atlas.cutoff a)) (U a) (fun _ => charge))
    (covered : ∀ a,(hist a).Covers (work a)) (lastError : ∀ a,(work a).eOld+(work a).t+(work a).μ≤budget) :
    (∀ a y,y∈atlas.observationSet centers terminalWidth a → ∀ j≤grade,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout (atlas.nativeCharts centers terminalWidth a)) y‖≤entry) ∧
    BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt))
      PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
      (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
    CurrentPhysicalEllipticity g Fout ∧ start₀.low atlas centers terminalWidth=0 ∧ ‖start₀.low atlas centers terminalWidth‖<guard := by
  have smooth := original_funded_terminal_map_smooth (hh := hh) (place := place) (seed := seed) (q := q) (spray := spray)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (width := width) (pulseWidth := pulseWidth)
    (doors := doors) (terminalWidth := terminalWidth) (atlas := atlas)
    refSmooth refImm regular ranged hsf hds hd hs solved slopePos.le unit U opened seen target (fun _ _ => charge)
    (fun a => (base a).mainPrices) (fun a => (base a).tangentPrices) (fun a => (hist a).columnPositive)
  have prefix := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solved (bCount+1) le_rfl
  apply original_installed_correction_entry (hh := hh) (seed := seed) (spray := spray) (q := q) (place := place)
    (width := width) (pulseWidth := pulseWidth) (doors := doors) (rawSmooth := rawSmooth) (core := core)
    (copies := copies) (terminalWidth := terminalWidth) (atlas := atlas) (blocks := blocks)
    (analytic := analytic) (hα := hα) (guard := guard) (hg := hg) hn hz solved metricCap geom first
    slopePos unit down small centers prefix.1 smooth.2.2.2.1 slowRadius within tables U cost opened low early
  intro a y hy
  have mem : centers a+(terminalWidth:ℝ) • y ∈ tsupport (atlas.cutoff a) := by
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff a) (centers a) terminalWidth) at hy
    rwa [nativeOuterCutoff_tsupport] at hy
  let w := work a
  let inv := pull a
  have h := original_working_window_readings (hh := hh) (seed := seed) (spray := spray) (q := q) (place := place)
    (width := width) (pulseWidth := pulseWidth) (doors := doors) (rawSmooth := rawSmooth) (core := core)
    (copies := copies) (terminalWidth := terminalWidth) (atlas := atlas) (a := a)
    (window := aligned a) (fund := fund a) (paint := rad a) refSmooth refImm regular ranged hs solved
    grade (U a) (opened a) (target a) (fun _ => charge) (hist a) c₀ c₁ (reserved a) rfl rfl rfl (validWindow a) (covered a)
  obtain ⟨_,_,old,_,offset,jets,mean⟩ := h
  have valid := validWindow a
  have coord : terminalObservation w.center w.scale (centers a) terminalWidth y=y := by
    change (terminalWidth:ℝ)⁻¹ • (centers a-centers a)+((terminalWidth:ℝ)/(terminalWidth:ℝ)) • y=y
    simp [terminalWidth.property.ne']
  have obs : terminalObservation w.center w.scale (centers a) terminalWidth y∈w.observations := by
    rw [coord]
    exact mem
  exact ⟨seen a mem,w,(w.scale:ℝ)⁻¹ • (Fout-pre) (inv w.center),_,rfl,rfl,valid.openDomain,valid.observed,
    (fun z hz => target a (valid.material hz)),obs,(fun z _ => congrFun old.symm z),offset,jets,mean,
    allowance _ (lastError a)⟩

#print axioms original_funded_entry_allowance
#print axioms registered_original_correction_entry
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
