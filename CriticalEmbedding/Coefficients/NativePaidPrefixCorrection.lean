import CriticalEmbedding.Coefficients.NativeOriginalPreterminalPayment

/-! The native ordinary and pulse history supplies the prefix term,
horizontal table and projection doors in the actual correction entrance.
The normalized pulse-to-terminal width, the cap on the old fitted
shape and the terminal slope are paid before the absolute radius. -/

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
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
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

variable {atlas}
variable (U : PrefixChartCollars atlas bCount)
local notation "ord" t => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t => prefixRatio t (Fin.last bCount)
local notation "termR" τ t => totalRatio τ t

/-- A terminal ratio small enough for the sum of all three late
errors. The factor retained in the old-shape estimate is the one
actually paid by the preterminal chart construction. -/
theorem terminal_ratio_for_paid_prefix (m : ℕ) (goal budget : ℝ) (hg : 0<goal) (hb : 0<budget) :
    ∃ τ∈Ioc (0:ℝ) 1,∀ (t : Fin (m+1) → ℝ), (∀ i,t i∈Ioc 0 1) →
      ∀ A∈Ioc (0:ℝ) 1,∀ old≤τ^2*goal/((m:ℝ)+2),old+τ+A*totalRatio τ t≤budget := by
  let τ := min 1 (budget/(goal+2))
  have den : 0<goal+2 := by linarith only [hg]
  have pos : 0<τ := lt_min zero_lt_one (div_pos hb den)
  have unit : τ≤1 := min_le_left _ _
  have small : τ*(goal+2)≤budget := (le_div_iff₀ den).mp (min_le_right _ _)
  refine ⟨τ,⟨pos,unit⟩,?_⟩
  intro t ht A hA old hOld
  have square : τ^2≤τ := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left unit pos.le
  have denom : 1≤(m:ℝ)+2 := by exact_mod_cast (show 1≤m+2 by omega)
  have divided : τ^2*goal/((m:ℝ)+2)≤τ^2*goal :=
    div_le_self (mul_nonneg (sq_nonneg _) hg.le) denom
  have past := (hOld.trans divided).trans (mul_le_mul_of_nonneg_right square hg.le)
  have ratioPos : 0≤totalRatio τ t := mul_nonneg pos.le (Finset.prod_nonneg fun i _ => (ht i).1.le)
  have ratioSmall : totalRatio τ t≤τ :=
    mul_le_of_le_one_right pos.le (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))
  have last := (mul_le_of_le_one_left ratioPos hA.2).trans ratioSmall
  linarith only [past,last,small]

/-- Only validity of the actual funded and carried local windows and
their inclusion in the previously purchased history prices remain at
this entrance. The old error and the relative width are taken from the
realized prefix. Each window uses the current source and its last map. -/
def RegisteredFinalEntrance (U : ι → Set Model) (τ cap charge : ℝ) (hist : ι → HistoryPrices) : Prop :=
  ∀ (centers : ι → Model) (start : ι → Local)
    (fund : ∀ i,(chartBill i).Entry → ℝ) (rad : ∀ i,(chartBill i).Entry → Scale),
    let equipped := fun i => {start i with t := τ,eOld := cap}
    let base := fun i => alignNativeWindow (equipped i) (centers i) terminalWidth αt strength
      (U i) (tsupport (atlas.cutoff i))
    let w := fun i => workAt i (base i) (fund i) (rad i)
    (∀ i,(w i).Valid grade (tsupport (atlas.cutoff i)) (U i) (fun _ => charge)) →
    (∀ i,(hist i).Covers (w i)) →
    ∃ narrow : (terminalWidth:ℝ)≤1,
      (∀ i y,y∈atlas.observationSet centers terminalWidth i → ∀ j≤grade,
        ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout
          (atlas.nativeCharts centers terminalWidth i)) y‖≤entry) ∧
      BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth narrow blocks.block g Fout ((terminalWidth:ℝ)*αt))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
      CurrentPhysicalEllipticity g Fout ∧ start₀.low atlas centers terminalWidth=0 ∧
        ‖start₀.low atlas centers terminalWidth‖<guard

/-- Consume the Gram account of this prefix in the original correction
entry without another tolerance choice or another horizontal map. -/
theorem paid_prefix_registered_entrance (t : Fin (bCount+1) → ℝ) (τ cap budget charge c₀ c₁ : ℝ)
    (base : Scale) (hbase : (base:ℝ)≤1) (hist : ι → HistoryPrices)
    (payment : NativePrefixPayment U innerData paid physical grade t τ (entry/4) A base width pulseWidth terminalWidth)
    (rat : ratios=ord t) (pr : rp=pulseR t) (tr : rt=termR τ t)
    (tables : RawHorizontalNativeTables atlas g₀ (H₁.family A) u αt entry grade base)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap)
    (slopePos : 0<αt) (unit : αt≤1)
    (reserved : ∀ i,receipt i (U.patch i) charge (hist i) c₀ c₁ strength)
    (allowance : ∀ e≤budget,c₀/strength^2+c₁*e≤entry/4)
    (smallError : cap+τ+αt≤budget) :
    RegisteredFinalEntrance (hh := hh) (place := place) (seed := seed) (q := q) (spray := spray)
      (width := width) (pulseWidth := pulseWidth) (terminalWidth := terminalWidth) (doors := doors)
      (rawSmooth := rawSmooth) (core := core) (copies := copies)
      (blocks := blocks) (analytic := analytic) (hα := hα) (guard := guard) (hg := hg)
      U.patch τ cap charge hist := by
  subst ratios
  subst rp
  subst rt
  intro centers start fund rad equipped baseWindow work validWindow covered
  have narrow := payment.terminal_below_base.trans hbase
  refine ⟨narrow,?_⟩
  exact registered_original_correction_entry (hh := hh) (place := place) (seed := seed) (q := q) (spray := spray)
    (width := width) (pulseWidth := pulseWidth) (terminalWidth := terminalWidth) (doors := doors)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (atlas := atlas)
    (blocks := blocks) (analytic := analytic) (hα := hα) (guard := guard) (hg := hg)
    (centers := centers) (U := U.patch) (base := equipped) (fund := fund) (rad := rad)
    refSmooth refImm regular ranged hsf hds hd hs hn hz solved metricCap geom first slopePos unit
    payment.terminal_below_pulse narrow base payment.terminal_below_base tables
    U.patch_open U.observes U.patch_target (entry/4) le_rfl payment.prefix_gram
    hist charge budget c₀ c₁ reserved allowance validWindow covered (fun _ => smallError)

local notation "debit" held τ t => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held => innerPulseRecipe D raw z m ρ θ ds χ ε held weight
local notation "col" held u p => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)

/-- The elected ratio and fitted-chart cap determine the actual base
window fields in every patch. The target is the original physical
iteration state, including its current ellipticity and zero low mode. -/
def ElectedPrefixCorrectionAt (held charge upper lower stages columnPrice error : ℝ) (hist : ι → HistoryPrices) (τ : ℝ)
    (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound> (0:ℝ),∃ base : Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Scale) (p e : Scale),
      let paid := criticalHistoryColumns D h₇ (col held u pl)
      let run := realize (n := n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n := n) (run j).F (run (j+1)).F,
      FixedPrefixChartPrices U (recipe held) paid (criticalF u) grade t τ (entry/4) A base width p
        upper lower stages columnPrice error ∧ ∃ cap : ℝ,
        (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) grade
          width p (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower columnPrice cap) ∧
        RegisteredFinalEntrance (hh := hh) (place := pl) (seed := seed) (q := q) (spray := spray)
          (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := held)
          (width := width) (pulseWidth := p) (terminalWidth := e) (doors := doors)
          (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := blocks)
          (analytic := analytic) (hα := hα) (guard := guard) (hg := hg) U.patch τ cap charge hist

/-- Buy the event charges first. The held strength fixes the chart
ellipticity and ordinary and pulse prices. Those prices are available
when the history prices are set. Then choose the terminal ratio, the
ordinary ratios, the amplitude and the responding horizontal map. -/
theorem elected_paid_prefix_correction
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1})
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices D raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap) :
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>0,∃ minimum≥(1:ℝ),
      ∀ held≥minimum,∃ upper> (0:ℝ),∃ lower>0,∃ stages>0,∃ columnPrice>0,
      ∀ hist : ι → HistoryPrices,∃ τ∈Ioc (0:ℝ) 1,
        ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ error>0,∃ maxA>0,∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
        ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          ElectedPrefixCorrectionAt (hh := hh) (seed := seed) (spray := spray) (q := q) (rawSmooth := rawSmooth)
            (core := core) (copies := copies) (blocks := blocks) (analytic := analytic) (hα := hα)
            (guard := guard) (hg := hg) U held charge upper lower stages columnPrice error hist τ t A fee η u pl := by
  classical
  obtain ⟨U⟩ := exists_prefix_chart_collars atlas bCount
  obtain ⟨charge,hcharge,minimum,one,reserve⟩ := original_funded_entry_allowance
    (blocks := blocks) (analytic := analytic) (hα := hα) (guard := guard) (hg := hg)
    (seed := seed) (spray := spray) (q := q) (rawSmooth := rawSmooth) (core := core) (copies := copies)
    (weight := weight) (weak := weak) (fields := fields)
    hsf hds hd layer hn hz U.patch U.patch_open U.observes U.patch_target
  refine ⟨U,charge,hcharge,minimum,one,?_⟩
  intro held hheld
  have hheld' : 0<held := zero_lt_one.trans_le (one.trans hheld)
  obtain ⟨upper,hu,lower,hl,stages,hp,columnPrice,hc,early⟩ := original_preterminal_early
    (hh := hh) (seed := seed) (spray := spray) (q := q) U grade
    refSmooth refImm regular ranged hheld' solved prices hn hz
  refine ⟨upper,hu,lower,hl,stages,hp,columnPrice,hc,?_⟩
  intro hist
  obtain ⟨budget,hbud,c₀,c₁,receipts,allow⟩ := reserve held hheld hist
  have he : 0<entry/4 := div_pos entrySpec.1 (by norm_num)
  obtain ⟨τ,htau,error⟩ := terminal_ratio_for_paid_prefix bCount (entry/4) budget he hbud
  obtain ⟨t,ht,fit,hfit,amax,hmax,fee,hfee,response⟩ := early (entry/4) he τ htau entry entrySpec.1
  refine ⟨τ,htau,t,ht,fit,hfit,min amax 1,lt_min hmax zero_lt_one,fee,hfee,?_⟩
  intro A hA
  have orig : A∈Ioo 0 amax := ⟨hA.1,hA.2.trans_le (min_le_left _ _)⟩
  have unitA : A∈Ioc (0:ℝ) 1 := ⟨hA.1,hA.2.le.trans (min_le_right _ _)⟩
  obtain ⟨positive,unit,η,hη,u,pl,paid⟩ := response A orig
  refine ⟨η,hη,u,pl,?_⟩
  intro bound positiveBound
  obtain ⟨base,hbase,small,table,width,p,e,payment,chartPrices,doors⟩ := paid.2 bound positiveBound
  obtain ⟨old,read⟩ := chartPrices.2
  let cap := min old (τ^2*(entry/4)/((bCount:ℝ)+2))
  refine ⟨base,hbase,small,table,width,p,e,payment,doors,chartPrices,cap,?_,?_⟩
  · intro i
    have eqn : cap=old := min_eq_left (read i).1
    rw [eqn]
    exact (read i).2
  · exact paid_prefix_registered_entrance (hh := hh) (place := pl) (seed := seed) (spray := spray)
      (q := q) (width := width) (pulseWidth := p) (terminalWidth := e) (doors := doors)
      (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := blocks)
      (analytic := analytic) (hα := hα) (guard := guard) (hg := hg) (U := U)
      t τ cap budget charge c₀ c₁ base small hist payment rfl rfl rfl table refSmooth refImm
      regular ranged hsf hds hd hheld' hn hz solved metricCap geom first positive unit receipts allow
      (error t ht A unitA cap (min_le_right _ _))

#print axioms terminal_ratio_for_paid_prefix
#print axioms paid_prefix_registered_entrance
#print axioms elected_paid_prefix_correction
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
