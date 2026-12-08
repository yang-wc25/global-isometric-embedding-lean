import CriticalEmbedding.Coefficients.NativeNamedAnalyticWindow
import CriticalEmbedding.Coefficients.NativePolarSeedElection

/-! Complete post-pulse axis and cutoff estimates for the original
material program. Its analytic first table, chart centers, prices and
normal seeds are read from one execution. -/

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


local notation "debit" held τ t => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held => innerPulseRecipe D raw z m ρ θ ds χ ε held weight
local notation "col" held u p => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φ" => solvedScalarFamily (nativeMeasuring D) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x) ε


open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame≃Fin bCount⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held u pl =>
  OriginalPolarSeeds D raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names
local notation "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation "ballAt" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "initialBall" a => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)

/-- The local frame in these bounds is the original carried frame of
the already selected base, widths and horizontal map. -/
def OriginalPolarAxisRows (J : ℕ) (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ)
    (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Scale) (width : Fin bCount→Scale) (p : Scale) (bill : ℝ) : Prop :=
  ∀ a∈rooms.centers,let e := atlas.chart (rooms.chart a)
    let cd := (recipe held).inChart e
    let cb := (criticalHistoryColumns D h₇ (col held u pl)).inChart e
    let init := (criticalF u) ∘ (e.symm : Model→M)
    let axis := fun (i : Fin qFrame) x =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) i)).val
    let prior := ordinaryPrefix (n:=n) cd cb init width (fun i => A*prefixRatio t i.castSucc) bCount
    let post := pulseStep (n:=n) cd cb prior p (A*(pulseR t))
    (∀ i,ContDiffOn ℝ ∞ (post.read (axis i)) (ballAt a) ∧
      WeightedJetBound J p (ballAt a) (post.read (axis i)) bill) ∧
    ∀ j (S : Set Model),S⊆ballAt a →
      JetBudget J p (ballAt a) S (fraction j ∘ (e.symm : Model→M)) 2

def OriginalMeasuredPolarHistory (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : ι → HistoryPrices) (fees : ι → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u pl,∀ bound>(0:ℝ),∃ base : Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Scale) (p e : Scale),
      let paid := criticalHistoryColumns D h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : ι → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- Preserve the numerical bound for the very old error carried into
the physical shape window and the analytic entrance. -/
def OriginalTightPolarHistory (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : ι → HistoryPrices) (fees : ι → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u pl,∀ bound>(0:ℝ),∃ base : Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Scale) (p e : Scale),
      let paid := criticalHistoryColumns D h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : ι → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- Select the original graph inside the preassigned frame ceiling.
The measured analytic and shape estimates, the weighted weak start
and the complete local bases belong to a single funded family. -/
theorem elect_original_tight_polar_history (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts D z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices D raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : ι → HistoryPrices,
          ∃ fees : ι → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,radius,hL,hα,hr,one,buyClass⟩ := prepaid_measured_analytic_refinement atlas unitCutoff g
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  obtain ⟨family,pricesAt,observe⟩ := exists_physicalBlockFamily atlas comparison velocity
  let chosen := physicalTransferBlocksOfExitFamily atlas family (fun r => (pricesAt r).1) observe
  have priced : QuarticBlockPrices chosen comparison velocity := pricesAt
  have monoGrade r : (chosen.block r).grade≤(chosen.block (r+1)).grade := by
    rw [(priced r).1,(priced (r+1)).1]
    exact physicalOutputGrade_mono r
  obtain ⟨mc,mcPos,metric,refineAt⟩ := buyClass room positive within chosen monoGrade observe
  refine ⟨chosen,priced,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨collar,charge,hcharge,minimum,hmin,buyHeld⟩ :=
    elect_original_tight_seed_history (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
      (analytic:=initial) (hα:=hp) (guard:=room) (hg:=positive) shapeOrder
      refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices
      mc metric (min_le_right _ _)

  obtain ⟨rooms⟩ := exists_reference_polar_chart_cover refSmooth refImm atlas collar
  refine ⟨collar,rooms,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨R,hR,B₀,a₀,ha₀,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,atRates⟩ := buyHeld held large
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
  refine ⟨axisPrice,haxis,R,hR,B₀,a₀,ha₀,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,ratioSmall,t,ht,amax,hmax,ampSmall,fee,hfee,graph⟩ :=
    atRates ratioCap ratioPos (min amplitudeCap (min 1 axisMax)) (lt_min ampPos (lt_min zero_lt_one hAxisMax))
  refine ⟨τ,hτ,ratioSmall,t,ht,amax,hmax,ampSmall.trans (min_le_left _ _),fee,hfee,?_⟩
  intro A hA
  have twoCaps := hA.2.le.trans (ampSmall.trans (min_le_right _ _))
  have unitA := twoCaps.trans (min_le_left _ _)
  have pulseA := twoCaps.trans (min_le_right _ _)
  have hμ : 0<A*(termR τ t) := mul_pos hA.1 (mul_pos hτ.1 (Finset.prod_pos fun j _ => (ht j).1))
  have stop : A*(termR τ t)≤1 := (mul_le_of_le_one_right hA.1.le
    ((mul_le_of_le_one_right hτ.1.le (Finset.prod_le_one₀ (fun j _ => (ht j).1.le)
      (fun j _ => (ht j).2))).trans hτ.2)).trans unitA
  obtain ⟨η,hη,u,pl,atWidth⟩ := graph A hA
  obtain ⟨seeds⟩ := exists_original_polar_seeds D raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names refSmooth refImm
  let F := criticalF u
  let bank := criticalHistoryColumns D h₇ (col held u pl)
  have valid₀ := actualGraphColumns_valid d₁ f u physicalHeight s pl.smooth (inventoryHeight_smooth D hh)
    pl.immersive pl.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  have valid := (critical_history_valid D h₇ d₁ (col held u pl) u height s).mpr valid₀
  obtain ⟨basisMax,hbasis,basisRows⟩ := rooms.axis_initial_width (d:=d₁) (b:=bank)
    seeds.critical pl.graph_smooth seeds.regular G
  refine ⟨η,hη,u,pl,seeds,?_⟩
  intro bound hb
  obtain ⟨base,boundBase,unitBase,tables,width,p,e,paid,doors,entrance,geometry,firstTable,err,
    initialRows,fixed,cap,capBound,reads,starts,components⟩ :=
    atWidth (min bound (min cutMax basisMax)) (lt_min hb (lt_min hcutMax hbasis))
  have innerWidth := boundBase.trans (min_le_right _ _)
  have preCut := innerWidth.trans (min_le_left _ _)
  have preBasis := innerWidth.trans (min_le_right _ _)
  have physicalRates := paid_chart_rate_identities collar d₁ bank F _ t τ (installedQuarticAmplitude atlas chosen initial room positive/4)
    A base width p e paid
  let slope := A/(base:ℝ)
  have ordinaryRates : (fun i : Fin bCount => A*prefixRatio t i.castSucc)=(fun i => slope*(width i:ℝ)) :=
    physicalRates.1
  have pulseRate : A*(pulseR t)=slope*(p:ℝ) := physicalRates.2.1
  have readSlope i : PrefixChartReadings d₁ bank F (atlas.chart i) (collar.patch i) G width p
      (fun i => slope*(width i:ℝ)) (slope*(p:ℝ)) slope B₀ a₀ column cap := by
    rw [←ordinaryRates,←pulseRate]
    exact reads i
  have past : (previousWidth base width bCount:ℝ)≤base := by
    have step (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        let l : Fin bCount := ⟨j,by omega⟩
        rw [show j+1=l.val+1 from rfl,previousWidth_succ]
        exact (paid.ordinary_nesting l).trans (ih (by omega))
    exact step bCount le_rfl
  have paidCut := cutPaid p ((paid.pulse_nesting.trans past).trans preCut)
  have post := buyAxes d₁ bank F rfl rfl valid seeds.critical base width p A err stages cap unitBase
    hA.1 pulseA paid.ordinary_nesting paid.pulse_nesting initialRows (fun i => fixed.1 i bCount le_rfl) readSlope
  refine ⟨base,boundBase.trans (min_le_left _ _),unitBase,tables,width,p,e,paid,doors,entrance,
    geometry,firstTable,?_,?_,err,initialRows,fixed,cap,capBound,reads,starts,components⟩
  · exact original_measured_analytic_at (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) L α entrance firstTable geometry.1 hμ stop
      (refineAt initial hp (min_le_right _ _))
  · intro a mem proj cd cb init axis prior postRun
    have stage := rooms.stage_collars a
    have inside := stage.2.2.2.2.2.2.1 0
    have startsInChart := stage.2.2.2.2.2.2.2.2.1
    have support := stage.2.2.2.2.2.2.2.2.2
    have toInitial :
        Metric.ball (atlas.chart (rooms.chart a) a) (FundedPolarChartCover.collarRadius (rooms.radius a) 0)
          ⊆ collar.domain (rooms.chart a) 0 := fun x hx =>
      collar.patch_subset_domain _ (Nat.zero_le bCount) ((support x (startsInChart (inside hx))).1)
    have input := ordinary_start_in_room (initialRows (rooms.chart a)).1 toInitial
    have seedRows := basisRows base preBasis a mem slope B₀ a₀ R err hR input
    have done := post a mem seedRows
    constructor
    · simpa only [prior,postRun,ordinaryRates,pulseRate] using done
    · exact paidCut a

/-- Projection of the tight old-error result to the measured history. -/
theorem elect_original_measured_polar_history (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts D z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices D raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : ι → HistoryPrices,
          ∃ fees : ι → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,r,hL,hα,hr,one,atRoom⟩ := elect_original_tight_polar_history
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular ranged
    hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L,α,r,hL,hα,hr,one,?_⟩
  intro δ hδ small compare velocity
  obtain ⟨chosen,quartic,metricFee,mpos,metric,atRequest⟩ := atRoom δ hδ small compare velocity
  refine ⟨chosen,quartic,metricFee,mpos,metric,?_⟩
  intro requested positive initial hp G
  obtain ⟨U,rooms,charge,hhit,minimum,hmin,select⟩ := atRequest requested positive
  refine ⟨U,rooms,charge,hhit,minimum,hmin,?_⟩
  intro held large
  obtain ⟨axis,xa,R,hR,B,a,ha,P,hP,col,hc,fund,hf,hist,fees,bill,hb,pick⟩ := select held large
  refine ⟨axis,xa,R,hR,B,a,ha,P,hP,col,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap hcap amplitudeCap htop
  obtain ⟨τ,hτ,tr,t,ht,maximum,hmax,atop,fee,hfee,graph⟩ := pick ratioCap hcap amplitudeCap htop
  refine ⟨τ,hτ,tr,t,ht,maximum,hmax,atop,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,seeds,atBound⟩ := graph A hA
  refine ⟨η,hη,u,pl,seeds,?_⟩
  intro bound hbound
  obtain ⟨base,small,one,table,width,p,e,pay,doors,entrance,height,first,analytic,axisRows,
    err,start,fixed,cap,_,rest⟩ := atBound bound hbound
  exact ⟨base,small,one,table,width,p,e,pay,doors,entrance,height,first,analytic,axisRows,
    err,start,fixed,cap,rest⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
