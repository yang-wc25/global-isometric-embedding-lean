import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Sum

/-! Smoothed terminal stress jets on one elected critical-dimensional
installation, with the positive terminal width and material centers
that generated its measured jet tables. -/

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

variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "grade" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry entrySpec.1 entrySpec.2.1
local notation "Prefix" a => nativePrefixGramError innerData paid physical width α pulseWidth αp (atlas.chart a)
local notation "receipt" i U charge hist c₀ c₁ held =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := materialRawDecode q)
    (atlas := atlas) i grade U (fun _ => charge) hist c₀ c₁ held

variable {atlas}
variable (U : PrefixChartCollars atlas bCount)
local notation "ord" t => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t => prefixRatio t (Fin.last bCount)
local notation "termR" τ t => totalRatio τ t


local notation "debit" held τ t => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation "col" held u p => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε


open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame≃Fin bCount⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held u pl =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names
local notation "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation "ballAt" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "initialBall" a => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)


open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare Model)

/-- Keep the extreme widths and funded centers together with the
first-table estimate and the joint demand/shape state at every block. -/
def OriginalSmoothedShapeHistory (radius L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u pl,∀ bound>(0:ℝ),∃ base : Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Scale) (p e : Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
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
        ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalRefinedShapeStates (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
              material blocks analytic guard hg starts L₀ α₀ radius

theorem OriginalMeasuredShapeHistory.smoothed
    (radius L₀ α₀ ax R : ℝ) (shapeOrder G : ℕ) (charge fund B₀ low P column bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (μpos : 0<A*totalRatio τ t) (μone : A*totalRatio τ t≤1) (cap₂ : ℝ) (priced : guard≤cap₂)
    (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas material radius cap₂)
    (source : OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (rooms:=rooms) (names:=names)
      material radius L₀ α₀ ax R shapeOrder G charge fund B₀ low P column bill hist fees held τ t A fee η u pl) :
    OriginalSmoothedShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (rooms:=rooms) (names:=names)
      material radius L₀ α₀ shapeOrder G charge fund bill hist fees held τ t A fee η u pl := by
  obtain ⟨seeds,bases⟩ := source
  refine ⟨seeds,?_⟩
  intro bound positive
  obtain ⟨base,limited,unit,rawTables,width,p,e,payment,doors,entrance,heightOk,first,analyticAt,
    axisAt,err,init,fixed,oldCap,oldBound,reads,starts,receipts,shape⟩ := bases bound positive
  refine ⟨base,limited,unit,rawTables,width,p,e,payment,doors,entrance,heightOk,first,
    oldCap,oldBound,starts,receipts,?_⟩
  exact original_refined_shape_states (seeds:=seeds) (doors:=doors) (seed:=seed) (spray:=spray)
    (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (cap:=oldCap) (fund:=fund)
    (τ:=τ) (terminalWidth:=e) material blocks analytic hα guard hg starts L₀ α₀ radius cap₂
    μpos μone priced early heightOk entrance first analyticAt shape

/-- A single early tolerance controls the smoothed native stress jet
of every state entered by the original quartic schedule. -/
theorem elect_original_smoothed_shape_history (tolerance : ℝ) (hTolerance : 0<tolerance)
    (shapeOrder : ℕ) (hShape : 1≤shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ fund>(0:ℝ),∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,0≤bill ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalSmoothedShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α shapeOrder G charge fund bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,elect⟩ :=
    elect_original_measured_shape_history (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      material tolerance hTolerance shapeOrder hShape unitCutoff refSmooth refImm regular ranged
      hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,?_⟩
  intro room positive cap compare velocity
  obtain ⟨chosen,quartic,mc,mcPos,metric,atRequest⟩ := elect room positive cap compare velocity
  refine ⟨chosen,quartic,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨U,rooms,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨U,rooms,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨ax,hx,R,hR,B₀,low,hl,P,hP,column,hc,fund,hf,hist,fees,bill,hb,pick⟩ := atHeld held large
  refine ⟨fund,hf,hist,fees,bill,hb,?_⟩
  intro tcap htcap acap hacap
  obtain ⟨τ,hτ,below,t,ht,maxA,maxPos,within,fee,hfee,atA⟩ := pick tcap htcap (min acap 1) (lt_min hacap zero_lt_one)
  refine ⟨τ,hτ,below,t,ht,maxA,maxPos,within.trans (min_le_left _ _),fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,stored⟩ := atA A hA
  have posμ : 0<A*totalRatio τ t := mul_pos hA.1 (mul_pos hτ.1 (Finset.prod_pos fun j _ => (ht j).1))
  have unitRate : totalRatio τ t≤1 :=
    (mul_le_of_le_one_right hτ.1.le (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2
  have unitμ := (mul_le_of_le_one_right hA.1.le unitRate).trans ((hA.2.le.trans within).trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,?_⟩
  exact OriginalMeasuredShapeHistory.smoothed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=positive) (U:=U) (rooms:=rooms) (names:=names)
    material tolerance L α ax R shapeOrder G charge fund B₀ low P column bill hist fees held τ t A fee η u pl
    posμ unitμ cap₂ (cap.trans guarded) smoothTwo stored


/-- The actual last map of the selected history, in the literal critical
Euclidean target. This definition retains the same pulse and terminal
widths and the same projection doors as its correction certificates. -/
def originalMeasuredTerminalMap : M → Target := Fout

section SignedMetricHistory

open Module CriticalEmbedding.SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)

local notation "signedShell" basis₀ chart i =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) tensor g (originalCutoffBody atlas chart i)


section NormalMeanConsumer

local notation "Stateₙ" => PhysicalIterationState (n:=n) (M:=M)

variable (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)
variable (fund cap τ : ℝ)

local notation "measuredRow" a₀ c₀ w₀ small₀ j₀ p₀ =>
  originalSmoothedPolarOperator (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) tensor blocks a₀ c₀ w₀ small₀ j₀ p₀

/-- One physical comparison state has a normal-mean chart with the actual
row, its complete first derivative, and the original smoothed tensor.
Its local payment covers every true unit kernel stress in a closed ball. -/
def OriginalNormalMeanState
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : Stateₙ) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model) : Prop :=
  let i := rooms.chart a
  let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  let e := native.chart i
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let current := installedPosition Fout state.position σ
  let demand := originalTransferDemand g current σ state.amplitude
  let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
    native.cutoff state.position demand
  let comparison := installedPosition Fout pair.1 σ
  let row := measuredRow a centers start small stage state
  let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
  ∃ N : NormalMeanChart Fibre qFrame comparison e σ,
    e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
    N.row y=row y ∧ fderiv ℝ N.row y=fderiv ℝ row y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
    OriginalNormalMeanRooms (names:=names) (place:=place) (doors:=doors) (hh:=hh)
      (width:=width) (pulseWidth:=pulseWidth) (g:=g) (atlas:=atlas)
      (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i x hx N y ∧
    FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i N y
      (fun z₀ => centers i+(terminalWidth:ℝ) • z₀) forcing

/-- The slot, budget, terminal map and native charts are those of one
signed iteration. The normal chart and its finite local payments are
constructed after reaching a state, without changing its earlier prices. -/
def OriginalNormalMeanIteration
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (request : ℕ→ℝ) (room : ℝ) (roomPos : 0<room)
    (starts : «ι»→Model→Local) (L₀ α₀ : ℝ) : Prop :=
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
    (∀ j,0<budget j ∧ budget j≤request j) ∧ budget 0=request 0 ∧
    installedQuarticAmplitude atlas blocks budget room roomPos=
      installedQuarticAmplitude atlas blocks request room roomPos ∧
    EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room roomPos ∧
    ∀ x : M,∃ y : Model,
      let a := slot x
      let i := rooms.chart a
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
      ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : Stateₙ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request room roomPos →
        state.amplitude≤finiteExitCap atlas blocks budget room roomPos stage →
        ‖state.low atlas centers terminalWidth‖≤room →
        PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state ∧
        OriginalNormalMeanState (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
          (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
          (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
          (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
          tensor basis₀ metric coords chart law support r a centers (starts i (centers i))
          small stage state x hx y

include hh in
/-- Convert the entire full-rank iteration, rather than an independently
chosen pointwise geometry. Both hypotheses on the amplitude, the low
bound and the standard-class certificate stay exactly those of the source. -/
theorem OriginalSignedIteration.normal_mean_iteration
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (request : ℕ→ℝ) (room : ℝ) (roomPos : 0<room)
    (starts : «ι»→Model→Local) (L₀ α₀ : ℝ)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (source : OriginalSignedIteration (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r request room roomPos starts L₀ α₀ true) :
    OriginalNormalMeanIteration (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r request room roomPos starts L₀ α₀ := by
  obtain ⟨slot,member,states⟩ := source
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨small,budget,bounds,zero,same,reference,atPoint⟩ := states centers
  refine ⟨small,budget,bounds,zero,same,reference,?_⟩
  intro x
  obtain ⟨y,coordinates,hx,atState⟩ := atPoint x
  refine ⟨y,coordinates,hx,?_⟩
  intro stage state standard amplitude entered low
  obtain ⟨analyticHere,ranked⟩ := atState stage state standard amplitude entered low
  refine ⟨analyticHere,?_⟩
  exact reached_finite_normal_mean_prices_all (names:=names) (rooms:=rooms)
    (width:=width) (pulseWidth:=pulseWidth) (hh:=hh) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (doors:=doors) (blocks:=blocks) (tensor:=tensor) basis₀ metric positive coords chart preferred
    law support r (slot x) centers (starts (rooms.chart (slot x)) (centers (rooms.chart (slot x))))
    small stage state L₀ α₀ room smooth analyticHere x hx y coordinates ranked.1 ranked.2

end NormalMeanConsumer

/-- The metric start and every signed comparison state share one literal
terminal map. The fixed seed and last-width ceiling precede all requests
for a smaller base width. -/
def OriginalSignedMetricHistory
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (requireRank : Bool := false) : Prop :=
  0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧
  ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ bound>(0:ℝ),
    ∃ base : Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u
        (A*totalRatio τ t) entry grade base ∧
      ∃ (width : Fin bCount→Scale) (p e : Scale),(∀ k,(width k:ℝ)≤base) ∧
        (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
        let trajectory := realize (n:=n) (recipe held) (col held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F e (A*totalRatio τ t) ∧
          OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
          ∃ savedCap : ℝ,savedCap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι»→Model→Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (∀ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalSignedIteration (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks)
              tensor basis₀ metric coords chart law support r analytic guard hg starts L₀ α₀ requireRank


include hh in
/-- Every smaller-width request keeps the same purchased seed and one
terminal map. Its embedded metric entrance and actual normal-mean
iteration are obtained from that map, with its original funded windows. -/
theorem OriginalSignedMetricHistory.normal_mean_starts
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (source : OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl true) :
    0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ bound>(0:ℝ),
      ∃ (width : Fin bCount→Scale) (p e : Scale),(∀ k,(width k:ℝ)≤bound) ∧
        (p:ℝ)≤bound ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
        let trajectory := realize (n:=n) (recipe held) (col held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F e (A*totalRatio τ t) ∧
          ∃ savedCap : ℝ,savedCap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι»→Model→Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (∀ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalNormalMeanIteration (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks) (names:=names) (rooms:=rooms)
              tensor basis₀ metric coords chart law support r analytic guard hg starts L₀ α₀ := by
  obtain ⟨μpos,μone,seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound boundPos
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,installed,first,savedCap,savedBound,starts,windows,nodes⟩ := buy bound boundPos
  refine ⟨width,p,e,(fun k => (widthBound k).trans within),pulseBound.trans within,
    terminalBound,ratio,terminalLast,runDoors,installed,savedCap,savedBound,starts,windows,?_⟩
  exact OriginalSignedIteration.normal_mean_iteration
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (blocks:=blocks) (names:=names) (rooms:=rooms)
    tensor basis₀ metric positive coords chart preferred law support r analytic guard hg starts
    L₀ α₀ installed.1 nodes


include hh in
/-- Spend the already selected absolute width once. The correction
entrance, retained height, reference windows and signed iteration all
come from the projection doors and starts of this same terminal run. -/
theorem PricedMeasuredTerminalHistory.signed_metric_history
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (L₀ α₀ cap₂ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ)
    (charge fund upper lower stages column bill : ℝ) (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (heldLarge : 1≤held) (μpos : 0<A*totalRatio τ t) (μone : A*totalRatio τ t≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (source : PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol
      tol L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl := by
  obtain ⟨seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound positive
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,allFees,run⟩ := buy bound positive
  obtain ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,nodes⟩ :=
    MeasuredTerminalRun.signed_iteration_with_height
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=t) (pl:=pl) (chosenSeeds:=seeds) (tensor:=tensor)
      (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ)
      (charge:=charge) (fund:=fund) (width:=width) (pulseWidth:=p) (terminalWidth:=e)
      basis₀ metric coords href solve heldLarge rangeχ marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance supports mass analytic hα guard hg
      L₀ α₀ cap₂ axisPrice initialPrice shapeOrder G upper lower stages column bill hist fees
      base μpos μone guarded early run allFees
  have installed := OriginalInstalledHeight.measured_embedded_start
    (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    entrance heightOk hdist
  refine ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,?_,first,savedCap,savedBound,starts,windows,nodes⟩
  simpa only [originalMeasuredTerminalMap] using installed

include hh in
/-- The same terminal map carries its embedded metric start and full
physical row rank at every protected smoothed iteration state. The rank
allowance is paid before the common width; no frame or map is reselected. -/
theorem PricedMeasuredTerminalHistory.full_rank_signed_metric_history
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (L₀ α₀ cap₂ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ)
    (charge fund upper lower stages column bill : ℝ) (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (heldLarge : 1≤held) (μpos : 0<A*totalRatio τ t) (μone : A*totalRatio τ t≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (source : PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol
      tol L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
      hist fees held τ t A fee η u pl true := by
  obtain ⟨seeds,last,lastPos,buy⟩ := source
  refine ⟨μpos,μone,seeds,last,lastPos,?_⟩
  intro bound positive
  obtain ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,allFees,run⟩ := buy bound positive
  obtain ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,nodes⟩ :=
    MeasuredTerminalRun.full_rank_signed_iteration
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=t) (pl:=pl) (chosenSeeds:=seeds) (tensor:=tensor)
      (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ)
      (charge:=charge) (fund:=fund) (width:=width) (pulseWidth:=p) (terminalWidth:=e)
      basis₀ metric coords href solve heldLarge rangeχ marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance rankBought supports mass analytic hα guard hg
      L₀ α₀ cap₂ axisPrice initialPrice shapeOrder G upper lower stages column bill hist fees
      base μpos μone guarded early run allFees
  have installed := OriginalInstalledHeight.measured_embedded_start
    (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
    entrance heightOk hdist
  refine ⟨base,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,?_,first,savedCap,savedBound,starts,windows,nodes⟩
  simpa only [originalMeasuredTerminalMap] using installed


/-- A single paid program yields arbitrary smaller terminal widths, while
the final map supplies the metric entrance and the full signed row geometry
for every protected correction state. All choices precede the amplitudes. -/
def OriginalFullRankMetricProgram
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r : ℝ) (shapeOrder : ℕ) : Prop :=
  ∃ L₀ α₀ radius : ℝ,0<L₀ ∧ 0<α₀ ∧ 0<radius ∧ radius≤1 ∧
    ∀ room : ℝ,∀ roomPos : 0<room,room≤radius → ∀ comparison velocity : ℕ→ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
    ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ→ℝ,∀ req : ∀ j,0<request j,
      let initial := weightInitialAllowance request mc
      let hp := weightInitialAllowance_pos req mcPos
      let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ regions : FundedPolarChartCover atlas collar (referencePolarPatch f),
      ∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
      ∃ fund>(0:ℝ),∃ hist : «ι»→HistoryPrices,∃ fees : «ι»→FundedShapeCaps,∃ bill≥(0:ℝ),
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
      ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ ∃ t : Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc 0 1) ∧
      ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧ ∃ fee>(0:ℝ),
      ∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M→Amb,
      ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
        OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
          (hα:=hp) (guard:=room) (hg:=roomPos) (U:=collar) (names:=names) (rooms:=regions)
          tensor basis₀ metric coords chart law support r L₀ α₀ shapeOrder G charge fund bill
          hist fees held τ t A fee η u pl true

include hh in
/-- Consume the actual purchased width histories. The upper amplitude is
capped before selecting its value, so the same terminal amplitude is positive
and at most one without choosing a different graph or installation. -/
theorem MeasuredShapePurchase.full_rank_signed_metric_program
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Measure (NativeMarkSource 96 k))
    (support : (i : «ι») → (signedShell basis₀ chart i) → ∀ k,Set (NativeMarkSource 96 k))
    (r tol : ℝ) (tolPos : 0<tol) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor tol shapeOrder) :
    OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis₀ metric coords chart law support r shapeOrder := by
  obtain ⟨_,cap₂,pos₂,one₂,early,L₀,α₀,radius,hL,hα,hr,unit,guarded,elect⟩ :=
    MeasuredShapePurchase.purchase_terminal_widths_observed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol tolPos tol shapeOrder purchase
  refine ⟨L₀,α₀,radius,hL,hα,hr,unit,?_⟩
  intro room roomPos cap comparison velocity
  obtain ⟨chosen,quartic,mc,mcPos,metricPaid,atRequest⟩ := elect room roomPos cap comparison velocity
  refine ⟨chosen,quartic,mc,mcPos,metricPaid,?_⟩
  intro request req
  let initial := weightInitialAllowance request mc
  let hp := weightInitialAllowance_pos req mcPos
  let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨axis,haxis,initialPrice,hfirst,upper,lower,hl,stages,hstages,column,hcolumn,
    fund,hfund,hist,fees,bill,hbill,pick⟩ := atHeld held large
  refine ⟨fund,hfund,hist,fees,bill,hbill,?_⟩
  intro ratioCap hRatio amplitudeCap hAmplitude
  obtain ⟨τ,hτ,below,_,t,ht,maxA,hmax,within,fee,hfee,atA⟩ :=
    pick ratioCap hRatio (min amplitudeCap 1) (lt_min hAmplitude zero_lt_one)
  have maxOne : maxA≤1 := within.trans (min_le_right _ _)
  refine ⟨τ,hτ,below,t,ht,maxA,hmax,within.trans (min_le_left _ _),maxOne,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,paid⟩ := atA A hA
  have positiveRatio : 0<totalRatio τ t := by
    change 0<τ*(∏ i,t i)
    exact mul_pos hτ.1 (Finset.prod_pos fun i _ => (ht i).1)
  have unitRatio : totalRatio τ t≤1 := by
    change τ*(∏ i,t i)≤1
    exact (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2
  have μpos : 0<A*totalRatio τ t := mul_pos hA.1 positiveRatio
  have μone : A*totalRatio τ t≤1 :=
    (mul_le_of_le_one_right hA.1.le unitRatio).trans (hA.2.le.trans maxOne)
  refine ⟨η,hη,u,pl,?_⟩
  exact PricedMeasuredTerminalHistory.full_rank_signed_metric_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=chosen) (analytic:=initial) (hα:=hp) (guard:=room) (hg:=roomPos)
    (U:=collar) (names:=names) (rooms:=regions) tensor basis₀ metric coords href imm solve rangeχ
    marked rad geom rot hd hflag hsite smooth chart charts law support r tol fits book allowance
    rankBought supports mass hdist L₀ α₀ cap₂ axis initialPrice shapeOrder G charge fund upper lower
    stages column bill hist fees held τ t A fee η u pl (hmin.trans large) μpos μone (cap.trans guarded) early paid


open scoped Matrix.Norms.Elementwise

include hh in
/-- The original preferred Gaussian election supplies the orbit book, the
kernel recovery and full row rank at one common positive tolerance. Haar
measure and the compact unit sampling balls are fixed here, before any
terminal width or amplitude. No late normal frame is an extra input. -/
theorem PreferredMeasuredGaussianProgram.full_rank_metric_program
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ v : Fibre,v≠0→0<metric v v) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ r>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
        OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
          tensor basis₀ metric coords chart
          (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
          (fun _ _ k => nativeSamplingUnitBall k) r shapeOrder := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  obtain ⟨r,rPos,tol,tolPos,fits,book,allowance,rankBought⟩ :=
    FiniteGaussianChartRooms.original_rank_recovery_and_sampling
      (tensor:=tensor) (names:=names) (spray:=live) (q:=p) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chart charts
      chartRooms geom fields.1 rawSmooth hd hflag hsite solve.2.1 metric positive coords
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ _ => inferInstance)
      (fun _ _ k => nativeSamplingUnitBall k) (fun _ _ k => nativeSamplingUnitBall_compact k)
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,rPos,?_⟩
  intro shapeOrder high
  exact MeasuredShapePurchase.full_rank_signed_metric_program
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names)
    tensor basis₀ metric coords href imm solve rangeχ marked rad geom rotation hd hflag hsite fields.1
    chart charts (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k => nativeSamplingUnitBall k) r tol tolPos fits book allowance rankBought
    (fun _ _ k => nativeSamplingUnitBall_compact k)
    (fun _ _ k => nativeSamplingUnitBall_pos k volume) hdist shapeOrder (purchase tol tolPos shapeOrder high)


include hh in
/-- The critical register fixes the material tensor, output names and
positive coordinate metric. The complete original matrix rows and the
signed metric histories are properties of the same returned rotation. -/
theorem RegisteredPreferredGaussianProgram.full_rank_metric_program
    (basis₀ : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (program : RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
        (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) (c : M)
        (src : x∈(extChartAt IM c).source),
        OriginalCriticalPacketRows (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
          (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (B:=B') (q:=p) (spray:=live) pulse x angle frame src) ∧
      ∃ r>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
        OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
          (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) basis₀
          (registeredStressCoordinateMetric n) basis₀ chart
          (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
          (fun _ _ k => nativeSamplingUnitBall k) r shapeOrder := by
  have preferred := RegisteredPreferredGaussianProgram.to_preferred
    (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) chart charts imm program
  obtain ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,rPos,menus⟩ :=
    PreferredMeasuredGaussianProgram.full_rank_metric_program
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n)
      basis₀ (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
      basis₀ href imm solve rangeχ marked rad geom hd hflag hsite chart charts hdist preferred
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_,r,rPos,menus⟩
  intro pulse x angle frame center src
  exact ElectedPulseGeometry.complete_registered_rows (spray:=live) imm rad geom rotation
    pulse x angle frame src

end SignedMetricHistory

#print axioms OriginalSignedIteration.normal_mean_iteration
#print axioms OriginalSignedMetricHistory.normal_mean_starts
#print axioms PricedMeasuredTerminalHistory.signed_metric_history
#print axioms PricedMeasuredTerminalHistory.full_rank_signed_metric_history
#print axioms MeasuredShapePurchase.full_rank_signed_metric_program
#print axioms PreferredMeasuredGaussianProgram.full_rank_metric_program
#print axioms RegisteredPreferredGaussianProgram.full_rank_metric_program


/-- The endpoint reserve is chosen before the physical blocks. The caller
then supplies the exact observed family already used by the installation;
the endpoint does not elect a second family with merely equal prices. -/
def ObservedFixedQuarticEndpoint (metric auxiliary : Reference.Draft.Metric n M)
    (A₀ : BufferedScalarAtlas «ι» n M) (price₀ : ℝ) : Prop :=
  ∀ {a : ℕ} (P : Target→L[ℝ] CriticalEmbedding.E a) {cb₀ db₀ : ℝ},0<cb₀ → 0<db₀ →
    ∃ reserve : ℝ,0<reserve ∧ (‖P‖*price₀)*reserve<cb₀ ∧
      2*((‖P‖*price₀)*reserve)<db₀ ∧
      ∀ comparison velocity : ℕ→ℝ≥0,∀ chosen : PhysicalTransferBlocks A₀,
        ObservedQuarticBlockPrices chosen comparison velocity →
        ∀ (room : ℝ) (roomPos : 0<room),room≤reserve →
        ∀ (budget β : ℕ→ℝ),(∀ j,0<budget j) → (∀ j,0≤β j) →
          (∀ j,2*β j≤blockExponent j/4096) →
        ∀ (F : M→Target),ContMDiff IM 𝓘(ℝ,Target) ∞ F →
        ∀ (centers : «ι»→Model) (scale : Scale) (small : (scale:ℝ)≤1)
          (amplitude : ℝ),0<amplitude → amplitude≤1 →
        ∀ (initial : ℝ) (positive : 0<initial) (unit : initial<1),
          let σ := (scale:ℝ)*amplitude
          let cap := finiteExitCap A₀ chosen budget room roomPos
          let first := PhysicalIterationState.first (n:=n) (M:=M) initial positive unit
          PhysicalIterationStandard A₀ centers scale small chosen.block metric F σ 0 first →
          initial≤cap 0 →
          QuarticReturnAvailable A₀ centers scale small chosen.block metric F σ β cap room →
          letI : RiemannianBundle (TangentSpace IM : M→Type _) := ⟨auxiliary.toRiemannianMetric⟩
          Reference.Draft.heightMargins (P ∘ F)
            (fun x y : M => (riemannianEDist IM x y).toReal) cb₀ db₀ →
          FixedScaleQuarticResult A₀ chosen.block metric F centers scale small amplitude
            β cap room initial positive unit

/-- The local physical series theorem applies to the observed family that
was retained by the width purchase. Its finite producer and displayed
limit use exactly that family and the installed starting map. -/
theorem exists_observed_fixed_quartic_endpoint
    (metric auxiliary : Reference.Draft.Metric n M) (A₀ : BufferedScalarAtlas «ι» n M)
    (cutoff : ∀ i y,|A₀.cutoff i y|≤1) :
    ∃ price₀ : ℝ,0<price₀ ∧ ObservedFixedQuarticEndpoint metric auxiliary A₀ price₀ := by
  obtain ⟨price₀,positive₀,uniform⟩ :=
    exists_uniform_local_physical_pair_series metric auxiliary A₀
  refine ⟨price₀,positive₀,?_⟩
  intro a P cb₀ db₀ positiveCb positiveDb
  obtain ⟨reserve,reservePos,chord,value,use⟩ := uniform P positiveCb positiveDb
  refine ⟨reserve,reservePos,chord,value,?_⟩
  intro comparison velocity chosen observed
  have grades := fun j => (observed.prices j).1
  have eps := fun j => (observed.prices j).2.1
  intro room roomPos inReserve budget β budgetPos betaPos betaSmall F smooth centers scale small
    amplitude amplitudePos amplitudeOne initial positive unit σ cap first standard entered producer
  letI : RiemannianBundle (TangentSpace IM : M→Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  let system := finiteExitSystem A₀ centers scale small chosen.block metric F σ β cap room
  let adjusted := physicalUniformThreshold A₀ chosen.block budget room roomPos
  have continuation := finiteExitContinuation_of_quartic A₀ cutoff chosen grades eps
    centers scale small (observed.observe centers scale small) metric F smooth σ
    (mul_pos scale.property amplitudePos).ne' budget β budgetPos betaPos betaSmall room roomPos producer
  have edges (j : ℕ) (p q : PhysicalIterationState (n:=n) (M:=M)) (op : system.raw j p q) :
      Nonempty (LocalPhysicalPairEdge A₀ (chosen.block j) metric F ((scale:ℝ) • p.position)
        ((scale:ℝ) • q.position) ((scale:ℝ) • p.move q) j centers scale small amplitude
        p.amplitude (chosen.block j).velocityPrice (β j)) := by
    have increasing : (chosen.block j).grade≤(chosen.block (j+1)).grade := by
      rw [grades j,grades (j+1)]
      exact physicalOutputGrade_mono j
    have paid := physicalPairBounds_of_finite_step A₀ metric centers scale small chosen.block F smooth
      amplitude amplitudePos β cap room j p q increasing op
    exact ⟨physicalPairEdge_of_finite_return op grades (eps j) (betaPos j) (betaSmall j) paid.1 paid.2⟩
  have zero : system.position first=system.reference :=
    PhysicalIterationState.first_low A₀ centers scale initial positive unit
  have smoothZero : ContMDiff IM 𝓘(ℝ,Target) ∞ ((scale:ℝ) • first.position) := by
    change ContMDiff IM 𝓘(ℝ,Target) ∞ ((scale:ℝ) • (0:M→Target))
    rw [smul_zero]
    exact contMDiff_const
  have height₀ : Reference.Draft.heightMargins
      (fun x => P (installedPosition F ((scale:ℝ) • first.position) amplitude x))
      (fun x y : M => (riemannianEDist IM x y).toReal) cb₀ db₀ := by
    have projected : (fun x : M => P (installedPosition F ((scale:ℝ) • first.position) amplitude x)) =
        (P:Target→CriticalEmbedding.E a) ∘ F := by
      funext x
      simp only [first,PhysicalIterationState.first,Pi.smul_apply,Pi.zero_apply,
        smul_zero,installedPosition,add_zero,Function.comp_apply]
    rw [projected]
    exact height
  obtain ⟨run,limit⟩ := use chosen (PhysicalIterationState (n:=n) (M:=M))
    (A₀.JetSpace centers scale 0 3 Target) room roomPos inReserve system adjusted β
    (fun j => (physicalUniformThreshold_spec A₀ chosen.block budget room roomPos budgetPos j).1)
    betaPos betaSmall centers scale small amplitude amplitudePos amplitudeOne first standard positive unit
    entered zero continuation F (fun p => (scale:ℝ) • p.position) (fun _ p q => (scale:ℝ) • p.move q)
    smooth smoothZero edges height₀
  refine ⟨run,?_⟩
  rwa [physicalSeries_first_eq_installedQuarticSeries run F scale amplitude] at limit

#print axioms exists_observed_fixed_quartic_endpoint


/-- The installed metric entrance may be reused after the analytic tail
has been reduced. Equality at grade zero preserves the original initial
amplitude, while the endpoint receives the exact observed block family. -/
theorem ObservedFixedQuarticEndpoint.embedded_starts
    {price₀ : ℝ} (endpoint : ObservedFixedQuarticEndpoint g g atlas price₀)
    (height₀ : M→CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) (positiveCb : 0<cb₀) (positiveDb : 0<db₀) :
    ∃ reserve : ℝ,0<reserve ∧ (‖criticalHeightReadout n h₇‖*price₀)*reserve<cb₀/2 ∧
      2*((‖criticalHeightReadout n h₇‖*price₀)*reserve)<db₀/2 ∧
      ∀ comparison velocity : ℕ→ℝ≥0,∀ chosen : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices chosen comparison velocity →
        ∀ (room : ℝ) (roomPos : 0<room),room≤reserve →
        ∀ (initial : ℕ→ℝ) (initialPos : ∀ j,0<initial j) (β : ℕ→ℝ),
          (∀ j,0≤β j) → (∀ j,2*β j≤blockExponent j/4096) →
        ∀ (F : M→Target) (scale : Scale) (amplitude : ℝ),0<amplitude → amplitude≤1 →
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial) (hα:=initialPos)
            (guard:=room) (hg:=roomPos) height₀ cb₀ db₀ F scale amplitude →
        ∀ (centers : «ι»→Model) (small : (scale:ℝ)≤1) (budget : ℕ→ℝ),
          (∀ j,0<budget j) → budget 0=initial 0 →
          let h := installedQuarticAmplitude atlas chosen initial room roomPos
          let seed₀ := installedQuarticAmplitude_spec atlas chosen initial initialPos room roomPos
          let cap₀ := finiteExitCap atlas chosen budget room roomPos
          QuarticReturnAvailable atlas centers scale small chosen.block g F
            ((scale:ℝ)*amplitude) β cap₀ room →
          FixedScaleQuarticResult atlas chosen.block g F centers scale small amplitude β cap₀
            room h seed₀.1 seed₀.2.1 := by
  obtain ⟨reserve,positive,chord,value,use⟩ :=
    endpoint (criticalHeightReadout n h₇) (half_pos positiveCb) (half_pos positiveDb)
  refine ⟨reserve,positive,chord,value,?_⟩
  intro comparison velocity chosen observed room roomPos fits initial initialPos β betaPos betaSmall
    F scale amplitude amplitudePos amplitudeOne installed centers small budget budgetPos sameZero h seed₀ cap₀ producer
  obtain ⟨smooth,closed,height,finite,entrances⟩ := installed
  obtain ⟨oldSmall,table,entered,elliptic,zero,low⟩ := entrances centers
  have standard : PhysicalIterationStandard atlas centers scale small chosen.block g F
      ((scale:ℝ)*amplitude) 0 (PhysicalIterationState.first h seed₀.1 seed₀.2.1) := entered.1
  have paid : h≤cap₀ 0 := by
    change h≤finiteExitCap atlas chosen budget room roomPos 0
    rw [finiteExitCap_congr_at atlas chosen budget initial room roomPos 0 sameZero]
    exact entered.2.2.2.1
  exact use comparison velocity chosen observed room roomPos fits budget β budgetPos betaPos betaSmall
    F smooth centers scale small amplitude amplitudePos amplitudeOne h seed₀.1 seed₀.2.1
    standard paid producer height

#print axioms ObservedFixedQuarticEndpoint.embedded_starts

section AngularProductLaw

open MeasureTheory MeasureTheory.Measure Endpoint
open scoped ENNReal NNReal

variable {s : ℕ} (dim : Fin s→ℕ)
local notation "Z" j => NativeMarkSource 96 (dim j)
local notation "ProductSource" => ((j : Fin s) → Z j)
variable (law : ∀ j,Measure (Z j)) (body : ∀ j,Set (Z j))

/-- The finite product uses independent copies of the very angular variables
of the elected sheets. A label reads just its own projection. -/
def materialProductBody : Set ProductSource := Set.univ.pi body

theorem materialProductBody_compact (compact : ∀ j,IsCompact (body j)) :
    IsCompact (materialProductBody dim body) := isCompact_univ_pi compact

def materialSheetKey (j : Fin s) (p : materialProductBody dim body) : body j :=
  ⟨p.val j,p.property j (mem_univ j)⟩

theorem materialSheetKey_continuous (j : Fin s) : Continuous (materialSheetKey dim body j) :=
  ((continuous_apply j).comp continuous_subtype_val).subtype_mk _

/-- The mass of the unused factors is the only multiplier in the pushforward
of the original compact product measure. -/
def materialOtherMass (j : Fin s) : ℝ≥0∞ :=
  ∏ k∈Finset.univ.erase j,law k (body k)

theorem materialProduct_marginal
    [∀ j,(law j).IsAddHaarMeasure] (compact : ∀ j,IsCompact (body j)) (j : Fin s) :
    (compactMaterialHaar (materialProductBody dim body) (Measure.pi law)).map (materialSheetKey dim body j)=
      materialOtherMass dim law body j • compactMaterialHaar (body j) (law j) := by
  let K := materialProductBody dim body
  let σ := compactMaterialHaar K (Measure.pi law)
  let pr := materialSheetKey dim body j
  let h := MeasurableEmbedding.subtypeVal (compact j).measurableSet
  have product := (compactMaterialHaar_spec K (Measure.pi law) (materialProductBody_compact dim body compact)).2
  have single := (compactMaterialHaar_spec (body j) (law j) (compact j)).2
  let c := materialOtherMass dim law body j
  have ids : (Subtype.val : body j → Z j) ∘ pr =
      (Function.eval j : ProductSource→Z j) ∘ (Subtype.val : K→ProductSource) := rfl
  have read : ((σ.map pr).map (Subtype.val : body j→Z j)) =
      c • (law j).restrict (body j) := by
    rw [Measure.map_map h.measurable (materialSheetKey_continuous dim body j).measurable,ids,
      ←Measure.map_map (measurable_pi_apply j) measurable_subtype_coe,product]
    change ((Measure.pi law).restrict (Set.univ.pi body)).map (Function.eval j) = _
    rw [Measure.restrict_pi_pi,Measure.pi_map_eval]
    simp only [Measure.restrict_apply_univ,c,materialOtherMass]
  apply h.map_injective
  rw [Measure.map_smul _ h.measurable.aemeasurable,single]
  exact read

theorem materialOtherMass_regular [∀ j,(law j).IsAddHaarMeasure]
    (compact : ∀ j,IsCompact (body j)) (mass : ∀ j,0<law j (body j)) (j : Fin s) :
    materialOtherMass dim law body j≠0 ∧ materialOtherMass dim law body j≠⊤ := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun k _ => (mass k).ne'),?_⟩
  exact (ENNReal.prod_lt_top (fun k _ => (compact k).measure_lt_top)).ne

/-- This constant density restores the original unnormalised Haar integral
on a label even when the compact angular factors have different masses. -/
def materialProductWeight (j : Fin s) : ℝ≥0 := ((materialOtherMass dim law body j)⁻¹).toNNReal

def materialProductLaw (j : Fin s) : Measure (materialProductBody dim body) :=
  (compactMaterialHaar (materialProductBody dim body) (Measure.pi law)).withDensity
    (fun _ => (materialProductWeight dim law body j : ℝ≥0∞))

theorem materialProductLaw_project [∀ j,(law j).IsAddHaarMeasure]
    (compact : ∀ j,IsCompact (body j)) (mass : ∀ j,0<law j (body j)) (j : Fin s) :
    (materialProductLaw dim law body j).map (materialSheetKey dim body j)=compactMaterialHaar (body j) (law j) := by
  let c := materialOtherMass dim law body j
  have hc := materialOtherMass_regular dim law body compact mass j
  have coeff : (materialProductWeight dim law body j : ℝ≥0∞)=c⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hc.1)
  unfold materialProductLaw
  rw [withDensity_const,Measure.map_smul _ (materialSheetKey_continuous dim body j).measurable.aemeasurable,
    materialProduct_marginal dim law body compact,smul_smul,coeff,ENNReal.inv_mul_cancel hc.1 hc.2,one_smul]

end AngularProductLaw

section CommonMaterialMenu

open MeasureTheory Endpoint
open scoped ENNReal NNReal

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M→CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
  {N : NormalMeanChart S h F e σ} {H : Type*} {y : Model}
  {μ : H→∀ k,Measure (NativeMarkSource 96 k)} {body : H→∀ k,Set (NativeMarkSource 96 k)}
  (P : MaterialHaarRoom μ body N y)
local notation "laws" => (fun j : Fin P.count => μ (P.sheet j) (P.arity j))
local notation "bodies" => (fun j : Fin P.count => body (P.sheet j) (P.arity j))

abbrev MaterialHaarRoom.commonBody := materialProductBody P.arity bodies

def MaterialHaarRoom.commonHaar := Measure.pi laws

def MaterialHaarRoom.key (j : Fin P.count) := materialSheetKey P.arity bodies j

def MaterialHaarRoom.density (j : Fin P.count) := materialProductWeight P.arity laws bodies j

def MaterialHaarRoom.commonLaw (j : Fin P.count) : Measure P.commonBody :=
  materialProductLaw P.arity laws bodies j

variable (haar : ∀ j,(laws j).IsAddHaarMeasure) (compact : ∀ j,IsCompact (bodies j))

include haar compact in
theorem MaterialHaarRoom.law_projection (j : Fin P.count) :
    (P.commonLaw j).map (P.key j)=P.sheetLaw j := by
  letI (k : Fin P.count) : (laws k).IsAddHaarMeasure := haar k
  have positive (k : Fin P.count) : 0<laws k (bodies k) := by
    have push := congrArg (fun ν : Measure (NativeMarkSource 96 (P.arity k)) => ν univ)
      (compactMaterialHaar_spec (bodies k) (laws k) (compact k)).2
    have total : P.sheetLaw k univ=laws k (bodies k) := by
      simpa [MaterialHaarRoom.sheetLaw,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
        Measure.restrict_apply_univ] using push
    exact total ▸ P.mass k
  exact materialProductLaw_project P.arity laws bodies compact positive j

include haar compact in
private theorem MaterialHaarRoom.density_strict (j:Fin P.count) : 0<(P.density j:ℝ) := by
  have h : P.density j≠0 := by
    intro z
    have erased : P.commonLaw j=0 := by
      change (compactMaterialHaar P.commonBody P.commonHaar).withDensity
        (fun _=>(P.density j:ℝ≥0∞))=0
      simp [z]
    have eq:=congrArg (fun ν:Measure ↥(bodies j)=>ν univ)
      (P.law_projection haar compact j)
    rw [erased,Measure.map_zero] at eq
    exact (P.mass j).ne' eq.symm
  exact_mod_cast (pos_iff_ne_zero.mpr h)

include haar compact in
theorem MaterialHaarRoom.common_integrable (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    Integrable (fun t => N.primaryIntegrand z (P.mark j z (P.key j t))) (P.commonLaw j) := by
  have own := P.integrable z hz j
  change Integrable (fun t => N.primaryIntegrand z (P.mark j z t)) (P.sheetLaw j) at own
  rw [←P.law_projection haar compact j] at own
  exact own.comp_measurable (materialSheetKey_continuous P.arity bodies j).measurable

def MaterialHaarRoom.commonMenu (z : Model) (hz : z∈P.window) :
    PhysicalMeanMenu N z (P.inDomain hz) P.commonBody where
  count:=P.count
  count_pos:=P.positiveCount
  dim:=n
  coordinates:=(P.graph.fiberEquiv z (P.inGraph hz)).symm.trans P.coordinates
  law:=P.commonLaw
  mark:=fun j t => P.mark j z (P.key j t)
  integrable:=P.common_integrable haar compact z hz

theorem MaterialHaarRoom.common_column (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    (P.commonMenu haar compact z hz).column j=(P.menu z hz).column j := by
  rw [P.menu_column z hz]
  change (∫ t,N.primaryIntegrand z (P.mark j z (P.key j t)) ∂(P.commonLaw j))=
    ∫ t,N.primaryIntegrand z (P.mark j z t) ∂(P.sheetLaw j)
  rw [←P.law_projection haar compact j]
  have integ : Integrable (fun t => N.primaryIntegrand z (P.mark j z t)) ((P.commonLaw j).map (P.key j)) := by
    rw [P.law_projection haar compact j]
    exact P.integrable z hz j
  exact (integral_map (materialSheetKey_continuous P.arity bodies j).measurable.aemeasurable
    integ.aestronglyMeasurable).symm

theorem MaterialHaarRoom.common_vector (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    (P.commonMenu haar compact z hz).vector j=P.vector z j := by
  rw [P.vector_eq z hz]
  change _ ((N.projectMean z (P.inDomain hz)) ((P.commonMenu haar compact z hz).column j))=
    _ ((N.projectMean z (P.inDomain hz)) ((P.menu z hz).column j))
  rw [P.common_column haar compact z hz j] <;> rfl

theorem MaterialHaarRoom.common_signed (z : Model) (hz : z∈P.window)
    (sign : (P.menu z hz).Signed) : (P.commonMenu haar compact z hz).Signed := by
  intro v hv
  obtain ⟨j,hj⟩ := sign v hv
  refine ⟨j,?_⟩
  rw [P.common_vector haar compact z hz j,P.vector_eq z hz j]
  exact hj

/-- Mass of the unnormalised product law used by the common material
source and its compensating density on each sheet. -/
include haar compact in
theorem MaterialHaarRoom.product_masses :
    (compactMaterialHaar P.commonBody P.commonHaar).real univ =
      ∏j,(laws j).real (bodies j) ∧
    ∀j,(P.density j:ℝ) = ∏k∈Finset.univ.erase j,((laws k).real (bodies k))⁻¹ := by
  classical
  letI (j:Fin P.count) : (laws j).IsAddHaarMeasure := haar j
  have push:=congrArg (fun m:Measure ((j:Fin P.count)→NativeMarkSource 96 (P.arity j))=>m univ)
    (compactMaterialHaar_spec P.commonBody P.commonHaar (materialProductBody_compact P.arity bodies compact)).2
  have eq:(compactMaterialHaar P.commonBody P.commonHaar) univ=Measure.pi laws P.commonBody:=by
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,MaterialHaarRoom.commonHaar] using push
  constructor
  · change ((compactMaterialHaar P.commonBody P.commonHaar) univ).toReal=_
    rw [eq,show Measure.pi laws P.commonBody = ∏j,laws j (bodies j) from Measure.pi_pi _ bodies,ENNReal.toReal_prod] <;> rfl
  · intro j
    change ((materialOtherMass P.arity laws bodies j)⁻¹).toReal=_
    simp only [materialOtherMass,ENNReal.toReal_inv,ENNReal.toReal_prod,Measure.real,Finset.prod_inv_distrib]

end CommonMaterialMenu


section GaussianHaarPacket

open Endpoint GaussianPrimary MeasureTheory

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
  {N : NormalMeanChart S h F e σ} {H : Type*} {y : Model}
  {μ : H→∀ k,Measure (NativeMarkSource 96 k)} {body : H→∀ k,Set (NativeMarkSource 96 k)}
  (P : MaterialHaarRoom μ body N y) (j : Fin P.count)
local notation "ang" => P.original j
local notation "phasePoint" z t => (z,(ang).offset z+P.samplingRadius • ((P.key j t).val))
local notation "std" => EuclideanSpace.equiv (Fin n) ℝ
local notation "Hess" z t => (ang).angular.hessian (phasePoint z t)

theorem MaterialHaarRoom.phasePoint_smooth (t : P.commonBody) :
    ContDiffOn ℝ ∞ (fun z => phasePoint z t) P.window :=
  contDiffOn_id.prodMk (ang.offsetSmooth.add contDiffOn_const)

theorem MaterialHaarRoom.phasePoint_mem (t : P.commonBody) (z : Model) (hz : z∈P.window) :
    phasePoint z t∈ang.angular.guard := ang.inside z hz (P.key j t)

theorem MaterialHaarRoom.phasePoint_angle (z : Model) :
    Continuous (fun t : P.commonBody => phasePoint z t) :=
  continuous_const.prodMk (continuous_const.add
    ((continuous_subtype_val.comp (materialSheetKey_continuous P.arity _ j)).const_smul P.samplingRadius))

/-- Keep the common original chop in the native offset variable. The material
cut only extends the true coefficients away from the selected sheets. It is
one on the inner material core used by the family. -/
def MaterialHaarRoom.groundPacket (gate : Model→ℝ) (regGate : ContDiff ℝ ∞ gate)
    (inside : tsupport gate⊆P.window) (cut : Model→ℝ) (regCut : ContDiff ℝ ∞ cut)
    (supportCut : HasCompactSupport cut) (plateau : ∀ x : Model,‖x‖<1→cut x=1) :
    CenteredGaussianMenu P.commonBody n := by
  let raw := fun (t : P.commonBody) (p : ℝ×Model) =>
    let x := p.2
    let u := phasePoint x t
    (⟨p.1,1,gate x • ang.frequency u,gate x • markHessianForm (Hess x t) std Complex.imCLM,
      gate x • markHessianForm (Hess x t) std Complex.reCLM,
      fun _ => gate x • ang.angular.realGround 0 u,fun _ => gate x • ang.angular.realGround 1 u⟩ :
        PolynomialMark (Fin 1) n (criticalDim n))
  refine { size:=1,coordinate:=fun k => (ContinuousLinearMap.proj k).comp
      std.toContinuousLinearMap,grade:=fun _=>0,multi:=fun _ _=>0,cutoff:=cut,
    regularCutoff:=regCut,compactCutoff:=supportCut,plateau:=plateau,data:=raw,smooth:=?_ }
  intro t
  have pull {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      (φ : Model × NativeMarkSource 96 (P.arity j) → A) (sm : ContDiffOn ℝ ∞ φ ang.angular.guard) :
      ContDiff ℝ ∞ (fun p : ℝ×Model => gate p.2 • φ (phasePoint p.2 t)) :=
    (ground_cut_extension P.window P.openWindow _ (sm.comp (P.phasePoint_smooth j t)
      (fun z hz => P.phasePoint_mem j t z hz)) gate regGate inside).comp contDiff_snd
  exact ⟨contDiff_fst,contDiff_const,pull _ ang.angular.face,
    pull _ (ang.angular.hessianForm_smooth std Complex.imCLM),
    pull _ (ang.angular.hessianForm_smooth std Complex.reCLM),
    fun _ => pull _ (ang.angular.realGround_smooth 0),fun _ => pull _ (ang.angular.realGround_smooth 1)⟩

variable {gate cut : Model→ℝ} (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate⊆P.window)
  (sc : ContDiff ℝ ∞ cut) (cc : HasCompactSupport cut) (pc : ∀ x : Model,‖x‖<1→cut x=1)
local notation "packet" => P.groundPacket j gate sg gs cut sc cc pc

theorem MaterialHaarRoom.ground_damping_measurable (z : Model) :
    Measurable (fun p : Model × P.commonBody => (packet.mark p.2 (0,z)).damping p.1 p.1) := by
  by_cases hz : z∈P.window
  · have hc : Continuous (fun t : P.commonBody => markHessianForm (Hess z t) std Complex.imCLM) :=
      continuous_iff_continuousAt.mpr fun θ =>
        ((ang.angular.hessianForm_smooth std Complex.imCLM).continuousOn.continuousAt
          (ang.angular.isOpen_guard.mem_nhds (P.phasePoint_mem j θ z hz))).comp
          (P.phasePoint_angle j z).continuousAt
    exact ((((continuous_const.smul hc).comp continuous_snd).clm_apply continuous_fst).clm_apply continuous_fst).measurable
  · have zero : gate z=0 := by
      by_contra nz
      exact hz (gs (subset_tsupport gate nz))
    change Measurable (fun p : Model × P.commonBody => (gate z • markHessianForm (Hess z p.2) std Complex.imCLM) p.1 p.1)
    simp only [zero,zero_smul,ContinuousLinearMap.zero_apply]
    exact measurable_const

theorem MaterialHaarRoom.ground_packet_at (z : Model) (hz : z∈P.window) (one : gate z=1)
    (t : P.commonBody) :
    let u := phasePoint z t
    let m := packet.mark t (0,z)
    m.frequency=ang.frequency u ∧ m.weight=1 ∧
      m.damping=markHessianForm (ang.angular.hessian u) std Complex.imCLM ∧
      m.chirp=markHessianForm (ang.angular.hessian u) std Complex.reCLM ∧
      m.realCoeff 0=N.groundVector z m.frequency (ang.angular.right u 0) ∧
      m.imagCoeff 0=N.groundVector z m.frequency (ang.angular.right u 1) ∧
      (∀ v : Model,v≠0 → 0<m.damping v v) ∧
      P.mark j z (P.key j t)=N.complexColumnMark z m.frequency (ang.angular.right u 0) (ang.angular.right u 1)
        (1*nativeGaussianMass m.damping*m.weight) := by
  intro u m
  have read := ang.realizes z hz (P.key j t)
  have definite := ang.angular.damping_definite std (P.phasePoint_mem j t z hz)
  change gate z • ang.frequency u=ang.frequency u ∧ (1:ℝ)=1 ∧
    gate z • markHessianForm (ang.angular.hessian u) std Complex.imCLM=_ ∧
    gate z • markHessianForm (ang.angular.hessian u) std Complex.reCLM=_ ∧
    gate z • ang.angular.realGround 0 u=N.groundVector z (gate z • ang.frequency u) _ ∧
    gate z • ang.angular.realGround 1 u=N.groundVector z (gate z • ang.frequency u) _ ∧
    (∀ v : Model,v≠0→0<(gate z • markHessianForm (ang.angular.hessian u) std Complex.imCLM) v v) ∧
    P.mark j z (P.key j t)=N.complexColumnMark z (gate z • ang.frequency u) _ _
      (1*nativeGaussianMass (gate z • markHessianForm (ang.angular.hessian u) std Complex.imCLM)*1)
  rw [one]
  simp only [one_smul,one_mul,mul_one]
  repeat' first | assumption | rfl | constructor

end GaussianHaarPacket

section LocalHaarSources

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped NNReal ENNReal

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M→CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
  (N : NormalMeanChart S h F e σ)

/-- A spatially assigned forcing uses the same frame, row, chart metric,
immersion and reference map on its whole open room. The cutoff multiplies
only the forcing prescribed on that room. -/
def normalForcingRoom (V : Set Model) (op : IsOpen V) (sub : V⊆N.domain)
    (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (compact : HasCompactSupport part)
    (buffer : tsupport part⊆V) : NormalMeanChart S h F e σ where
  domain:=V
  openDomain:=op
  inside:=fun _ hz => N.inside (sub hz)
  support:=tsupport part
  compact:=compact
  buffered:=buffer
  stress:=N.stress
  row:=N.row
  frame:=N.frame
  metric:=N.metric
  forcing:=fun z => part z • N.forcing z
  metricSmooth:=N.metricSmooth.mono sub
  frameSmooth:=N.frameSmooth.mono sub
  rowSmooth:=N.rowSmooth.mono sub
  forcingSmooth:=reg.contDiffOn.smul (N.forcingSmooth.mono sub)
  positive:=fun z hz => N.positive z (sub hz)
  onto:=fun z hz => N.onto z (sub hz)
  normal:=fun z hz => N.normal z (sub hz)
  shape:=fun z hz => N.shape z (sub hz)
  vanishes:=by
    intro z _ off
    have zero : part z=0 := by
      by_contra nz
      exact off (subset_tsupport part nz)
    rw [zero,zero_smul]

end LocalHaarSources

section SpatialFamilyOnRoom

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped NNReal ENNReal

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {I : Type*} [Fintype I] (site : MixedPhysicalSite (ℕ⊕ℕ) I n M) (i : I)
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart i) σ}
  {H : Type*} {y : Model}
  {μ : H→∀ k,Measure (NativeMarkSource 96 k)} {body : H→∀ k,Set (NativeMarkSource 96 k)}
  (P : MaterialHaarRoom μ body N y)
local notation "laws" => (fun j : Fin P.count => μ (P.sheet j) (P.arity j))
local notation "bodies" => (fun j : Fin P.count => body (P.sheet j) (P.arity j))
variable (haar : ∀ j,(laws j).IsAddHaarMeasure) (compact : ∀ j,IsCompact (bodies j))
  (V : Set Model) (op : IsOpen V) (sub : V⊆P.window)
  (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (buffer : tsupport part⊆V)
local notation "Nr" => normalForcingRoom N V op (sub.trans P.inDomain) part reg cc buffer
variable (signed : ∀ z,∀ hz : z∈V,(P.menu z (sub hz)).Signed)

def MaterialHaarRoom.localCover (z : Nr.domain) : PhysicalMeanCover Nr z.val z.property P.commonBody := by
  let B := P.commonMenu haar compact z.val (sub z.property)
  let m : PhysicalMeanMenu Nr z.val z.property P.commonBody :=
    { count:=B.count,count_pos:=B.count_pos,dim:=B.dim,coordinates:=B.coordinates,law:=B.law,mark:=B.mark,
      integrable:=B.integrable }
  exact { count:=1,menu:=fun _=>m,signed:=fun _=>P.common_signed haar compact z.val (sub z.property)
      (signed z.val z.property),mask:=fun _=>1,guard:=fun _=>1,partition:=by simp }

local notation "As" => P.localCover (site:=site) (i:=i) haar compact V op sub part reg cc buffer signed
local notation "sources" => (Fin P.count)

/-- The original label set is unchanged; a singleton outside the material
menu is the fixed partition of unity on this already assigned patch. -/
def MaterialHaarRoom.sourceLabels (z : Nr.domain) :
    sources ≃ ((b : Fin (As z).count) × Fin ((As z).menu b).count) where
  toFun j:=⟨0,j⟩
  invFun j:=j.2
  left_inv _:=rfl
  right_inv p:=by
    rcases p with ⟨b,j⟩
    have zero : b=(0 : Fin 1) := Subsingleton.elim _ _
    subst b
    rfl

variable (gate : Model→ℝ) (gateReg : ContDiff ℝ ∞ gate) (gateSupport : tsupport gate⊆P.window)
  (gateOne : ∀ z∈V,gate z=1)
  (cut : Model→ℝ) (cutReg : ContDiff ℝ ∞ cut) (cutCompact : HasCompactSupport cut)
  (cutOne : ∀ x : Model,‖x‖<1→cut x=1)
local notation "T" j => P.groundPacket j gate gateReg gateSupport cut cutReg cutCompact cutOne
local notation "plans" => (∀ j : sources,GaussianSourcePlan (T j) site i (closure V)
  (Metric.closedBall (0:Model) 1) Real.sqrt)

private theorem positive_sqrt_shrinks : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds

def MaterialHaarRoom.spatialFamily (order : ℕ) (plan : plans) : SpatialGaussianFamily As sources := by
  letI (j : Fin P.count) : (laws j).IsAddHaarMeasure := haar j
  exact {
    labels:=P.sourceLabels (site:=site) (i:=i) haar compact V op sub part reg cc buffer signed
    haar:=P.commonHaar,additiveHaar:=inferInstanceAs (Measure.pi laws).IsAddHaarMeasure
    compactAngle:=materialProductBody_compact P.arity bodies compact
    weights:=fun j _ _=>P.density j,weightsContinuous:=fun _ _=>continuous_const
    law:=fun _ _=>rfl, jacobian:=fun _ _=>1,nonzeroJacobian:=fun _ _ _=>one_ne_zero
    transport:=fun _=>ContinuousLinearEquiv.refl ℝ _
    menu:=fun j=>T j, measurableDamping:=fun j=>P.ground_damping_measurable j gateReg gateSupport cutReg cutCompact cutOne
    positiveDamping:=by
      intro j z hz θ
      exact (P.ground_packet_at j gateReg gateSupport cutReg cutCompact cutOne z (sub hz) (gateOne z hz) θ).2.2.2.2.2.2.1
    centers:=fun _=>closure V, offsets:=fun _=>Metric.closedBall 0 1
    radius:=fun _=>Real.sqrt,plan:=plan,shrink:=fun _=>positive_sqrt_shrinks,order:=order }

local notation "G₀" order plan => P.spatialFamily (site:=site) (i:=i) haar compact V op sub part reg cc buffer signed
  gate gateReg gateSupport gateOne cut cutReg cutCompact cutOne order plan

theorem MaterialHaarRoom.spatialEnergy (order : ℕ) (plan : plans) (j : sources) :
    GaussianSourcePlan.EnergyAgreement ((G₀ order plan).plan j) ((G₀ order plan).measureData j) := by
  let G := G₀ order plan
  let data := P.original j
  let pt := fun (z : Nr.domain) (t : P.commonBody) =>
    (z.val,data.offset z.val+P.samplingRadius • ((P.key j t).val))
  apply G.energyOfNativeGround j (0 : Fin 1) rfl (fun a ne => (ne (Subsingleton.elim _ _)).elim)
    (fun _ => rfl) (fun z t => data.angular.right (pt z t) 0) (fun z t => data.angular.right (pt z t) 1)
    (fun z => (plan j).tube.centers (subset_closure z.property))
  · intro z t
    have atZ := P.ground_packet_at j gateReg gateSupport cutReg cutCompact cutOne z.val
      (sub z.property) (gateOne z.val z.property) t
    exact ⟨atZ.2.2.2.2.1,atZ.2.2.2.2.2.1⟩
  · intro z t
    exact (P.ground_packet_at j gateReg gateSupport cutReg cutCompact cutOne z.val
      (sub z.property) (gateOne z.val z.property) t).2.2.2.2.2.2.2

include gateOne in
/-- All packed marks, both global mother positions, and the tensor identity
are those of this one spatial family. Positive widths tend to zero after the
finite label list and its source buffer have been chosen. -/
theorem MaterialHaarRoom.spatial_table (order : ℕ) (compactCenter : IsCompact (closure V))
    (fits : closure V⊆CenteredGaussianMenu.sourceInterior site i) :
    ∃ G : SpatialGaussianFamily As sources,
      G.haar=P.commonHaar ∧ G.order=order ∧
      (∀ j,G.menu j=T j) ∧ (∀ z j,((As z).menu (G.labels z j).1).column (G.labels z j).2
        =(P.menu z.val (sub z.property)).column j) ∧
      ∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
        ∃ table : MaterialPrimaryTable As,table=G.table pol ∧
          ∀ z b l,(table.source z b l).nativeMeasure=volume := by
  have plansPaid (j : sources) : Nonempty (GaussianSourcePlan (T j) site i (closure V)
      (Metric.closedBall (0:Model) 1) Real.sqrt) := by
    apply exists_gaussianSourcePlan (T j) site i _ _ compactCenter (isCompact_closedBall _ _) fits
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.sqrt_pos.mpr ht).ne'
    · simpa only [Real.div_sqrt] using positive_sqrt_shrinks
  let plan : plans := fun j => (plansPaid j).some
  let G := G₀ order plan
  let pol := P.spatialEnergy (site:=site) (i:=i) haar compact V op sub part reg cc buffer signed
    gate gateReg gateSupport gateOne cut cutReg cutCompact cutOne order plan
  exact ⟨G,rfl,rfl,fun _=>rfl,fun z j=>P.common_column haar compact z.val (sub z.property) j,
    pol,G.table pol,rfl,G.table_native pol⟩

/-- The initial coefficient of the source table uses exactly the restored Haar
columns and the weights of the original kernel graph. Restricting the domain
and multiplying its forcing leaves the physical kernel projection unchanged. -/
theorem MaterialHaarRoom.spatial_table_selected_field
    (table : MaterialPrimaryTable As) (T₀ : SymmetricTensorSection (I:=IM) (M:=M)) (scale : ℝ) :
    EqOn (Nr.primaryMeanLeadingOnChart As table T₀ scale)
      (P.selectedField scale (Nr.readGlobalMeanTensor T₀)) Nr.domain := by
  classical
  intro x hx
  let z : Nr.domain := ⟨x,hx⟩
  let B₀ := (As z).menu (0 : Fin 1)
  let B₁ := P.menu x (sub hx)
  let H₀ := Nr.readGlobalMeanTensor T₀ x
  have col (j : Fin P.count) : B₀.column j=B₁.column j :=
    P.common_column haar compact x (sub hx) j
  have vec : B₀.vector=B₁.vector := funext fun j =>
    (P.common_vector haar compact x (sub hx) j).trans (P.vector_eq x (sub hx) j)
  have read : B₀.coordinates (Nr.projectMean x hx H₀) =
      B₁.coordinates (N.projectMean x (P.inDomain (sub hx)) H₀) := rfl
  have weight (j : Fin P.count) : B₀.intensity scale 1 H₀ j = B₁.intensity scale 1 H₀ j := by
    simp only [PhysicalMeanMenu.intensity,PhysicalMeanMenu.positiveWeight,PhysicalMeanMenu.gramCoefficient,
      vec,read]
  rw [P.selectedField_read scale (Nr.readGlobalMeanTensor T₀) x (sub hx)]
  rw [NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hx,
    (constructedMeanGrade_initial As (fun v => Nr.readGlobalMeanTensor T₀ v.val) scale table.operator).2,
    table.operator_zero]
  change (∑ _ : Fin 1,B₀.fullMean (B₀.intensity (if (0:ℕ)=0 then scale*(1:ℝ)^2 else 0) 1 H₀)) =
    B₁.fullMean (B₁.intensity scale 1 H₀)
  simp only [if_true,one_pow,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_nsmul]
  unfold PhysicalMeanMenu.fullMean
  exact Finset.sum_congr rfl (fun j _ => congrArg₂ (fun (v:ℝ) (w:StrongDual ℝ S) => v • w)
    (weight j) (col j))

/-- The original placed strain cancels the entire grade-zero residual of the
elected Gaussian table in every observing chart. The finite jet price is for
that table on the indicated compact body and precedes the later derivative
orders up to the purchased maximum. -/
theorem MaterialHaarRoom.spatial_table_placed
    (family : SpatialGaussianFamily (site:=site) (i:=i) As sources)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j))
    (T₀ : SymmetricTensorSection (I:=IM) (M:=M)) (scale : ℝ)
    (rawT : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T₀.val) V)
    (K : Set Model) (hK : IsCompact K) (inK : K⊆V)
    (mask : M→ℝ) (smoothMask : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (maximal : site.chart i ∈ IsManifold.maximalAtlas IM ∞ M)
    (inside : tsupport mask ⊆ (site.chart i).source ∩ (site.chart i) ⁻¹' K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (hσ : σ≠0) :
    let tab := family.table pol
    let delta := Nr.materialMeanDifference As tab T₀ scale 0
    let lead := Nr.primaryMeanLeadingOnChart As tab T₀ scale
    (∀ order : ℕ,∃ b≥0,∀ x∈K,∀ k≤order,‖iteratedFDeriv ℝ k delta x‖≤b) ∧
      ∃ placed : QuarticMeanField n M,tsupport placed.field⊆tsupport mask ∧
        ∀ (j : S≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
          obs∈IsManifold.maximalAtlas IM ∞ M →
          let R := (site.chart i : M→Model) ∘ (obs.symm : Model→M)
          let pull := fun x => meanObserverStressMap j Nr.stress (fderiv ℝ R x)
          let w := mask ∘ (obs.symm : Model→M)
          let total := fun x => integerFeedbackStressRead j
            (chartTensorField obs (linearStrain (I:=IM) σ F placed.field) x) +
              w x • (lead (R x)).comp (pull x)
          let target := fun x => w x • integerFeedbackStressRead j (chartTensorField obs T₀.val x)
          EqOn total target obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
            (iteratedFDerivWithin ℝ k target obs.target) obs.target := by
  intro tab delta lead
  have named := P.spatial_table_selected_field (site:=site) (i:=i) haar compact V op sub
    part reg cc buffer signed tab T₀ scale
  obtain ⟨_,regular,buy⟩ := P.selected_table_zero_price Nr As tab T₀ scale sub signed rawT named
  obtain ⟨placed,support,_,reads⟩ := placed_material_table_zero Nr As tab T₀ scale regular K hK inK
    mask smoothMask maximal inside smoothF hσ
  exact ⟨buy K hK inK,placed,support,reads⟩

end SpatialFamilyOnRoom

section SelectedSourceBall

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped NNReal ENNReal
variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {I : Type*} [Fintype I] (site : MixedPhysicalSite (ℕ⊕ℕ) I n M) (i : I)
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart i) σ}
  {H : Type*} {y : Model}
  {μ : H→∀ k,Measure (NativeMarkSource 96 k)} {body : H→∀ k,Set (NativeMarkSource 96 k)}
  (P : MaterialHaarRoom μ body N y)
variable (haar : ∀ j,(μ (P.sheet j) (P.arity j)).IsAddHaarMeasure)
  (compact : ∀ j,IsCompact (body (P.sheet j) (P.arity j)))

/-- A material cutoff and the native offset cutoff, fixed on a complete
buffer around the elected room before using any partition or Taylor order. -/
structure MaterialHaarRoom.GroundWindow (a : ℝ) where
  gate : Model→ℝ
  smoothGate : ContDiff ℝ ∞ gate
  gateSupport : tsupport gate⊆P.window
  signedDomain : Set Model
  openSignedDomain : IsOpen signedDomain
  gateInside : tsupport gate⊆signedDomain
  domainInside : signedDomain⊆P.window
  signed : ∀ z,∀ hz:z∈signedDomain,(P.menu z (domainInside hz)).Signed
  plateau : ∀ z∈closure (Metric.ball y a),gate=ᶠ[𝓝 z] (fun _ => 1)
  cut : Model→ℝ
  smoothCut : ContDiff ℝ ∞ cut
  compactCut : HasCompactSupport cut
  cutSupport : tsupport cut⊆Metric.closedBall (0:Model) 2
  unitCut : ∀ v : Model,‖v‖<1→cut v=1
  compactCenter : IsCompact (closure (Metric.ball y a))

def MaterialHaarRoom.GroundWindow.menu {a : ℝ} (W : P.GroundWindow a) (j : Fin P.count) :=
  P.groundPacket j W.gate W.smoothGate W.gateSupport W.cut W.smoothCut W.compactCut W.unitCut

/-- The first plan on a buffered room has a prescribed physical
flight allowance. The offset cutoff is supported on the radius-two
ball and the observation offsets on the unit ball. -/
private def MaterialHaarRoom.GroundWindow.ballPlan {a:ℝ} (W:P.GroundWindow a)
    (ha:0<a) (fits:Metric.closedBall y (2*a)⊆CenteredGaussianMenu.sourceInterior site i)
    (j:Fin P.count) :
    GaussianSourcePlan (W.menu j) site i (closure (Metric.ball y a)) (Metric.closedBall (0:Model) 1) Real.sqrt := by
  let c:=a/8
  have hc:0<c:=by dsimp [c]; positivity
  let V:=Metric.ball y (3*a/2)
  have core:closure (Metric.ball y a)⊆V:=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith))
  have into:V⊆CenteredGaussianMenu.sourceInterior site i:=by
    intro z hz
    exact fits (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith)))
  let tube:GaussianSourceTube (closure (Metric.ball y a))
      (tsupport (W.menu j).cutoff∪Metric.closedBall (0:Model) 1) (CenteredGaussianMenu.sourceInterior site i):=
    { cap:=c,positive:=hc,centerWindow:=V,openCenters:=Metric.isOpen_ball,centers:=core,inside:=into,
      flight:=by
        intro s hs z hz u hu
        have offset:‖u‖≤2:=by
          rcases hu with h|h
          · simpa only [Metric.mem_closedBall,dist_zero_right] using W.cutSupport h
          · exact (show ‖u‖≤1 by simpa only [Metric.mem_closedBall,dist_zero_right] using h).trans (by norm_num)
        have dist₀:dist (z+s•u) z=|s|*‖u‖:=by rw [dist_eq_norm,show z+s•u-z=s•u by abel,norm_smul,Real.norm_eq_abs]
        have disp:dist (z+s•u) z≤c*2:=by rw [dist₀]; exact mul_le_mul hs offset (norm_nonneg _) hc.le
        apply fits
        apply Metric.mem_closedBall.mpr
        apply (dist_triangle _ z _).trans
        have center:=Metric.mem_ball.mp hz
        dsimp only [c] at disp
        linarith }
  refine { tube:=tube,cap:=min c (c^2),positive:=lt_min hc (pow_pos hc _),observeScale:=min_le_left _ _,
    cutoffScale:=?_ }
  intro d hd
  have dsmall:=hd.2.trans (min_le_right c (c^2))
  refine ⟨(Real.sqrt_pos.mpr hd.1).ne',?_⟩
  rw [Real.div_sqrt,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt dsmall).trans_eq (Real.sqrt_sq hc.le)


/-- Ground cutoffs on a prescribed paid ball. The plateau is larger
than the eventual active quarter-ball. The signed columns are the
columns of the original selected menu throughout the support. -/
def MaterialHaarRoom.quarterGround {t:ℝ} (ht:0<t) (window:P.window=Metric.ball y t)
    (signed:∀z,∀hz:z∈P.window,(P.menu z hz).Signed) : P.GroundWindow (t/4) := by
  let gate:ContDiffBump y:=⟨t/3,t/2,by positivity,by linarith⟩
  let cut:ContDiffBump (0:Model):=⟨1,2,one_pos,by norm_num⟩
  have supp:tsupport (gate:Model→ℝ)⊆P.window:=by
    rw [window,gate.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change t/2<t; linarith)
  refine {gate:=gate,smoothGate:=gate.contDiff,gateSupport:=supp,
    signedDomain:=P.window,openSignedDomain:=P.openWindow,gateInside:=supp,domainInside:=subset_rfl,
    signed:=signed,plateau:=?_,cut:=cut,smoothCut:=cut.contDiff,compactCut:=cut.hasCompactSupport,
    cutSupport:=by rw [cut.tsupport_eq] <;> exact subset_rfl,unitCut:=?_,compactCenter:=?_ }
  · intro z hz
    apply gate.eventuallyEq_one_of_mem_ball
    have bound:closure (Metric.ball y (t/4))⊆Metric.closedBall y (t/4):=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    exact Metric.closedBall_subset_ball (by change t/4<t/3; linarith) (bound hz)
  · intro z hz
    apply cut.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz.le
  · exact (isCompact_closedBall y (t/4)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)

/-- The plan uses the same radius and two material positions for every
subsequent partition function and all requested grades. -/
def MaterialHaarRoom.GroundWindow.plan {a : ℝ} (W : P.GroundWindow a)
    (fits : closure (Metric.ball y a)⊆CenteredGaussianMenu.sourceInterior site i) (j : Fin P.count) :
    GaussianSourcePlan (W.menu j) site i (closure (Metric.ball y a)) (Metric.closedBall (0:Model) 1)
      Real.sqrt := by
  classical
  exact if wide:0<a ∧ Metric.closedBall y (2*a)⊆CenteredGaussianMenu.sourceInterior site i then
    W.ballPlan (site:=site) (i:=i) wide.1 wide.2 j
  else by
    apply Classical.choice
    apply exists_gaussianSourcePlan (W.menu j) site i _ _ W.compactCenter (isCompact_closedBall _ _) fits
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.sqrt_pos.mpr ht).ne'
    · simpa only [Real.div_sqrt] using positive_sqrt_shrinks

theorem MaterialHaarRoom.GroundWindow.plan_tube_cap {a:ℝ} (W:P.GroundWindow a) (ha:0<a)
    (fits:closure (Metric.ball y a)⊆CenteredGaussianMenu.sourceInterior site i)
    (doubled:Metric.closedBall y (2*a)⊆CenteredGaussianMenu.sourceInterior site i) (j:Fin P.count) :
    ((W.plan (site:=site) (i:=i) fits j).tube.cap)=a/8 := by
  classical
  unfold GroundWindow.plan
  rw [dif_pos ⟨ha,doubled⟩] <;> rfl

def MaterialHaarRoom.PreparedSpatialTables : Prop :=
  ∃ a>0,let V := Metric.ball y a
    ∃ sub : V⊆P.window,∃ sign : ∀ z,∀ hz:z∈V,(P.menu z (sub hz)).Signed,
      closure V⊆CenteredGaussianMenu.sourceInterior site i ∧ Nonempty (P.GroundWindow a)

theorem MaterialHaarRoom.prepare_spatial_tables
    (signed : (P.menu y P.atCenter).Signed) (source : y∈CenteredGaussianMenu.sourceInterior site i) :
    P.PreparedSpatialTables (site:=site) (i:=i) := by
  obtain ⟨O,op,atO,toWindow,_,_,_,_,family⟩ := P.signed_cover signed
  let U := O ∩ CenteredGaussianMenu.sourceInterior site i
  have openU : IsOpen U := op.inter isOpen_interior
  obtain ⟨r,hr,gate,sGate,supp,one⟩ := exists_ground_cut openU (show y∈U from ⟨atO,source⟩)
  have room : Metric.closedBall y r⊆U := by
    intro z hz
    apply supp
    apply subset_tsupport
    exact (one z hz).eq_of_nhds.trans_ne one_ne_zero
  let V := Metric.ball y (r/2)
  have vr : closure V⊆Metric.closedBall y r :=
    closure_minimal (fun z hz => (Metric.mem_ball.mp hz).le.trans (by linarith)) Metric.isClosed_closedBall
  have compactCenter : IsCompact (closure V) := (isCompact_closedBall y r).of_isClosed_subset isClosed_closure vr
  have VU : V⊆U := subset_closure.trans (vr.trans room)
  have sub : V⊆P.window := VU.trans (inter_subset_left.trans toWindow)
  have sign (z : Model) (hz : z∈V) : (P.menu z (sub hz)).Signed := by
    obtain ⟨_,s,_,_⟩ := family z (VU hz).1
    exact s
  have signedO (z : Model) (hz:z∈O) : (P.menu z (toWindow hz)).Signed := by
    obtain ⟨_,s,_,_⟩ := family z hz
    exact s
  have fits : closure V⊆CenteredGaussianMenu.sourceInterior site i := (vr.trans room).trans inter_subset_right
  let cut : ContDiffBump (0:Model) := ⟨1,2,one_pos,by norm_num⟩
  have plateau (v : Model) (hv : ‖v‖<1) : cut v=1 := by
    apply cut.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv.le
  exact ⟨r/2,half_pos hr,sub,sign,fits,⟨{gate:=gate,smoothGate:=sGate,
    gateSupport:=supp.trans (inter_subset_left.trans toWindow),signedDomain:=O,openSignedDomain:=op,
    gateInside:=supp.trans inter_subset_left,domainInside:=toWindow,signed:=signedO,
    plateau:=fun z hz=>one z (vr hz),
    cut:=cut,smoothCut:=cut.contDiff,compactCut:=cut.hasCompactSupport,
    cutSupport:=by rw [cut.tsupport_eq] <;> exact subset_rfl,unitCut:=plateau,
    compactCenter:=compactCenter}⟩⟩

/-- The one price paid before the local partition functions and Taylor order
are supplied is a material ball. Every compactly supported allocation there
uses all elected angular columns, the original complex ground coefficients
and its own genuine Gaussian transport on the prescribed physical site. -/
theorem MaterialHaarRoom.tables_of_prepared
    (prepared : P.PreparedSpatialTables (site:=site) (i:=i)) :
    ∃ a>0,let V := Metric.ball y a
      ∃ sub : V⊆P.window,∃ sign : ∀ z,∀ hz : z∈V,(P.menu z (sub hz)).Signed,
        closure V⊆CenteredGaussianMenu.sourceInterior site i ∧
        ∀ (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (support : tsupport part⊆V)
            (order : ℕ),
          let D₀ := normalForcingRoom N V Metric.isOpen_ball (sub.trans P.inDomain) part reg cc support
          let A := P.localCover (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
          ∃ G : SpatialGaussianFamily A (Fin P.count),∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
            G.order=order ∧ G.haar=P.commonHaar ∧
            (∀ z j,((A z).menu (G.labels z j).1).column (G.labels z j).2
              =(P.menu z.val (sub z.property)).column j) ∧
            (∀ z∈D₀.domain,D₀.forcing z=part z • N.forcing z ∧
              D₀.row z=N.row z ∧ D₀.metric z=N.metric z ∧ D₀.frame z=N.frame z) ∧
            ∃ table : MaterialPrimaryTable A,table=G.table pol ∧ ∀ z b l,(table.source z b l).nativeMeasure=volume := by
  obtain ⟨a,ha,sub,sign,fits,⟨W⟩⟩ := prepared
  let V := Metric.ball y a
  let flat := fun z (hz:z∈V) => (W.plateau z (subset_closure hz)).eq_of_nhds
  let plans := fun j => W.plan (site:=site) (i:=i) fits j
  refine ⟨a,ha,sub,sign,fits,?_⟩
  intro part reg cc support order D₀ A
  let G := P.spatialFamily (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
    W.gate W.smoothGate W.gateSupport flat W.cut W.smoothCut W.compactCut W.unitCut order plans
  let pol := P.spatialEnergy (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
    W.gate W.smoothGate W.gateSupport flat W.cut W.smoothCut W.compactCut W.unitCut order plans
  exact ⟨G,pol,rfl,rfl,fun z j=>P.common_column haar compact z.val (sub z.property) j,
    fun _ _=>⟨rfl,rfl,rfl,rfl⟩,G.table pol,rfl,G.table_native pol⟩

theorem MaterialHaarRoom.elected_spatial_tables
    (signed : (P.menu y P.atCenter).Signed) (source : y∈CenteredGaussianMenu.sourceInterior site i) :
    ∃ a>0,let V := Metric.ball y a
      ∃ sub : V⊆P.window,∃ sign : ∀ z,∀ hz : z∈V,(P.menu z (sub hz)).Signed,
        closure V⊆CenteredGaussianMenu.sourceInterior site i ∧
        ∀ (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (support : tsupport part⊆V)
            (order : ℕ),
          let D₀ := normalForcingRoom N V Metric.isOpen_ball (sub.trans P.inDomain) part reg cc support
          let A := P.localCover (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
          ∃ G : SpatialGaussianFamily A (Fin P.count),∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
            G.order=order ∧ G.haar=P.commonHaar ∧
            (∀ z j,((A z).menu (G.labels z j).1).column (G.labels z j).2
              =(P.menu z.val (sub z.property)).column j) ∧
            (∀ z∈D₀.domain,D₀.forcing z=part z • N.forcing z ∧
              D₀.row z=N.row z ∧ D₀.metric z=N.metric z ∧ D₀.frame z=N.frame z) ∧
            ∃ table : MaterialPrimaryTable A,table=G.table pol ∧ ∀ z b l,(table.source z b l).nativeMeasure=volume := by
  exact P.tables_of_prepared (site:=site) (i:=i) haar compact (P.prepare_spatial_tables (site:=site) (i:=i) signed source)

/-- Gaussian placement on a fixed ball, with an arbitrary later spatial
allocation and an arbitrary Taylor order on that same ball. -/
def MaterialHaarRoom.SuppliesOn (a : ℝ)
    (sub : Metric.ball y a⊆P.window)
    (sign : ∀ z,∀ hz : z∈Metric.ball y a,(P.menu z (sub hz)).Signed) : Prop :=
  let V := Metric.ball y a
  ∀ (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (support : tsupport part⊆V)
    (order : ℕ),
  let D₀ := normalForcingRoom N V Metric.isOpen_ball (sub.trans P.inDomain) part reg cc support
  let A := P.localCover (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
  ∃ G : SpatialGaussianFamily A (Fin P.count),∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
    G.order=order ∧ G.haar=P.commonHaar ∧
    (∀ z j,((A z).menu (G.labels z j).1).column (G.labels z j).2
      =(P.menu z.val (sub z.property)).column j) ∧
    (∀ z∈D₀.domain,D₀.forcing z=part z • N.forcing z ∧
      D₀.row z=N.row z ∧ D₀.metric z=N.metric z ∧ D₀.frame z=N.frame z) ∧
    ∃ table : MaterialPrimaryTable A,table=G.table pol ∧ ∀ z b l,(table.source z b l).nativeMeasure=volume

/-- This names the literal family, energy and source table in the selected original ball. -/
def MaterialHaarRoom.HasSpatialTables : Prop :=
    ∃ a>0,let V := Metric.ball y a
      ∃ sub : V⊆P.window,∃ sign : ∀ z,∀ hz : z∈V,(P.menu z (sub hz)).Signed,
        closure V⊆CenteredGaussianMenu.sourceInterior site i ∧
        ∀ (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (support : tsupport part⊆V)
            (order : ℕ),
          let D₀ := normalForcingRoom N V Metric.isOpen_ball (sub.trans P.inDomain) part reg cc support
          let A := P.localCover (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
          ∃ G : SpatialGaussianFamily A (Fin P.count),∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
            G.order=order ∧ G.haar=P.commonHaar ∧
            (∀ z j,((A z).menu (G.labels z j).1).column (G.labels z j).2
              =(P.menu z.val (sub z.property)).column j) ∧
            (∀ z∈D₀.domain,D₀.forcing z=part z • N.forcing z ∧
              D₀.row z=N.row z ∧ D₀.metric z=N.metric z ∧ D₀.frame z=N.frame z) ∧
            ∃ table : MaterialPrimaryTable A,table=G.table pol ∧ ∀ z b l,(table.source z b l).nativeMeasure=volume

end SelectedSourceBall

section ActualMixedSource

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal

/-- One reached material chart and one fixed ball for all later table
orders. The original center and the drawn angular radius are recorded
before choosing a partition function on the ball. -/
structure OriginalSpatialSiteRoom {L Hh : Type*} [Fintype L] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (i : L) (tensor : S≃ₗ[ℝ] SymmetricSquare Model)
    (met : S≃L[ℝ] StrongDual ℝ S) (laws : Hh→∀ k,Measure (NativeMarkSource 96 k))
    (bodies : Hh→∀ k,Set (NativeMarkSource 96 k)) (r : ℝ) (x : M) where
  center : Model
  normal : NormalMeanChart S h site.reference (site.chart i) site.σ
  material : (site.chart i).symm center=x
  inside : center∈normal.domain
  tensor_eq : normal.stress=tensor
  metric_eq : normal.metric=(fun _=>met)
  packet : MaterialHaarRoom laws bodies normal center
  sample_eq : packet.samplingRadius=r
  forcing : EqOn normal.forcing
    ((integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) site.demand.val) packet.window
  radius : ℝ
  positive : 0<radius
  subset : Metric.ball center radius⊆packet.window
  signed : ∀ z,∀ hz:z∈Metric.ball center radius,(packet.menu z (subset hz)).Signed
  source : closure (Metric.ball center radius)⊆CenteredGaussianMenu.sourceInterior site i
  haar : ∀ j,(laws (packet.sheet j) (packet.arity j)).IsAddHaarMeasure
  compact : ∀ j,IsCompact (bodies (packet.sheet j) (packet.arity j))
  ground : packet.GroundWindow radius


/-- Keep a first elected Haar room at a prescribed radius. This selects
its cutoff and material ball before any table is formed. The normal,
Haar law, angle radius and prescribed demand are exactly those supplied
by that same room. -/
def OriginalSpatialSiteRoom.ofFirstBall {L Hh:Type*} [Fintype L] {h:ℕ}
    {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i:L} {tensor:S≃ₗ[ℝ] SymmetricSquare Model}
    {met:S≃L[ℝ] StrongDual ℝ S} {laws:Hh→∀k,Measure (NativeMarkSource 96 k)}
    {bodies:Hh→∀k,Set (NativeMarkSource 96 k)} {r:ℝ} {xm:M} {y:Model}
    (N:NormalMeanChart S h site.reference (site.chart i) site.σ) (P:MaterialHaarRoom laws bodies N y)
    (back:(site.chart i).symm y=xm) (stress:N.stress=tensor) (metric:N.metric=(fun _=>met))
    (sample:P.samplingRadius=r) (agree:EqOn N.forcing
      ((integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) site.demand.val) P.window)
    (haar:∀j,(laws (P.sheet j) (P.arity j)).IsAddHaarMeasure)
    (compact:∀j,IsCompact (bodies (P.sheet j) (P.arity j)))
    (t:ℝ) (ht:0<t) (window:P.window=Metric.ball y t)
    (source:Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site i)
    (signed:∀z,∀hz:z∈P.window,(P.menu z hz).Signed) :
    OriginalSpatialSiteRoom (h:=h) site i tensor met laws bodies r xm := by
  have sub:Metric.ball y (t/4)⊆P.window:=by
    rw [window]
    exact Metric.ball_subset_ball (by linarith)
  exact {center:=y,normal:=N,material:=back,inside:=P.inDomain P.atCenter,tensor_eq:=stress,metric_eq:=metric,
    packet:=P,sample_eq:=sample,forcing:=agree,radius:=t/4,positive:=by positivity,subset:=sub,
    signed:=fun z hz=>signed z (sub hz),haar:=haar,compact:=compact,ground:=P.quarterGround ht window signed,
    source:=(closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_closedBall (by linarith : t/4≤t/2)).trans source) }

/-- The closed carrier windows are fixed using only the original cutoff atlas.
In particular their transition prices can be read before any native origins,
terminal radius, reached comparison state or source placement. -/
theorem exists_original_mixed_price_geometry (chart : «ι»→M)
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    ∃ G : MixedPriceGeometry atlas,∀ i,originalCutoffBody atlas chart i⊆interior (G.window i) := by
  classical
  have valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←preferred i] using atlas.supportCutoff i
  have each (i : «ι») : ∃ K : Set M,IsCompact K ∧ originalCutoffBody atlas chart i⊆interior K ∧
      K⊆(atlas.chart i).source := by
    apply exists_compact_between (originalCutoffBody_compact atlas chart i (valid i)) (atlas.chart i).open_source
    simpa only [preferred i] using originalCutoffBody_source atlas chart i (valid i)
  choose K compact interiorK covered using each
  exact ⟨⟨K,fun i => (compact i).isClosed,covered⟩,interiorK⟩

private theorem source_interior_of_interior_window {L : Type*}
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (i : L) (y : Model)
    (hy : y∈(site.chart i).target) (inside : (site.chart i).symm y∈interior (site.window i)) :
    y∈CenteredGaussianMenu.sourceInterior site i := by
  let e := site.chart i
  let V : Set Model := e.target ∩ e.symm ⁻¹' interior (site.window i)
  have op : IsOpen V := e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior
  have atY : y∈V := ⟨hy,inside⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds atY)
    (fun p hp => ⟨hp.1,interior_subset hp.2⟩))

/-- Every point of the original observation set already lies inside the
Gaussian source for this label. The native cutoff support pulls back to
the original compact cutoff body in the preferred chart. -/
theorem observed_inside_physical_source
    (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (chart : «ι»→M)
    (preferred : ∀ i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (buys : ∀ i,originalCutoffBody site.atlas chart i⊆interior (site.window i)) (i : «ι») :
    site.atlas.observationSet site.center site.scale i⊆CenteredGaussianMenu.sourceInterior site i := by
  intro z hz
  change z∈tsupport (nativeOuterCutoff (site.atlas.cutoff i) (site.center i) site.scale) at hz
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i)
    (site.center i) site.scale hz
  apply source_interior_of_interior_window site i z target
  apply buys i
  let v := site.center i+(site.scale:ℝ) • z
  have member:v∈tsupport (site.atlas.cutoff i) := by
    rw [nativeOuterCutoff_tsupport] at hz
    exact hz
  refine ⟨v,member,?_⟩
  change (extChartAt IM (chart i)).symm v=(site.atlas.chart i).symm v
  exact (congrArg (fun e : PartialEquiv M Model => e.symm v) (preferred i)).symm

/-- Use the entire observation ball bought by the two-band estimate. Its
source inclusion follows pointwise from the originally purchased cutoff
bodies, uniformly in the native center, scale and reached state. -/
theorem observed_flight_ball_source
    (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (chart : «ι»→M)
    (preferred : ∀ i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (buys : ∀ i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
    (i : «ι») {y:Model} {t:ℝ} (ht:0<t) {S:Set Model}
    (observed : closedBall y (2*t)⊆site.atlas.observationSet site.center site.scale i∩S) :
    closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site i :=
  ((closedBall_subset_closedBall (by linarith : t/2≤2*t)).trans
    (observed.trans inter_subset_left)).trans (observed_inside_physical_source site chart preferred buys i)

variable {Sg : Type} [NormedAddCommGroup Sg] [InnerProductSpace ℝ Sg] [FiniteDimensional ℝ Sg]
  (jt : Sg≃ₗ[ℝ] SymmetricSquare Model)
  (base : Basis (Fin n) ℝ Model) (metric : Sg≃L[ℝ] StrongDual ℝ Sg) (xy : Basis (Fin n) ℝ Model)
  (chart : «ι»→M)
local notation "unitS" i => nominalUnitChartCore base «D» raw z m ρ sf θ d ds ε δ C code weight
  (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)
variable (law : (i : «ι») → (unitS i) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (i : «ι») → (unitS i) → ∀ k,Set (NativeMarkSource 96 k))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)

/-- The base point of a terminal stress core is the material point of the
reached comparison, even if the compact nominal shell was originally
described as the image of the uncharted global stress kernel. -/
theorem original_normal_mean_core_member
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (r : ℝ)
    (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Sg qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (hits : OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) jt base metric xy chart law support r i x hx N y) :
    x∈originalCutoffBody atlas chart i := by
  have cut : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←preferred i] using atlas.supportCutoff i
  have into := originalCutoffBody_source atlas chart i cut
  obtain ⟨_,v,ker,unit⟩ := actual_full_row_unit_stress base «D» jt g x hx names (N.row y) (N.onto y hy)
  obtain ⟨old,_,_,_,signs⟩ := hits v ker unit
  obtain ⟨R,wR,_⟩ := signs 1 (Or.inl rfl)
  obtain ⟨p,_,_,foot,a,t,_,_,_,_,eq⟩ := R.subset wR
  have chartEq := congrArg (fun v => v.1.1) eq
  change extChartAt IM (chart i) p.val.2.1.proj=extChartAt IM (chart i) x at chartEq
  have same := (extChartAt IM (chart i)).injOn (into foot) hx chartEq
  exact same ▸ foot

variable (fund cap τ : ℝ)
local notation "obsState" r a centers start small stage state x hx y =>
  OriginalNormalMeanState (hh:=hh) (seed:=seed) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    jt base metric xy chart law support r a centers start small stage state x hx y

/-- On the actual mixed site of the given transfer state, the populated label
has an interior source buffer, and its normalized stress room produces the
whole physical material table. The phase and wavelength are those supplied
to that same mixed site. -/
theorem OriginalNormalMeanState.original_prepared_spatial_tables
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.PreparedSpatialTables (site:=site) (i:=i) := by
  intro i site forcing
  obtain ⟨N,mat,hy,stress,met,_,_,_,hits,pay⟩ := reached
  have old := original_normal_mean_core_member (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
    (fields:=fields) (spray:=spray) jt base metric xy chart law support preferred r i x hx N y hy hits
  have useSite : y∈CenteredGaussianMenu.sourceInterior site i :=
    source_interior_of_interior_window site i y (N.inside hy) (mat.symm ▸ buys i old)
  have coord : centers i+(terminalWidth:ℝ) • y=extChartAt IM (chart i) x :=
    atPoint.trans (congrArg (fun p : PartialEquiv M Model => p x) (preferred i))
  obtain ⟨P,atRadius,same,sign⟩ := FullNormalMeanLocalPayment.material_haar_room_at_radius (names:=names)
    (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) jt base metric xy chart i N law support
    gpos stress (haar i) (compact i) (mass i) r y (fun t => centers i+(terminalWidth:ℝ) • t)
    forcing x hx coord pay
  refine ⟨N,mat,hy,stress,met,useSite,P,atRadius,same,sign,?_⟩
  exact P.prepare_spatial_tables (site:=site) (i:=i) sign useSite

theorem OriginalNormalMeanState.original_spatial_tables_at_radius
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain ⟨N,mat,hy,stress,met,inside,P,radius,same,sign,source⟩ :=
    OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N,mat,hy,stress,met,inside,P,radius,same,sign,?_⟩
  exact P.tables_of_prepared (site:=_) (i:=rooms.chart a) _ _ source


/-- Forget the radius identity while keeping the same chart, menu and source. -/
theorem OriginalNormalMeanState.original_spatial_tables
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain ⟨N,mat,hy,stress,met,inside,P,_,same,sign,source⟩ :=
    OriginalNormalMeanState.original_spatial_tables_at_radius (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N,mat,hy,stress,met,inside,P,same,sign,source⟩

/-- Evaluate the purchased iteration at one of its own states. The chart
slot and reference budget are selected just once. Every material point has
a complete physical source on that same site, with its original angular
sampling radius, before the partition or Taylor order is supplied. -/
theorem OriginalNormalMeanIteration.reached_spatial_program
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v:Sg,v≠0→0<metric v v) (haar : ∀ i w k,(law i w k).IsAddHaarMeasure)
    (compact : ∀ i w k,IsCompact (support i w k)) (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (request : ℕ→ℝ) (room : ℝ) (posRoom : 0<room) (starts : «ι»→Model→Local) (L₀ α₀ : ℝ)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (iteration : OriginalNormalMeanIteration (hh:=hh) (seed:=seed) (place:=place) (doors:=doors)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      jt base metric xy chart law support r request room posRoom starts L₀ α₀) :
    ∃ slot : M→M,(∀ x,slot x∈rooms.centers) ∧ ∀ centers : «ι»→Model,
    ∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤request k) ∧ budget 0=request 0 ∧
      installedQuarticAmplitude atlas blocks budget room posRoom =
        installedQuarticAmplitude atlas blocks request room posRoom ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room posRoom ∧
      ∀ stage (state:Stateₙ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request room posRoom →
        state.amplitude≤finiteExitCap atlas blocks budget room posRoom stage →
        ‖state.low atlas centers terminalWidth‖≤room →
        ∀ (fine:ℝ) (hn:0≤fine) (hf:2*fine≤blockExponent stage/4096)
          (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
          smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
        (∀ _ : M,PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state) ∧
        Nonempty (∀ x : M,OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
          jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
  classical
  obtain ⟨slot,retained,each⟩ := iteration
  refine ⟨slot,retained,?_⟩
  intro centers
  obtain ⟨small,budget,positive,zero,amplitude,reference,read⟩ := each centers
  refine ⟨small,budget,positive,zero,amplitude,reference,?_⟩
  intro stage state standard admitted entry low fine hn hf phase wavelength site
  have localRooms (x : M) :
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state ∧
      Nonempty (OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
        jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
    let i := rooms.chart (slot x)
    obtain ⟨y,atPoint,hx,test⟩ := read x
    obtain ⟨analytic,reached⟩ := test stage state standard admitted entry low
    obtain ⟨N,mat,hy,tensor,met,_,P,sample,demand,_,a,ha,sub,signed,source,⟨W⟩⟩ :=
      OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
        (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
        jt base metric xy chart law support preferred geom buys gpos haar compact mass r (slot x)
        centers (starts i (centers i)) small stage state x hx y atPoint smoothF slopePos slopeOne
        fine hn hf phase wavelength reached
    exact ⟨analytic,⟨{center:=y,normal:=N,material:=mat,inside:=hy,tensor_eq:=tensor,metric_eq:=met,
      packet:=P,sample_eq:=sample,forcing:=demand,radius:=a,positive:=ha,subset:=sub,signed:=signed,
      source:=source,haar:=fun j=>haar i (P.sheet j) (P.arity j),
      compact:=fun j=>compact i (P.sheet j) (P.arity j),ground:=W}⟩⟩
  exact ⟨fun x=>(localRooms x).1,⟨fun x=>(localRooms x).2.some⟩⟩

end ActualMixedSource


section SpatialAmplitude

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline IsManifold GaussianPrimary MeasureTheory
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

/-- Multiply both global physical positions by a smooth amplitude on the material manifold. -/
def materialAmplitudePrimary {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (α : M → ℝ) (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) : GlobalSamplingPrimary Θ n M where
  realPosition θ x := α x • V.realPosition θ x
  imagPosition θ x := α x • V.imagPosition θ x
  realSmooth θ := smooth.smul (V.realSmooth θ)
  imagSmooth θ := smooth.smul (V.imagSmooth θ)

private theorem amplitude_velocity (e : OpenPartialHomeomorph M Model)
    (atlas : e ∈ IsManifold.maximalAtlas IM ∞ M) {z : Model} (hz : z ∈ e.target)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (f : M → PacketTarget) (smooth : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ f) (u : Model) :
    weightChartVelocity e (fun x => α x • f x) z u =
      α (e.symm z) • weightChartVelocity e f z u +
        fderiv ℝ (α ∘ (e.symm : Model → M)) z u • f (e.symm z) := by
  let a := α ∘ (e.symm : Model → M)
  let F := f ∘ (e.symm : Model → M)
  have tr := contMDiffAt_symm_of_mem_maximalAtlas atlas hz
  have da : DifferentiableAt ℝ a z :=
    (((regular (e.symm z)).comp z tr).contDiffAt).differentiableAt (by simp)
  have df : DifferentiableAt ℝ F z :=
    (((smooth (e.symm z)).comp z tr).contDiffAt).differentiableAt (by simp)
  have dmul := fderiv_chart_repr_apply (fun x => α x • f x) e atlas hz
    ((regular.smul smooth).contMDiffAt.mdifferentiableAt (by simp)) u
  have native := fderiv_chart_repr_apply f e atlas hz
    (smooth.contMDiffAt.mdifferentiableAt (by simp)) u
  change fderiv ℝ (fun y => a y • F y) z u = _ at dmul
  change fderiv ℝ F z u = _ at native
  rw [← dmul, ← native, fderiv_fun_smul da df]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] <;> rfl

/-- Twice the unweighted scalar position mass, at the original material point. -/
def physicalPositionSquare {Θ : Type*} (V : GlobalSamplingPrimary Θ n M) (θ : Θ) (x : M) : ℝ :=
  inner ℝ (V.realPosition θ x) (V.realPosition θ x) +
    inner ℝ (V.imagPosition θ x) (V.imagPosition θ x)

/-- The mixed position–velocity term is charted in the original material variable. -/
def physicalPositionMoment {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (θ : Θ) (e : OpenPartialHomeomorph M Model) (z u : Model) : ℝ :=
  inner ℝ (V.realPosition θ (e.symm z)) (weightChartVelocity e (V.realPosition θ) z u) +
    inner ℝ (V.imagPosition θ (e.symm z)) (weightChartVelocity e (V.imagPosition θ) z u)

/-- Product rule for the complete Hermitian tensor of the two actual masked positions. -/
theorem materialAmplitudePrimary_mean {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (e : OpenPartialHomeomorph M Model) (atlas : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (θ : Θ) {z : Model} (hz : z ∈ e.target) (u v : Model) :
    let a := α (e.symm z)
    let da := fderiv ℝ (α ∘ (e.symm : Model → M)) z
    (materialAmplitudePrimary V α regular).chartMean e θ z u v =
      a ^ 2 * V.chartMean e θ z u v + (1/2 : ℝ) *
        (a * (da u * physicalPositionMoment V θ e z v +
          da v * physicalPositionMoment V θ e z u) +
          da u * da v * physicalPositionSquare V θ (e.symm z)) := by
  dsimp only
  let pair (f : M → PacketTarget) (u v : Model) :=
    inner ℝ (weightChartVelocity e f z u) (weightChartVelocity e f z v)
  change (1/2 : ℝ) * (pair (fun x => α x • V.realPosition θ x) u v +
    pair (fun x => α x • V.imagPosition θ x) u v) =
    _ * ((1/2 : ℝ) * (pair (V.realPosition θ) u v + pair (V.imagPosition θ) u v)) + _
  dsimp only [pair, physicalPositionMoment, physicalPositionSquare]
  rw [amplitude_velocity e atlas hz α regular _ (V.realSmooth θ) u,
    amplitude_velocity e atlas hz α regular _ (V.realSmooth θ) v,
    amplitude_velocity e atlas hz α regular _ (V.imagSmooth θ) u,
    amplitude_velocity e atlas hz α regular _ (V.imagSmooth θ) v]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (weightChartVelocity e (V.realPosition θ) z u) (V.realPosition θ (e.symm z)),
    real_inner_comm (weightChartVelocity e (V.imagPosition θ) z u) (V.imagPosition θ (e.symm z))]
  ring

private theorem packet_rotation_inner (s : ℝ) (a b c f : PacketTarget) :
    inner ℝ (Real.cos s • a - Real.sin s • b) (Real.cos s • c - Real.sin s • f) +
      inner ℝ (Real.sin s • a + Real.cos s • b) (Real.sin s • c + Real.cos s • f) =
        inner ℝ a c + inner ℝ b f := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (norm := ring_nf) (inner ℝ a c + inner ℝ b f) * Real.sin_sq_add_cos_sq s

private theorem packet_carrier_cancel (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (d : ℝ) (y v : Model) :
    inner ℝ (a y) (realRow ξ a b d y v) + inner ℝ (b y) (imagRow ξ a b d y v) =
      d * (inner ℝ (a y) (envelopeRow a y v) + inner ℝ (b y) (envelopeRow b y v)) := by
  simp only [realRow, imagRow, inner_sub_right, inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (b y) (a y)]
  ring

/-- Cancellation of the common carrier holds for the positions themselves and for
their mixed first moments. Its fourth and third powers of the width are explicit. -/
theorem gaussian_position_moments (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    {d : ℝ} (hd : d ≠ 0) (z y : Model)
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    let x := z + d • y
    let r := realPosition ξ a b z d
    let i := imagPosition ξ a b z d
    (inner ℝ (r x) (r x) + inner ℝ (i x) (i x) =
      d^4 * envelope y ^ 2 * (inner ℝ (a y) (a y) + inner ℝ (b y) (b y))) ∧
    ∀ v : Model, inner ℝ (r x) (fderiv ℝ r x v) + inner ℝ (i x) (fderiv ℝ i x v) =
      d^3 * envelope y ^ 2 *
        (inner ℝ (a y) (envelopeRow a y v) + inner ℝ (b y) (envelopeRow b y v)) := by
  intro x r i
  let t := phase ξ z x / d^2
  let p := positionAmplitude a z d x
  let q := positionAmplitude b z d x
  have offset_at : offset z d x = y := offset_centered hd z y
  have pv : p = (d^2 * envelope y) • a y := by simp only [p, positionAmplitude, offset_at, smul_smul]
  have qv : q = (d^2 * envelope y) • b y := by simp only [q, positionAmplitude, offset_at, smul_smul]
  obtain ⟨pr,pi⟩ := position_rotation ξ a b z d x
  change r x = Real.cos t • p - Real.sin t • q at pr
  change i x = Real.sin t • p + Real.cos t • q at pi
  constructor
  · rw [pr, pi, packet_rotation_inner, pv, qv]
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  · intro v
    let R := realRow ξ a b d y v
    let I₀ := imagRow ξ a b d y v
    obtain ⟨dr,di⟩ := position_derivatives ξ a b hd z y v ha hb
    change fderiv ℝ r x v = envelope y • (Real.cos t • R - Real.sin t • I₀) at dr
    change fderiv ℝ i x v = envelope y • (Real.sin t • R + Real.cos t • I₀) at di
    rw [pr, pi, dr, di, real_inner_smul_right, real_inner_smul_right, ← mul_add,
      packet_rotation_inner, pv, qv, real_inner_smul_left, real_inner_smul_left, ← mul_add,
      packet_carrier_cancel]
    ring

/-- Demodulated physical kernel for multiplication by an arbitrary spatial amplitude.
Here A is its actual value, and dA is its actual covector at the observation. -/
def spatialAmplitudeKernel (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (d : ℝ) (y : Model) (A : ℝ) (dA : Model →L[ℝ] ℝ) (u v : Model) : ℝ :=
  let mixed := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let mass := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  A^2 * kernel ξ a b d y u v +
    d^3 * ((1/2:ℝ) * envelope y^2 * A * (dA u * mixed v + dA v * mixed u)) +
    d^4 * ((1/2:ℝ) * envelope y^2 * (dA u * dA v) * mass)

/-- The value and the two first width coefficients of the additional term vanish. -/
theorem spatialAmplitudeKernel_remainder (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (y : Model) (A : ℝ) (dA : Model →L[ℝ] ℝ) (u v : Model) :
    ∃ p₃ p₄ : ℝ, ∀ d : ℝ,
      spatialAmplitudeKernel ξ a b d y A dA u v - A^2 * kernel ξ a b d y u v =
        d^3 * p₃ + d^4 * p₄ := by
  let B := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let mass := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  refine ⟨(1/2:ℝ)*envelope y^2*A*(dA u*B v+dA v*B u),
    (1/2:ℝ)*envelope y^2*(dA u*dA v)*mass, fun d => ?_⟩
  dsimp only [spatialAmplitudeKernel, B, mass]
  ring


/-- A fixed physical mother gives the demodulated formula on its actual chart
at every admitted positive width, for every angle and every observed offset. -/
theorem materialAmplitudePrimary_gaussian {L Θ : Type*} [Fintype L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {j : L}
    {G : CenteredGaussianMenu Θ n} {K W : Set Model} {scale : ℝ → ℝ}
    (P : GaussianSourcePlan G site j K W scale)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    {d : ℝ} (hd : d ∈ Ioc 0 P.cap) {x : Model} (hx : x ∈ P.tube.centerWindow)
    (θ : Θ) (y u v : Model) (hit : x + d • y ∈ (site.chart j).target) :
    let e := site.chart j
    let z := x + d • y
    let m := G.mark θ (d,x)
    let amp := m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true
    (materialAmplitudePrimary (P.family d x) α regular).chartMean e θ z u v =
      spatialAmplitudeKernel m.frequency (amp false (scale d)) (amp true (scale d))
        d y (α (e.symm z)) (fderiv ℝ (α ∘ (e.symm : Model → M)) z) u v := by
  intro e z m amp
  let V := P.family d x
  let a := amp false (scale d)
  let b := amp true (scale d)
  let R := realPosition m.frequency a b x d
  let I₀ := imagPosition m.frequency a b x d
  have cs (t : Bool) : ContDiff ℝ ∞ (amp t (scale d)) :=
    (GaussianPrimary.chartAmplitude_joint (G.mark θ) (G.mark_smooth θ) G.cutoff G.regularCutoff
      G.coordinate G.grade G.multi (fun _ => scale d) contDiff_const t).comp
        (contDiff_const.prodMk contDiff_id)
  have da : DifferentiableAt ℝ a y := (cs false).differentiable (by simp) y
  have db : DifferentiableAt ℝ b y := (cs true).differentiable (by simp) y
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  obtain ⟨re,im⟩ := P.family_chart_germs hd hx θ hit
  change (V.realPosition θ ∘ (e.symm : Model → M)) =ᶠ[𝓝 z] R at re
  change (V.imagPosition θ ∘ (e.symm : Model → M)) =ᶠ[𝓝 z] I₀ at im
  have rv : V.realPosition θ (e.symm z) = R z := re.eq_of_nhds
  have iv : V.imagPosition θ (e.symm z) = I₀ z := im.eq_of_nhds
  have dr (w : Model) : weightChartVelocity e (V.realPosition θ) z w = fderiv ℝ R z w :=
    (fderiv_chart_repr_apply _ e atlas hit
      ((V.realSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : Model →L[ℝ] PacketTarget => l w) (re.fderiv_eq (𝕜 := ℝ)))
  have di (w : Model) : weightChartVelocity e (V.imagPosition θ) z w = fderiv ℝ I₀ z w :=
    (fderiv_chart_repr_apply _ e atlas hit
      ((V.imagSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : Model →L[ℝ] PacketTarget => l w) (im.fderiv_eq (𝕜 := ℝ)))
  have native : V.chartMean e θ z u v = kernel m.frequency a b d y u v := by
    change (1/2:ℝ)*(inner ℝ (weightChartVelocity e (V.realPosition θ) z u)
      (weightChartVelocity e (V.realPosition θ) z v) +
      inner ℝ (weightChartVelocity e (V.imagPosition θ) z u)
        (weightChartVelocity e (V.imagPosition θ) z v)) = _
    rw [dr, dr, di, di]
    exact actual_hermitian m.frequency a b hd.1.ne' x y u v da db
  let B := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let H := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  obtain ⟨mass,mixed⟩ := gaussian_position_moments m.frequency a b hd.1.ne' x y da db
  have hmass : physicalPositionSquare V θ (e.symm z) = d^4*envelope y^2*H := by
    rw [physicalPositionSquare,rv,iv]
    exact mass
  have hmoment (w : Model) : physicalPositionMoment V θ e z w = d^3*envelope y^2*B w := by
    rw [physicalPositionMoment,rv,iv,dr,di]
    exact mixed w
  change (materialAmplitudePrimary V α regular).chartMean e θ z u v =
    spatialAmplitudeKernel m.frequency a b d y _ _ u v
  rw [materialAmplitudePrimary_mean V α regular e atlas θ hit u v, native,
    hmoment, hmoment, hmass]
  dsimp only [spatialAmplitudeKernel,B,H]
  ring

end SpatialAmplitude


section ScalarPacketMass

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GaussianPrimary
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

/-- Freeze the carrier width for a mass reading, retaining every original
width power of its polynomial amplitudes in the corresponding coefficient. -/
private def positionMassMark (m : PolynomialMark J n (criticalDim n))
    (grades : J → ℕ) (ξ : Model →L[ℝ] ℝ) : PolynomialMark J n (criticalDim n) :=
  { m with width := 0, frequency := ξ,
    realCoeff := fun j => m.width ^ grades j • m.realCoeff j,
    imagCoeff := fun j => m.width ^ grades j • m.imagCoeff j }

private theorem positionMassMark_amplitude (m : PolynomialMark J n (criticalDim n))
    (grades : J → ℕ) (ξ : Model →L[ℝ] ℝ) (χ : Model → ℝ)
    (c : Fin n → Model →L[ℝ] ℝ) (power : J → Fin n → ℕ) (side : Bool) (s : ℝ) :
    (positionMassMark m grades ξ).chartAmplitude χ c (fun _=>0) power true side s =
      m.chartAmplitude χ c grades power true side s := by
  funext y
  cases side <;> simp only [PolynomialMark.chartAmplitude,PolynomialMark.chirped,positionMassMark,
    if_true,Bool.false_eq_true,if_false]
  all_goals
    simp only [PolynomialMark.polynomial,pow_zero,one_mul,smul_smul,mul_comm]

/-- Scalar mass reader on the very same compact material class. -/
private def positionMassMenu (A : GrowingPrimaryMenu J P n) (ξ : Model →L[ℝ] ℝ) :
    GrowingPrimaryMenu J P n :=
  { A with mark := fun p => positionMassMark (A.mark p) A.grade ξ,grade := fun _=>0,
    smoothMark := ⟨contDiff_const,A.smoothMark.weight,contDiff_const,A.smoothMark.damping,A.smoothMark.chirp,
      fun j => ((A.smoothMark.width).pow (A.grade j)).smul (A.smoothMark.realCoeff j),
      fun j => ((A.smoothMark.width).pow (A.grade j)).smul (A.smoothMark.imagCoeff j)⟩ }

/-- The scalar density of the squared physical position after removal of d⁴. -/
def positionMassDensity (A : GrowingPrimaryMenu J P n) (q : P×Model) : ℝ :=
  let m := A.mark q.1
  let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
  m.weight*(1/2:ℝ)*envelope q.2^2*(‖c false 0 q.2‖^2 + ‖c true 0 q.2‖^2)

private theorem mass_slot (A : GrowingPrimaryMenu J P n) (ξ : Model →L[ℝ] ℝ) (w : Model)
    (value : ξ w=1) :
    (positionMassMenu A ξ).fullSlot w w = positionMassDensity A := by
  funext q
  let m := A.mark q.1
  let c := (positionMassMark m A.grade ξ).chartAmplitude A.cutoff A.coordinate (fun _=>0) A.powers true
  change m.weight * kernel ξ (c false 0) (c true 0) 0 q.2 w w = _
  rw [zero_width,value,←envelope_sq]
  change _ = m.weight*(1/2:ℝ)*envelope q.2^2*(_+_)
  dsimp only [c]
  rw [positionMassMark_amplitude,positionMassMark_amplitude]
  ring

/-- The Gaussian decay price includes derivatives jointly in the material
parameter and in the offset, with the scalar weight of the original mark. -/
theorem positionMassDensity_price (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (i : Fin n) (N : ℕ) :
    ContDiff ℝ ∞ (positionMassDensity A) ∧ ∃ C>0,∀ p∈A.parameters,∀ y:Model,∀ j≤N,
      ‖iteratedFDeriv ℝ j (positionMassDensity A) (p,y)‖ ≤ C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  let w := nativeSlotBasis n i
  let ξ := ((nativeSlotBasis n).coord i).toContinuousLinearMap
  have one : ξ w = 1 := by simp [ξ,w,Module.Basis.coord_apply]
  let B := positionMassMenu A ξ
  have eq := mass_slot A ξ w one
  rw [←eq]
  exact ⟨B.fullSlot_smooth w w,B.fullSlot_mixed_price plateau w w N⟩

private theorem squared_norm_velocity (f : Model → PacketTarget) (y u : Model)
    (reg : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun x=>‖f x‖^2) y u = 2*inner ℝ (f y) (fderiv ℝ f y u) := by
  have h := (hasStrictFDerivAt_norm_sq (f y)).hasFDerivAt.comp y reg.hasFDerivAt
  rw [h.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,innerSL_apply_apply]

/-- Differentiating the scalar mass in offset space gives exactly the mixed
slow position–velocity entry occurring in the third-order cutoff term. -/
private def packetCutMass (menu : GrowingPrimaryMenu J P n) (ρ:ℝ) (q:P × Model) : ℝ :=
  let m:=menu.mark q.1
  let f:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
  m.weight*(1/2:ℝ)*envelope q.2^2*(‖f false ρ q.2‖^2+‖f true ρ q.2‖^2)

private theorem packetCutMass_offset (A : GrowingPrimaryMenu J P n) (ρ:ℝ) (p : P) (y u : Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let a := c false ρ
    let b := c true ρ
    fderiv ℝ (fun w=>packetCutMass A ρ (p,w)) y u =
      m.weight*envelope y^2*
        (inner ℝ (a y) (envelopeRow a y u) + inner ℝ (b y) (envelopeRow b y u)) := by
  intro m c a b
  have smooth (side : Bool) : ContDiff ℝ ∞ (c side ρ) :=
    (chartAmplitude_joint A.mark A.smoothMark A.cutoff A.smoothCutoff A.coordinate A.grade A.powers
      (fun _=>ρ) contDiff_const side).comp (contDiff_const.prodMk contDiff_id)
  have da : DifferentiableAt ℝ a y := (smooth false).differentiable (by simp) _
  have db : DifferentiableAt ℝ b y := (smooth true).differentiable (by simp) _
  let v := fun z:Model=>‖a z‖^2+‖b z‖^2
  have da₂ : DifferentiableAt ℝ (fun z=>‖a z‖^2) y :=
    ((hasStrictFDerivAt_norm_sq (a y)).hasFDerivAt.comp y da.hasFDerivAt).differentiableAt
  have db₂ : DifferentiableAt ℝ (fun z=>‖b z‖^2) y :=
    ((hasStrictFDerivAt_norm_sq (b y)).hasFDerivAt.comp y db.hasFDerivAt).differentiableAt
  have dv : DifferentiableAt ℝ v y := da₂.add db₂
  have ds := (envelope_smooth (n:=n)).differentiable (by simp) y
  have derivative := (((ds.hasFDerivAt.mul ds.hasFDerivAt).mul dv.hasFDerivAt).const_mul
    (m.weight*(1/2:ℝ))).fderiv
  have eq : (fun z=>packetCutMass A ρ (p,z)) =
      fun z=>(m.weight*(1/2:ℝ))*((envelope z*envelope z)*v z) := by
    funext z
    dsimp only [packetCutMass,m,c,a,b,v]
    ring
  rw [eq,derivative]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,Function.comp_apply,
    envelope_derivative, v, fderiv_fun_add da₂ db₂,squared_norm_velocity a y u da,
    squared_norm_velocity b y u db, envelopeRow,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

theorem positionMassDensity_offset (A : GrowingPrimaryMenu J P n) (p : P) (y u : Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let a := c false 0
    let b := c true 0
    fderiv ℝ (fun w=>positionMassDensity A (p,w)) y u =
      m.weight*envelope y^2*
        (inner ℝ (a y) (envelopeRow a y u) + inner ℝ (b y) (envelopeRow b y u)) := by
  exact packetCutMass_offset A 0 p y u

/-- Scalar reader for the two extra tensor terms. The derivative is in
the offset variable alone, before translating the spatial centers. -/
def positionMassRead (A : GrowingPrimaryMenu J P n) (u : Option Model) : P×Model → ℝ :=
  match u with
  | none => positionMassDensity A
  | some w => fun q => fderiv ℝ (positionMassDensity A) q (0,w)

theorem positionMassRead_price (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1) (i : Fin n) (u : Option Model) (N : ℕ) :
    ContDiff ℝ ∞ (positionMassRead A u) ∧ ∃ C>0,∀ p∈A.parameters,∀ y:Model,∀ k≤N,
      ‖iteratedFDeriv ℝ k (positionMassRead A u) (p,y)‖≤C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  cases u with
  | none => exact positionMassDensity_price A plateau i N
  | some w =>
    obtain ⟨smooth,C,pos,bound⟩ := positionMassDensity_price A plateau i (N+1)
    let v : P×Model := (0,w)
    let U := fderiv ℝ (positionMassDensity A)
    have reg : ContDiff ℝ ∞ U := smooth.fderiv_right (by simp)
    have good : ContDiff ℝ ∞ (positionMassRead A (some w)) := reg.clm_apply contDiff_const
    refine ⟨good,(1+‖v‖)*C,mul_pos (by positivity) pos,?_⟩
    intro p hp y k hk
    have atPoint : ContDiffAt ℝ k U (p,y) := reg.contDiffAt.of_le (by simp)
    have read := norm_iteratedFDeriv_clm_apply_const (c:=v) atPoint le_rfl
    have next := bound p hp y (k+1) (by omega)
    change ‖iteratedFDeriv ℝ k (fun q=>U q v) (p,y)‖≤_ 
    calc
      _ ≤ ‖v‖*‖iteratedFDeriv ℝ k U (p,y)‖ := read
      _ = ‖v‖*‖iteratedFDeriv ℝ (k+1) (positionMassDensity A) (p,y)‖ := by
        rw [show U=fderiv ℝ (positionMassDensity A) from rfl,norm_iteratedFDeriv_fderiv]
      _ ≤ ‖v‖*(C*Real.exp (-(A.dampingFloor/2)*‖y‖^2)) :=
        mul_le_mul_of_nonneg_left next (norm_nonneg _)
      _ ≤ _ := by nlinarith only [mul_pos pos (Real.exp_pos (-(A.dampingFloor/2)*‖y‖^2))]

theorem positionMassRead_some (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1) (i : Fin n) (p : P) (y u : Model) :
    positionMassRead A (some u) (p,y) =
      let m := A.mark p
      let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
      m.weight * envelope y^2 * (inner ℝ (c false 0 y) (envelopeRow (c false 0) y u) +
        inner ℝ (c true 0 y) (envelopeRow (c true 0) y u)) := by
  have reg := (positionMassDensity_price A plateau i 0).1
  let J₀ := ContinuousLinearMap.inr ℝ P Model
  have affine : (fun z:Model=>(p,z)) = fun z=>(p,0)+J₀ z := by funext z; simp [J₀]
  have dh : HasFDerivAt (fun z:Model=>(p,z)) J₀ y := by
    rw [affine]
    simpa only [zero_add] using J₀.hasFDerivAt.const_add (p,0)
  have h := ((reg.differentiable (by simp) (p,y)).hasFDerivAt.comp y dh).fderiv
  change fderiv ℝ (fun z=>positionMassDensity A (p,z)) y =
    (fderiv ℝ (positionMassDensity A) (p,y)).comp J₀ at h
  exact (congrArg (fun l:Model→L[ℝ]ℝ=>l u) h).symm.trans (positionMassDensity_offset A p y u)


/-- Read a weighted material mark at zero inverse cutoff radius in the
original compact chart. The two additional slots are the scalar read
and its offset derivative on that same material, direction and profile. -/
theorem positionMassRead_masked_slot (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y:Model,‖y‖<1 → A.cutoff y=1) (i:Fin n)
    (p:P) (y:Model) (α:ℝ) (dα:Model→L[ℝ]ℝ) (u v:Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let d := m.width
    m.weight * spatialAmplitudeKernel m.frequency (c false 0) (c true 0) d y α dα u v =
      α^2 * A.fullSlot u v (p,y) + d^3 * ((1/2:ℝ)*α*
        (dα u * positionMassRead A (some v) (p,y) + dα v * positionMassRead A (some u) (p,y))) +
      d^4 * (dα u*dα v*positionMassRead A none (p,y)) := by
  intro m c d
  rw [positionMassRead_some A plateau i p y v,positionMassRead_some A plateau i p y u]
  change m.weight * spatialAmplitudeKernel m.frequency (c false 0) (c true 0) d y α dα u v =
     α^2*(m.weight*kernel m.frequency (c false 0) (c true 0) d y u v) + _ + _
  simp only [spatialAmplitudeKernel,positionMassRead,positionMassDensity,
    real_inner_self_eq_norm_sq,m,c,d]
  ring

section Integrated

open MeasureTheory Metric
open scoped ENNReal NNReal
variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω}

def sampledPositionMoment (μ : Measure ↥Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (direction : Option Model) (widthDegree centerDegree : ℕ) (x : Model) : ℝ :=
  let field := materialWidthCoefficient widthDegree (positionMassRead A direction)
  let angular := angularIntegral μ ((↑):Kθ→Ω) field
  ∫ y:Model,signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) centerDegree angular (x,y)

private theorem sampledPositionMoment_rows (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (test : Fin n) (direction : Option Model) (j r₀ : ℕ) (O : Set Model)
    (openO : IsOpen O) (admitted : ∀ θ:Kθ,∀ x∈O,(θ.val,((0:ℝ),x))∈A.parameters) (N : ℕ) :
    Nonempty (MaterialIntegralRows N ⟨1,one_pos⟩ O (volume:Measure Model)
      (fun y x:Model => signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r₀
        (angularIntegral μ ((↑):Kθ→Ω) (materialWidthCoefficient j (positionMassRead A direction))) (x,y))) := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compactAngle
  let U := positionMassRead A direction
  let V := materialWidthCoefficient j U
  let H₁ := angularIntegral μ ((↑):Kθ→Ω) V
  have su : ContDiff ℝ ∞ U := (positionMassRead_price A plateau test direction 0).1
  have sv : ContDiff ℝ ∞ V := materialWidthCoefficient_smooth j U su
  have sh : ContDiff ℝ ∞ H₁ := angularIntegral_smooth μ ((↑):Kθ→Ω) continuous_subtype_val V sv
  let source := fun y x:Model => signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r₀ H₁ (x,y)
  obtain ⟨C,hC,pay⟩ := (positionMassRead_price A plateau test direction (N+r₀+j)).2
  let B := ‖widthCoefficientMap (P:=Ω) (n:=n) (B:=ℝ) j‖*C
  let price := B*μ.real univ
  have nn : 0≤price := mul_nonneg (mul_nonneg (norm_nonneg _) hC.le) measureReal_nonneg
  refine ⟨signedSpatialMoment_rows (ContinuousLinearMap.id ℝ ℝ) N r₀ H₁ sh
    openO (half_pos A.positive) nn ?_ ⟨1,one_pos⟩ le_rfl source (fun _ _ _ => rfl)⟩
  intro x hx y k hk
  have each (θ:Kθ) : ‖iteratedFDeriv ℝ k V ((θ.val,x),y)‖ ≤ B * Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
    apply (materialWidthCoefficient_price j k U su _).trans
    have bound := pay (θ.val,((0:ℝ),x)) (admitted θ x hx) y (k+j) (by omega)
    exact (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have bound := angularIntegral_jet_price μ ((↑):Kθ→Ω) continuous_subtype_val V sv (x,y) k (ae_of_all _ each)
  simpa only [price,mul_right_comm] using bound

/-- All signed center moments of the physical mass and mixed position terms
are smooth after integration in the original angular law and spatial volume.
The outer material domain can include the entire closed observation collar. -/
theorem sampledPositionMoment_regular (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (test : Fin n) (direction : Option Model) (j r₀ : ℕ) (O : Set Model)
    (openO : IsOpen O) (admitted : ∀ θ:Kθ,∀ x∈O,(θ.val,((0:ℝ),x))∈A.parameters) :
    ContDiffOn ℝ ∞ (sampledPositionMoment μ A direction j r₀) O := by
  exact materialIntegral_smooth openO (sampledPositionMoment_rows μ compactAngle A plateau test direction
    j r₀ O openO admitted)

end Integrated

end ScalarPacketMass


section MaterialPatchTensors

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GaussianPrimary IsManifold

private def forgetScalarForm {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (b : X→L[ℝ]X→L[ℝ]ℝ) : LinearMap.BilinForm ℝ X where
  toFun v := (b v).toLinearMap
  map_add' v w := by ext u; simp
  map_smul' t v := by ext u; simp

private def covectorChartForm {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor:S≃ₗ[ℝ]SymmetricSquare Model) :
    StrongDual ℝ S →L[ℝ] ChartForm Model :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => (TensorProduct.curry
      ((c.toLinearMap.comp tensor.symm.toLinearMap).comp (symmetricSquareQuotient Model))).toContinuousBilinearMap
    map_add' := by intro c b; ext u v; rfl
    map_smul' := by intro t c; ext u v; rfl }

private theorem covectorChartForm_apply {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor:S≃ₗ[ℝ]SymmetricSquare Model) (c:StrongDual ℝ S) (u v : Model) :
    covectorChartForm tensor c u v = c (tensor.symm (symmetricSquareProduct Model u v)) := rfl

/-- A symmetric chart coefficient is placed on its actual two tangent
slots. Values outside the source chart are zero. -/
def materialPatchTensor (e:OpenPartialHomeomorph M Model) (B:Model→ChartForm Model)
    (symm : ∀ z u v,B z u v=B z v u) : SymmetricTensorSection (I:=IM) (M:=M) := by
  classical
  refine ⟨fun x => if x∈e.source then forgetScalarForm (maximalTensorReconstruct e B x) else 0,?_⟩
  intro x
  constructor
  intro u v
  by_cases hx:x∈e.source
  · simp only [if_pos hx]
    exact symm (e x) (forwardChartFrame e x u) (forwardChartFrame e x v)
  · simp only [if_neg hx,LinearMap.zero_apply]

theorem materialPatchTensor_observed (e ob:OpenPartialHomeomorph M Model)
    (he:e∈maximalAtlas IM ∞ M) (ho:ob∈maximalAtlas IM ∞ M)
    (B:Model→ChartForm Model) (symm:∀ z u v,B z u v=B z v u) {y:Model} (hy:y∈ob.target)
    (hit:ob.symm y∈e.source) :
    let back := (e:M→Model) ∘ (ob.symm:Model→M)
    chartTensorField ob (materialPatchTensor e B symm).val y =
      (B (back y)).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y) := by
  intro back
  have native := maximalTensorCoordinates_reconstruct he ho hy hit B
  apply Eq.trans _ native
  ext u v
  change (if ob.symm y∈e.source then forgetScalarForm (maximalTensorReconstruct e B (ob.symm y)) else 0)
    (inverseChartTangent ob y u) (inverseChartTangent ob y v)=_
  rw [if_pos hit]
  rfl

/-- Vanishing of the chart coefficient outside the closed physical support
makes zero extension smooth in every overlapping observing chart. -/
theorem materialPatchTensor_regular (e:OpenPartialHomeomorph M Model) (he:e∈maximalAtlas IM ∞ M)
    (B:Model→ChartForm Model) (symm:∀ z u v,B z u v=B z v u)
    (smooth:ContDiffOn ℝ ∞ B e.target) (K:Set M) (closed:IsClosed K) (inside:K⊆e.source)
    (off:∀ z∈e.target,e.symm z∉K→B z=0)
    (ob:OpenPartialHomeomorph M Model) (ho:ob∈maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField ob (materialPatchTensor e B symm).val) ob.target := by
  classical
  let F := chartTensorField ob (materialPatchTensor e B symm).val
  intro y hy
  change ContDiffWithinAt ℝ ∞ F ob.target y
  by_cases hit:ob.symm y∈e.source
  · let U := ob.target ∩ (ob.symm:Model→M) ⁻¹' e.source
    let back := (e:M→Model) ∘ (ob.symm:Model→M)
    have hopen : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have reg : ContDiffOn ℝ ∞ back U := by
      intro x hx
      exact (((contMDiffAt_of_mem_maximalAtlas he hx.2).comp x
        (contMDiffAt_symm_of_mem_maximalAtlas ho hx.1)).contDiffAt).contDiffWithinAt
    have bs : ContDiffOn ℝ ∞ (B ∘ back) U := smooth.comp reg (fun x hx=>e.map_source hx.2)
    have ds := reg.fderiv_of_isOpen hopen (m:=∞) (by simp)
    have tr := chartForm_pullback_contDiffOn bs ds
    have onU : ContDiffOn ℝ ∞ F U := tr.congr (fun x hx=>materialPatchTensor_observed e ob he ho B symm hx.1 hx.2)
    exact (onU.contDiffAt (hopen.mem_nhds ⟨hy,hit⟩)).contDiffWithinAt
  · have outside:ob.symm y∈Kᶜ := fun hk=>hit (inside hk)
    have near:∀ᶠ z in 𝓝 y,ob.symm z∉K :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hy)).preimage_mem_nhds
        (closed.isOpen_compl.mem_nhds outside)
    have zero:F=ᶠ[𝓝 y] (fun _=>0) := by
      filter_upwards [near,ob.open_target.mem_nhds hy] with z hz zt
      by_cases src:ob.symm z∈e.source
      · rw [show F z=_ from materialPatchTensor_observed e ob he ho B symm zt src]
        rw [off _ (e.map_source src) (by simpa only [e.left_inv src] using hz)]
        ext u v; rfl
      · ext u v
        change (if ob.symm z∈e.source then forgetScalarForm (maximalTensorReconstruct e B (ob.symm z)) else 0)
            (inverseChartTangent ob z u) (inverseChartTangent ob z v)=0
        simp [src]
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

end MaterialPatchTensors


section GaussianCorrectionMoments

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GaussianPrimary MeasureTheory
open scoped ENNReal NNReal

variable {Θ L I : Type*} [Fintype L] [Fintype I]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {Kθ:Set Θ} {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {index:L}
  {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h:ℕ}
  {F:M→CriticalEmbedding.E (criticalDim n)} {σ:ℝ} {N:NormalMeanChart S h F (site.chart index) σ}
  {A:(z:N.domain)→PhysicalMeanCover N z.val z.property Kθ}
  (G:SpatialGaussianFamily (site:=site) (i:=index) A I) {t:MeanIntensityField A}

private def originalPositionMenu (a:I) (c:G.Coefficients a t) :
    GrowingPrimaryMenu (Fin (G.menu a).size) (Θ×(ℝ×Model)) n :=
  GaussianSourcePlan.angularMenu (G.menu a) c.raw c.smooth c.density c.smoothDensity
    (Kθ×ˢ({(0:ℝ)}×ˢc.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod c.compact))
    c.floor.choose c.floor.choose_spec.1 c.floor.choose_spec.2

/-- Each complementary width and center degree uses the fixed angular law,
the original scaled mark and a single copy of its signed density/Jacobian. -/
def nativePositionCoefficient (coeff:∀a,G.Coefficients a t) (direction:Option Model)
    (grade:ℕ) (z:Model) : ℝ :=
  ∑ a,∑ j:Fin (grade+1),sampledPositionMoment G.law₀ (originalPositionMenu G a (coeff a))
    direction j.val (grade-j.val) z

theorem nativePositionCoefficient_regular (coeff:∀a,G.Coefficients a t) (direction:Option Model)
    (grade:ℕ) (i:Fin n) (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters) :
    ContDiffOn ℝ ∞ (nativePositionCoefficient G coeff direction grade) N.domain := by
  classical
  letI := G.law₀_finite
  apply ContDiffOn.sum (s:=Finset.univ)
  intro a _
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  let E₀ := coeff a
  let menu := originalPositionMenu G a E₀
  have here : ContDiffOn ℝ ∞ (sampledPositionMoment G.law₀ menu direction j.val (grade-j.val))
      (interior E₀.compactCenters) := by
    apply sampledPositionMoment_regular G.law₀ G.compactAngle menu (G.menu a).plateau i direction _ _
      (interior E₀.compactCenters) isOpen_interior
    intro θ x hx
    exact ⟨θ.property,by simp,interior_subset hx⟩
  exact here.mono (subset_closure.trans (thick a))

/-- Place real slot data in the fixed native basis, with both covariant
slots retaining their actual coefficients. -/
private def materialSlotForm (f:Fin n×Fin n→ℝ) : ChartForm Model :=
  ∑ i:Fin n,∑ j:Fin n,f (i,j) •
    (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight ((nativeSlotBasis n).coord j).toContinuousLinearMap)

private theorem materialSlotForm_read (f:Fin n×Fin n→ℝ) (i j:Fin n) :
    materialSlotForm f (nativeSlotBasis n i) (nativeSlotBasis n j)=f (i,j) := by
  classical
  simp [materialSlotForm,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]

private theorem materialSlotForm_symmetric (f:Fin n×Fin n→ℝ) (symm:∀ i j,f(i,j)=f(j,i))
    (u v:Model) : materialSlotForm f u v=materialSlotForm f v u := by
  classical
  rw [materialSlotForm]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [symm j i]
  ring

private theorem materialSlotForm_smooth {O:Set Model} (f:Model→Fin n×Fin n→ℝ)
    (regular:∀ i j,ContDiffOn ℝ ∞ (fun z=>f z (i,j)) O) :
    ContDiffOn ℝ ∞ (fun z=>materialSlotForm (f z)) O := by
  classical
  apply ContDiffOn.sum (s:=Finset.univ)
  intro i _
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  exact (regular i j).smul contDiffOn_const

/-- The physical third- and fourth-order pieces, including every signed
center moment of the correct degree. A negative complementary degree
contributes zero. All coefficient functions come from the same mother
family and the same intensity chosen for this earlier stage. -/
def materialAmplitudeCorrectionSlots (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (grade:ℕ) (z:Model) (ij:Fin n×Fin n) : ℝ :=
  let u := nativeSlotBasis n ij.1
  let v := nativeSlotBasis n ij.2
  let dα := fderiv ℝ α z
  (if 3≤grade then (1/2:ℝ)*α z * (dα u * nativePositionCoefficient G coeff (some v) (grade-3) z+
    dα v * nativePositionCoefficient G coeff (some u) (grade-3) z) else 0) +
    (if 4≤grade then dα u*dα v*nativePositionCoefficient G coeff none (grade-4) z else 0)

private theorem materialAmplitudeCorrectionSlots_symmetric (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (grade:ℕ) (z:Model) (i j:Fin n) :
    materialAmplitudeCorrectionSlots G coeff α grade z (i,j) =
      materialAmplitudeCorrectionSlots G coeff α grade z (j,i) := by
  unfold materialAmplitudeCorrectionSlots
  dsimp only
  by_cases c:3≤grade <;> by_cases b:4≤grade <;> simp [c,b,add_comm,mul_comm]

theorem materialAmplitudeCorrection_regular (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (regular:ContDiff ℝ ∞ α) (grade:ℕ)
    (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters) :
    ContDiffOn ℝ ∞ (fun z=>materialSlotForm (materialAmplitudeCorrectionSlots G coeff α grade z)) N.domain := by
  apply materialSlotForm_smooth
  intro i j
  let slope := fun v:Model => (fun z:Model=>fderiv ℝ α z v)
  have ds (v:Model) : ContDiffOn ℝ ∞ (slope v) N.domain :=
    ((regular.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn
  have dr (v:Option Model) (k:ℕ) := nativePositionCoefficient_regular G coeff v k i thick
  have cross := ((ds (nativeSlotBasis n i)).mul (dr (some (nativeSlotBasis n j)) (grade-3))).add
    ((ds (nativeSlotBasis n j)).mul (dr (some (nativeSlotBasis n i)) (grade-3)))
  have main := ((contDiffOn_const (c:=(1/2:ℝ))).mul regular.contDiffOn).mul cross
  have last := ((ds (nativeSlotBasis n i)).mul (ds (nativeSlotBasis n j))).mul (dr none (grade-4))
  by_cases h₃:3≤grade <;> by_cases h₄:4≤grade
  · simpa only [materialAmplitudeCorrectionSlots,if_pos h₃,if_pos h₄,slope] using main.add last
  · simpa only [materialAmplitudeCorrectionSlots,if_pos h₃,if_neg h₄,add_zero,slope] using main
  · simpa only [materialAmplitudeCorrectionSlots,if_neg h₃,if_pos h₄,zero_add,slope] using last
  · simpa only [materialAmplitudeCorrectionSlots,if_neg h₃,if_neg h₄,add_zero] using
      (contDiffOn_const (𝕜:=ℝ) (c:=(0:ℝ)) (s:=N.domain) (n:=∞))

end GaussianCorrectionMoments

section PlacedFiniteMaterialTables

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {idx : L} {x₀ : M}
  {j₀ : S₀≃ₗ[ℝ] SymmetricSquare Model} {g₁ : S₀≃L[ℝ] StrongDual ℝ S₀} {H : Type*}
  {laws : H→∀ k,Measure (NativeMarkSource 96 k)} {bounds : H→∀ k,Set (NativeMarkSource 96 k)}
  {r : ℝ} (R : OriginalSpatialSiteRoom (h:=h) site idx j₀ g₁ laws bounds r x₀)

def OriginalSpatialSiteRoom.active := Metric.ball R.center R.radius

variable (part₀ : Model→ℝ) (regular : ContDiff ℝ ∞ part₀) (cc : HasCompactSupport part₀)
  (inside : tsupport part₀⊆R.active)

def OriginalSpatialSiteRoom.allocatedNormal : NormalMeanChart S₀ h site.reference (site.chart idx) site.σ :=
  normalForcingRoom R.normal R.active Metric.isOpen_ball (R.subset.trans R.packet.inDomain)
    part₀ regular cc inside

local notation "Nₚ" => R.allocatedNormal part₀ regular cc inside

def OriginalSpatialSiteRoom.allocatedCover (z : Nₚ.domain) :
    PhysicalMeanCover Nₚ z.val z.property R.packet.commonBody :=
  R.packet.localCover (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed z

local notation "Aₚ" => R.allocatedCover part₀ regular cc inside

/-- Use the two already selected cutoffs and the same transport plan on every
label, independently of the local partition, the intensity, and the requested
Taylor order. -/
def OriginalSpatialSiteRoom.gaussian (order : ℕ) :
    SpatialGaussianFamily (site:=site) (i:=idx) Aₚ (Fin R.packet.count) :=
  R.packet.spatialFamily (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed R.ground.gate R.ground.smoothGate
    R.ground.gateSupport (fun z hz=>(R.ground.plateau z (subset_closure hz)).eq_of_nhds)
    R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut order
    (fun j=>R.ground.plan (site:=site) (i:=idx) R.source j)

/-- On the purchased material ball the plan reads the original angular
Hessian at the same sample point, at every width. The value estimate
includes both ground vectors in the actual critical target. -/
theorem OriginalSpatialSiteRoom.gaussian_mark_bounds (order:ℕ) (rate value:ℝ)
    (early:R.packet.PolynomialGaussianBounds r rate value) :
    let G:=R.gaussian part₀ regular cc inside order
    ∀ j:Fin R.packet.count,∀ θ:R.packet.commonBody,∀ z:R.active,∀d:ℝ,
      let mark:PolynomialMark (Fin 1) n (criticalDim n):=(G.menu j).mark θ (d,z.val)
      (∀ u:Model,rate*‖u‖^2≤mark.damping u u) ∧
      ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤value := by
  intro G j θ z d mark
  let P:=R.packet
  let point:Model×NativeMarkSource 96 (P.arity j):=
    (z.val,(P.original j).offset z.val+P.samplingRadius • (P.key j θ).val)
  have insideRadius:P.samplingRadius∈Set.Icc (0:ℝ) r:=
    ⟨P.radius_pos.le,R.sample_eq.le⟩
  have bounds:=early z.val (R.subset z.property) j P.samplingRadius insideRadius (P.key j θ) d
  have eqn:mark=P.sheetPolynomial j 1 point d:=by
    change P.sheetPolynomial j (R.ground.gate z.val) point d=P.sheetPolynomial j 1 point d
    rw [(R.ground.plateau z.val (subset_closure z.property)).eq_of_nhds]
  rw [eqn]
  exact bounds

def OriginalSpatialSiteRoom.polarization (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j) :=
  R.packet.spatialEnergy (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed R.ground.gate R.ground.smoothGate
    R.ground.gateSupport (fun z hz=>(R.ground.plateau z (subset_closure hz)).eq_of_nhds)
    R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut order
    (fun k=>R.ground.plan (site:=site) (i:=idx) R.source k) j

/-- The product-law source has one genuine smooth unit intensity
certificate for each actual Gaussian label, with its two original ground
positions. The same plan is used for all future intensity coefficients. -/
theorem OriginalSpatialSiteRoom.gaussian_unit_with_prices (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,
      closure R.active⊆interior E.compactCenters ∧ E.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' R.active ∧
      E.density=(fun _=>(R.packet.density j:ℝ)) ∧ E.compactCenters⊆R.packet.window ∧
      (∀θ:R.packet.commonBody,∀z∈E.compactCenters,∀ d:ℝ,
        E.raw =ᶠ[𝓝 (θ.val,(d,z))] fun w=>repeatGroundCoefficient (G.menu j).size
          (R.packet.sheetPolynomial j 1 (w.2.2,(R.packet.original j).offset w.2.2+
            R.packet.samplingRadius • w.1 j) w.2.1)) ∧
      ∀ rate value:ℝ,R.packet.PolynomialGaussianBounds r rate value →
        ∀ θ:R.packet.commonBody,∀z∈E.compactCenters,∀d:ℝ,
          let mark:=E.raw (θ.val,(d,z))
          (∀u:Model,rate*‖u‖^2≤mark.damping u u) ∧ ∀l,
            ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  intro G
  let P := R.packet
  let key : ((v : Fin P.count)→NativeMarkSource 96 (P.arity v)) →L[ℝ] NativeMarkSource 96 (P.arity j) :=
    ContinuousLinearMap.proj j
  have fits : closure R.active⊆P.window := by
    intro z hz
    apply R.ground.gateSupport
    apply subset_tsupport
    exact (R.ground.plateau z hz).eq_of_nhds.trans_ne one_ne_zero
  obtain ⟨E,thick,cylinder,density,support,germ,prices⟩:=
    P.unit_spatial_coefficients_with_support_prices G j j key (fun θ ht=>ht j (mem_univ j))
      R.ground.compactCenter fits subset_closure (P.density j) (fun z hz t=>by
        change (1:ℝ)*(P.density j:ℝ)=(P.density j:ℝ)
        exact one_mul _) (fun θ z hz d₀=>by
        let pt:=(z,(P.original j).offset z+P.samplingRadius • key θ.val)
        change P.sheetPolynomial j (R.ground.gate z) pt d₀=repeatGroundCoefficient 1 (P.sheetPolynomial j 1 pt d₀)
        rw [(R.ground.plateau z (subset_closure hz)).eq_of_nhds] <;> rfl)
  refine ⟨E,thick,cylinder,density,support,fun θ z hz d=>germ θ.val θ.property z hz d,?_⟩
  intro rate value early θ z hz d
  exact prices rate value (by simpa only [R.sample_eq] using early) θ.val θ.property z hz d

theorem OriginalSpatialSiteRoom.gaussian_unit_with_cylinder (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,
      closure R.active⊆interior E.compactCenters ∧ E.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' R.active ∧
      E.density=fun _=>(R.packet.density j:ℝ) := by
  obtain ⟨E,thick,cylinder,density,_,_⟩:=R.gaussian_unit_with_prices part₀ regular cc inside order j
  exact ⟨E,thick,cylinder,density⟩

theorem OriginalSpatialSiteRoom.gaussian_unit_buffered (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,closure R.active⊆interior E.compactCenters := by
  obtain ⟨unit,thick,_,_⟩:=R.gaussian_unit_with_cylinder part₀ regular cc inside order j
  exact ⟨unit,thick⟩

theorem OriginalSpatialSiteRoom.gaussian_unit (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    Nonempty (G.Coefficients j SpatialGaussianFamily.unitIntensity) := by
  exact ⟨(R.gaussian_unit_with_prices part₀ regular cc inside order j).choose⟩


/-- The elected graph, cutoff, and the original single physical menu give
the smooth selected-label data of the actual Gaussian family. All labels
use the same broad signed domain, including a neighborhood of the entire
compact closure of the observation room. -/
def OriginalSpatialSiteRoom.selectedGeometry (order : ℕ) (j : Fin R.packet.count) :
    (R.gaussian part₀ regular cc inside order).SelectedLabelGeometry j := by
  let P := R.packet
  let W := R.ground
  have buffered : closure R.active⊆W.signedDomain := by
    intro z hz
    exact W.gateInside (subset_tsupport W.gate ((W.plateau z hz).eq_of_nhds.trans_ne one_ne_zero))
  exact {
    dim:=n,count:=P.count,count_pos:=P.positiveCount,label:=j,
    domain:=W.signedDomain,openDomain:=W.openSignedDomain,contains:=subset_closure.trans buffered,
    columns:=P.vector,read:=nativeMeanGraphRead R.normal P.graph P.coordinates,
    mask:=fun _=>1,guard:=fun _=>1,smoothColumns:=fun k=>(P.vector_smooth k).mono W.domainInside,
    smoothRead:=(nativeMeanGraphRead_smooth R.normal P.graph P.coordinates).mono (W.domainInside.trans P.inDomain),
    smoothMask:=contDiffOn_const,smoothGuard:=contDiffOn_const,
    signed:=fun z hz v nv=>by
      obtain ⟨k,good⟩ := W.signed z hz v nv
      exact ⟨k,(P.vector_eq z (W.domainInside hz) k).symm ▸ good⟩,
    enumeration:=fun _=>Equiv.refl _,coordinates:=fun _=>ContinuousLinearEquiv.refl ℝ _,named:=fun _=>rfl,
    sameColumns:=fun z k=>(P.common_vector R.haar R.compact z.val (R.subset z.property) k).symm,
    sameRead:=fun z H₁=>nativeMeanGraphRead_same R.normal P.graph P.coordinates z.val
      (P.inDomain (R.subset z.property)) (P.inGraph (R.subset z.property)) H₁,
    sameMask:=fun _=>rfl,sameGuard:=fun _=>rfl,cutoff:=W.gate,smoothCutoff:=W.smoothGate,
    supportCutoff:=W.gateInside,plateau:=fun z hz=>(W.plateau z (subset_closure hz)).eq_of_nhds }

/-- Keep the true density, initial integral mark, and both ground
positions while solving for an arbitrary smooth future target. -/
def OriginalSpatialSiteRoom.selectedCoefficient (order grade : ℕ) (C₀ : ℝ)
    (H₁ : Model→StrongDual ℝ S₀) (smoothH : ContDiff ℝ ∞ H₁) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    G.Coefficients j (fun z => (Aₚ z).selected grade C₀ (H₁ z.val)) :=
  (R.gaussian part₀ regular cc inside order).selectedCoefficients
    (fun k=>(R.gaussian_unit_with_prices part₀ regular cc inside order k).choose)
    (R.selectedGeometry part₀ regular cc inside order) grade C₀ H₁ smoothH j

/-- The reached physical target has a smooth ambient extension equal to
its full covector reading on this whole room. The original source chart
and frame are used at every point of the support of the extension. -/
def OriginalSpatialSiteRoom.targetExtension : Model→StrongDual ℝ S₀ :=
  fun z=>R.ground.gate z • R.normal.forcing z

theorem OriginalSpatialSiteRoom.targetExtension_smooth : ContDiff ℝ ∞ R.targetExtension :=
  ground_cut_extension R.packet.window R.packet.openWindow R.normal.forcing
    (R.normal.forcingSmooth.mono R.packet.inDomain) R.ground.gate R.ground.smoothGate R.ground.gateSupport

theorem OriginalSpatialSiteRoom.targetExtension_read :
    EqOn R.targetExtension (Nₚ.readGlobalMeanTensor site.demand) R.active := by
  intro z hz
  change R.ground.gate z • R.normal.forcing z=Nₚ.readGlobalMeanTensor site.demand z
  rw [(R.ground.plateau z (subset_closure hz)).eq_of_nhds,one_smul,
    R.forcing (R.subset hz),Nₚ.readGlobalMeanTensor_eq_fixedStressRead site.demand]
  change integerFeedbackStressRead j₀ _=integerFeedbackStressRead R.normal.stress _
  rw [R.tensor_eq]

/-- The actual original zero-stage intensity, with no regularity
assumption on a previously solved intensity field. -/
theorem OriginalSpatialSiteRoom.initialCoefficient (order : ℕ) (C₀ : ℝ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    let tab := G.table (R.polarization part₀ regular cc inside order)
    let base := fun z : Nₚ.domain=>Nₚ.readGlobalMeanTensor site.demand z.val
    Nonempty (G.Coefficients j ((constructedMeanGrade Aₚ base C₀ tab.operator 0).2)) := by
  intro G tab base
  rw [(constructedMeanGrade_initial Aₚ base C₀ tab.operator).2]
  have eq₀ : (fun z : Nₚ.domain => (Aₚ z).selected 0 C₀ (R.targetExtension z.val)) =
      fitMeanField Aₚ 0 C₀ base := by
    funext z
    rw [R.targetExtension_read part₀ regular cc inside z.property] <;> rfl
  rw [←eq₀]
  exact ⟨R.selectedCoefficient part₀ regular cc inside order 0 C₀ R.targetExtension
    R.targetExtension_smooth j⟩

/-- These two prices come from the physical zero-moment offset and the
Gram inverse acting on every basis vector of the full covector space.
They precede all later observation widths on this particular chart. -/
theorem OriginalSpatialSiteRoom.geometry_prices (order : ℕ)
    {I₀ : Type*} [Fintype I₀] (basis : Basis I₀ ℝ (StrongDual ℝ S₀)) (J : ℕ) :
    ∃ C₀ C₁ : ℝ,0≤C₀ ∧ 0≤C₁ ∧ ∀ v : {s:ℝ // 0<s},(v:ℝ)≤1 →
      ForcingJet J v Nₚ.domain Nₚ.domain (Nₚ.zeroMeanOffset Aₚ) C₀ ∧
      ForcingJet J v Nₚ.domain Nₚ.domain (Nₚ.zeroMeanResponse Aₚ) C₁ :=
  (R.gaussian part₀ regular cc inside order).exists_zeroMean_geometry_prices_of_unit
    (R.polarization part₀ regular cc inside order)
    (fun k=>(R.gaussian_unit_with_prices part₀ regular cc inside order k).choose)
    (R.selectedGeometry part₀ regular cc inside order) basis J

/-- Uniform strict positivity on the compact observation closure for
every original label and all inputs with the stated norm bound. -/
theorem OriginalSpatialSiteRoom.positive_intensity (order : ℕ) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ rate>0,∀ (bound C₀ : ℝ),0≤bound→rate*(1+bound)≤C₀→∀ z:Nₚ.domain,
      ∀ j : Fin R.packet.count,∀ H₁ : StrongDual ℝ S₀,‖H₁‖≤bound →
        0<(Aₚ z).selected 0 C₀ H₁ (G.labels z j).1 (G.labels z j).2 := by
  classical
  intro G
  let geo := R.selectedGeometry part₀ regular cc inside order
  have into (j : Fin R.packet.count) : closure R.active⊆(geo j).domain := fun z hz =>
    R.ground.gateInside (subset_tsupport R.ground.gate ((R.ground.plateau z hz).eq_of_nhds.trans_ne one_ne_zero))
  choose fee positive buy using fun j =>
    (geo j).exists_native_positive_intensity (closure R.active) R.ground.compactCenter (into j)
  let total := 1+∑ j,fee j
  have nn : 0≤∑ j,fee j := Finset.sum_nonneg (fun j _=>(positive j).le)
  refine ⟨total,by dsimp [total]; linarith,?_⟩
  intro bound C₀ hb hc z j H₁ price
  have hj : fee j≤total := (Finset.single_le_sum (fun k _=>(positive k).le) (Finset.mem_univ j)).trans
    (by dsimp only [total]; linarith)
  exact buy j bound C₀ hb ((mul_le_mul_of_nonneg_right hj (by linarith)).trans hc)
    z (subset_closure z.property) rfl H₁ price

/-- The literal table of the fixed two-position Gaussian plan. -/
def OriginalSpatialSiteRoom.table (order : ℕ) : MaterialPrimaryTable Aₚ :=
  (R.gaussian part₀ regular cc inside order).table (R.polarization part₀ regular cc inside order)

theorem OriginalSpatialSiteRoom.supply :
    R.packet.SuppliesOn (site:=site) (i:=idx) R.haar R.compact R.radius R.subset R.signed := by
  intro part reg compact support order D₁ A
  let G := R.gaussian part reg compact support order
  let paid := R.polarization part reg compact support order
  exact ⟨G,paid,rfl,rfl,fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j,
    fun _ _=>⟨rfl,rfl,rfl,rfl⟩,G.table paid,rfl,G.table_native paid⟩

/-- An elected Gaussian source and all of its exact polarizations on one
allocated room. The table is always the one formed from these plans. -/
structure OriginalSpatialSiteRoom.Table (order : ℕ) where
  family : SpatialGaussianFamily (site:=site) (i:=idx) Aₚ (Fin R.packet.count)
  sameFamily : family=R.gaussian part₀ regular cc inside order
  energy : ∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j)
  grade : family.order=order
  sameHaar : family.haar=R.packet.commonHaar
  sameColumn : ∀ z j,((Aₚ z).menu (family.labels z j).1).column (family.labels z j).2=
    (R.packet.menu z.val (R.subset z.property)).column j

theorem OriginalSpatialSiteRoom.has_table (order : ℕ) :
    Nonempty (R.Table part₀ regular cc inside order) := by
  exact ⟨⟨R.gaussian part₀ regular cc inside order,rfl,R.polarization part₀ regular cc inside order,rfl,rfl,
    fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j⟩⟩

/-- On a reached room the complete tensor target has a smooth covector
reading because it agrees with the normal equation on the already chosen
material neighborhood. This proof uses only that local agreement. -/
theorem OriginalSpatialSiteRoom.Table.smooth_difference {order : ℕ}
    (tab : R.Table part₀ regular cc inside order) (C₀ : ℝ) :
    ContDiffOn ℝ ∞ (Nₚ.materialMeanDifference Aₚ (tab.family.table tab.energy) site.demand C₀ 0) Nₚ.domain := by
  let target := Nₚ.readGlobalMeanTensor site.demand
  let field := R.packet.selectedField C₀ target
  let Tₚ := tab.family.table tab.energy
  have original : EqOn target R.normal.forcing Nₚ.domain := by
    intro z hz
    rw [show target z=integerFeedbackStressRead Nₚ.stress (chartTensorField (site.chart idx) site.demand.val z)
      from congrFun (Nₚ.readGlobalMeanTensor_eq_fixedStressRead site.demand) z]
    change integerFeedbackStressRead R.normal.stress (chartTensorField (site.chart idx) site.demand.val z)=_
    rw [R.tensor_eq]
    exact (R.forcing (R.subset hz)).symm
  have regTarget : ContDiffOn ℝ ∞ target Nₚ.domain := (R.normal.forcingSmooth.mono
    (R.subset.trans R.packet.inDomain)).congr (fun _ hz => original hz)
  have regField := R.packet.selectedField_smooth C₀ target R.active Metric.isOpen_ball R.subset R.signed regTarget
  have named := R.packet.spatial_table_selected_field (site:=site) (i:=idx) R.haar R.compact
    R.active Metric.isOpen_ball R.subset part₀ regular cc inside R.signed Tₚ site.demand C₀
  apply (regField.sub regTarget).congr
  intro z hz
  have id₀ : Nₚ.primaryMeanLeadingOnChart Aₚ Tₚ site.demand C₀ z-
      Nₚ.materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=target z := by
    simpa only [NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hz,target] using
      (Nₚ.materialMeanDifference_coefficients Aₚ Tₚ site.demand C₀ ⟨z,hz⟩).1
  change Nₚ.materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=field z-target z
  change _-Nₚ.materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=target z at id₀
  rw [←show Nₚ.primaryMeanLeadingOnChart Aₚ Tₚ site.demand C₀ z=field z from named hz,←id₀]
  abel

theorem OriginalSpatialSiteRoom.table_smooth (order : ℕ) (C₀ : ℝ) :
    ContDiffOn ℝ ∞ (Nₚ.materialMeanDifference Aₚ (R.table part₀ regular cc inside order) site.demand C₀ 0)
      Nₚ.domain := by
  let tab : R.Table part₀ regular cc inside order :=
    { family:=R.gaussian part₀ regular cc inside order,sameFamily:=rfl,
      energy:=R.polarization part₀ regular cc inside order,grade:=rfl,sameHaar:=rfl,
      sameColumn:=fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j }
  exact OriginalSpatialSiteRoom.Table.smooth_difference R part₀ regular cc inside tab C₀

/-- Every target in the actual triangular mean recurrence extends smoothly
on the original ambient space. Each stage's density uses the same buffered
unit polynomial; no stage changes the Gaussian plan or its material domain. -/
theorem OriginalSpatialSiteRoom.recursive_intensities (order : ℕ) (C₀ : ℝ) :
    let G := R.gaussian part₀ regular cc inside order
    let pol := R.polarization part₀ regular cc inside order
    let tab := G.table pol
    let base := fun z:Nₚ.domain => Nₚ.readGlobalMeanTensor site.demand z.val
    let stage := constructedMeanGrade Aₚ base C₀ tab.operator
    ∀ k:ℕ,(∃ target:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ target ∧ ∀ z:Nₚ.domain,target z.val=(stage k).1 z) ∧
      ∃ E:∀ j,G.Coefficients j (stage k).2,∀ j,closure Nₚ.domain⊆interior (E j).compactCenters := by
  classical
  intro G pol tab base stage
  choose unit thick _cylinder _density using fun j => R.gaussian_unit_with_cylinder part₀ regular cc inside order j
  let geo := R.selectedGeometry part₀ regular cc inside order
  have solve (k:ℕ) (target:Model→StrongDual ℝ S₀) (reg:ContDiff ℝ ∞ target)
      (same:∀ z:Nₚ.domain,target z.val=(stage k).1 z) :
      ∃ E:∀ j,G.Coefficients j (stage k).2,∀ j,closure Nₚ.domain⊆interior (E j).compactCenters := by
    have selected (j : Fin R.packet.count) (z : Nₚ.domain) :
        (geo j).extendedSelected k C₀ target z.val =
          (stage k).2 z (G.labels z j).1 (G.labels z j).2 := by
      rw [(geo j).extendedSelected_same k C₀ target z,same z]
      change _=(constructedMeanGrade Aₚ base C₀ tab.operator k).2 z _ _
      rw [constructedMeanGrade_intensity Aₚ base C₀ tab.operator k] <;> rfl
    let E := fun j => (unit j).of_unit (stage k).2 ((geo j).extendedSelected k C₀ target)
      ((geo j).extendedSelected_smooth k C₀ target reg) (selected j)
    exact ⟨E,fun j=>thick j⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k previous =>
    have target : ∃ ext:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ ext ∧
        ∀ z:Nₚ.domain,ext z.val=(stage k).1 z := by
      cases k with
      | zero =>
        refine ⟨R.targetExtension,R.targetExtension_smooth,?_⟩
        intro z
        exact (R.targetExtension_read part₀ regular cc inside z.property).trans
          (congrFun (constructedMeanGrade_initial Aₚ base C₀ tab.operator).1 z).symm
      | succ d₀ =>
        have each (j : Fin (d₀+1)) : ∃ ext:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ ext ∧
            ∀ z:Nₚ.domain,ext z.val=tab.operator (j.val+1) (stage ((d₀+1)-(j.val+1))).2 z := by
          have lt : (d₀+1)-(j.val+1)<d₀+1 := by omega
          obtain ⟨E,buffer⟩ := (previous _ lt).2
          exact buffered_spatial_operator G pol (stage ((d₀+1)-(j.val+1))).2 (j.val+1)
            R.ground.compactCenter E buffer
        choose ext reg read using each
        refine ⟨fun x=> -(∑ j,ext j x),(ContDiff.sum (s:=Finset.univ) (fun j _=>reg j)).neg,?_⟩
        intro z
        rw [show (stage (d₀+1)).1 z=_ from constructedMeanGrade_higher Aₚ base C₀ tab.operator d₀ z]
        exact congrArg Neg.neg (Finset.sum_congr rfl (fun j _=>read j z))
    obtain ⟨extension,smooth,reads⟩ := target
    exact ⟨⟨extension,smooth,reads⟩,solve k extension smooth reads⟩

/-- Prices for all positive degrees of this very table. The forcing and
source site remain fixed, while the observation width can be chosen later.
The price includes the original spatial and angular Haar integrals. -/
theorem OriginalSpatialSiteRoom.positive_grade_price (order : ℕ) (C₀ : ℝ) (k J : ℕ) :
    let tab := R.table part₀ regular cc inside order
    let Δ := Nₚ.materialMeanDifference Aₚ tab site.demand C₀ (k+1)
    ContDiffOn ℝ ∞ Δ Nₚ.domain ∧ ∃ cost ≥ 0, ∀ v:{w:ℝ//0<w},(v:ℝ)≤1 →
      WeightedJetBound J v Nₚ.domain Δ cost := by
  intro tab Δ
  let G := R.gaussian part₀ regular cc inside order
  let pol := R.polarization part₀ regular cc inside order
  let stages := constructedMeanGrade Aₚ (fun z:Nₚ.domain=>Nₚ.readGlobalMeanTensor site.demand z.val)
    C₀ tab.operator
  have rows (q₁ : Fin ((k+1)+1)) (j : Fin R.packet.count) :
      G.Coefficients j (stages ((k+1)-q₁.val)).2 :=
    ((R.recursive_intensities part₀ regular cc inside order C₀ ((k+1)-q₁.val)).2.choose) j
  exact G.exists_positive_difference_price pol site.demand C₀ k rows J

/-- Passing from the original physical map to the divided map rescales
its Hessian by the same scalar as its first derivative. In particular
the two normal spaces are equal at every point of the chart. -/
private theorem mixed_chart_divided_jets :
    let e := site.chart idx
    let F := site.reference ∘ (e.symm:Model→M)
    let B := site.G ∘ (e.symm:Model→M)
    ∀ z∈e.target, firstJetNormal (fderiv ℝ B z)=firstJetNormal (fderiv ℝ F z) ∧
      ∀ u v,fderiv ℝ (fderiv ℝ B) z u v=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z u v := by
  intro e F B
  have atlas : e∈IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) (site.center idx) site.scale
  have smooth : ContDiffOn ℝ ∞ F e.target := fun y hy =>
    (((site.smooth (e.symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hy)).contDiffAt).contDiffWithinAt
  have diff := smooth.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have first : EqOn (fderiv ℝ B) (fun y=>(site.scale:ℝ)⁻¹ • fderiv ℝ F y) e.target := by
    intro y hy
    have hd := ((smooth.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  intro z hz
  have hd := ((diff.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have second : fderiv ℝ (fderiv ℝ B) z=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    ((first.eventuallyEq_of_mem (e.open_target.mem_nhds hz)).fderiv_eq).trans
      (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  refine ⟨?_,fun u v=>congrArg (fun L => (L : Model→L[ℝ] Model→L[ℝ] Target) u v) second⟩
  unfold firstJetNormal
  congr 1
  rw [first hz]
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(site.scale:ℝ)⁻¹ • v,map_smul _ _ _⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(site.scale:ℝ) • v,?_⟩
    change (site.scale:ℝ)⁻¹ • (fderiv ℝ F z) ((site.scale:ℝ) • v)=_
    rw [map_smul,smul_smul,inv_mul_cancel₀ site.scale.property.ne',one_smul]

/-- The divided strain of any actual placed field agrees throughout the observing
chart in both normalizations. -/
theorem mixed_divided_strain_observer (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (field : QuarticMeanField n M) (obs : OpenPartialHomeomorph M Model)
    (atlas : obs∈IsManifold.maximalAtlas IM ∞ M) :
    EqOn (chartTensorField obs (linearStrain (I:=IM) site.slope site.G field.field))
      (chartTensorField obs (linearStrain (I:=IM) site.σ site.reference field.field)) obs.target := by
  let F := site.reference ∘ (obs.symm:Model→M)
  let B := site.G ∘ (obs.symm:Model→M)
  have reg : ContDiffOn ℝ ∞ F obs.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn
  have regB : ContMDiff IM 𝓘(ℝ,Target) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun a:Target=>(site.scale:ℝ)⁻¹ • a) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  intro z hz
  have hd := ((reg.contDiffAt (obs.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have first : fderiv ℝ B z=(site.scale:ℝ)⁻¹ • fderiv ℝ F z :=
    (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change site.slope⁻¹ * chartBilinCoefficient obs (metricCrossTerm (I:=IM) site.G field.field) u v z=
    site.σ⁻¹ * chartBilinCoefficient obs (metricCrossTerm (I:=IM) site.reference field.field) u v z
  rw [metricCrossTerm_chart_eqOn obs atlas site.G field.field regB field.smooth u v hz,
    metricCrossTerm_chart_eqOn obs atlas site.reference field.field site.smooth field.smooth u v hz,first]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
    MixedPhysicalSite.σ,mul_inv_rev] <;> ring

/-- The allocated equation in the normalization used by
`NormalGridMeanMaterial`. Only its two differential certificates need
transport. In particular the stress metric, row and frame are unchanged. -/
def OriginalSpatialSiteRoom.dividedEquation : NormalMeanChart S₀ h site.G (site.chart idx) site.slope where
  domain:=Nₚ.domain
  openDomain:=Nₚ.openDomain
  inside:=Nₚ.inside
  support:=Nₚ.support
  compact:=Nₚ.compact
  buffered:=Nₚ.buffered
  stress:=Nₚ.stress
  metric:=Nₚ.metric
  row:=Nₚ.row
  frame:=Nₚ.frame
  forcing:=Nₚ.forcing
  metricSmooth:=Nₚ.metricSmooth
  rowSmooth:=Nₚ.rowSmooth
  frameSmooth:=Nₚ.frameSmooth
  forcingSmooth:=Nₚ.forcingSmooth
  positive:=Nₚ.positive
  onto:=Nₚ.onto
  vanishes:=Nₚ.vanishes
  normal:=by
    intro z hz b
    change Nₚ.frame z b∈firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart idx).symm:Model→M)) z)
    rw [(mixed_chart_divided_jets (site:=site) (idx:=idx) z (Nₚ.inside hz)).1]
    exact Nₚ.normal z hz b
  shape:=by
    intro z hz u v
    let e := site.chart idx
    let B := site.G ∘ (e.symm:Model→M)
    let F := site.reference ∘ (e.symm:Model→M)
    have jets := mixed_chart_divided_jets (site:=site) (idx:=idx) z (Nₚ.inside hz)
    change Nₚ.row z (Nₚ.stress.symm (symmetricSquareProduct Model u v))=
      site.slope⁻¹ • (Nₚ.frame z).adjoint
        ((firstJetNormal (fderiv ℝ B z)).starProjection (fderiv ℝ (fderiv ℝ B) z u v))
    rw [Nₚ.shape z hz u v,jets.1,jets.2 u v]
    change ((site.scale:ℝ)*site.slope)⁻¹ • _=_
    simp only [map_smul,smul_smul,mul_inv_rev]

local notation "Nd" => R.dividedEquation part₀ regular cc inside

/-- Every menu uses the same angular data and unchanged Gram projection
in the divided chart. Both the chosen multipliers and their integrals
are therefore the original ones. -/
def OriginalSpatialSiteRoom.dividedCover (z : Nd.domain) :
    PhysicalMeanCover Nd z.val z.property R.packet.commonBody where
  count:=(Aₚ z).count
  menu:=fun i=>
    { count:=((Aₚ z).menu i).count,count_pos:=((Aₚ z).menu i).count_pos,
      dim:=((Aₚ z).menu i).dim,coordinates:=((Aₚ z).menu i).coordinates,
      law:=((Aₚ z).menu i).law,mark:=((Aₚ z).menu i).mark,
      integrable:=((Aₚ z).menu i).integrable }
  signed:=(Aₚ z).signed
  mask:=(Aₚ z).mask
  guard:=(Aₚ z).guard
  partition:=(Aₚ z).partition

local notation "Ad" => R.dividedCover part₀ regular cc inside

def OriginalSpatialSiteRoom.dividedGaussian (order:ℕ) :
    SpatialGaussianFamily (site:=site) (i:=idx) Ad (Fin R.packet.count) :=
  let G := R.gaussian part₀ regular cc inside order
  { labels:=G.labels,haar:=G.haar,additiveHaar:=G.additiveHaar,compactAngle:=G.compactAngle,
    weights:=G.weights,weightsContinuous:=G.weightsContinuous,law:=G.law,jacobian:=G.jacobian,
    nonzeroJacobian:=G.nonzeroJacobian,transport:=G.transport,menu:=G.menu,
    measurableDamping:=G.measurableDamping,positiveDamping:=G.positiveDamping,centers:=G.centers,
    offsets:=G.offsets,radius:=G.radius,plan:=G.plan,shrink:=G.shrink,order:=G.order }


/-- The divided-normal equation uses the same source columns as the
purchased joint Haar template. In particular a repeated numerical
column retains its own original label and product-law projection. -/
def OriginalSpatialSiteRoom.divided_template_readings {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order:ℕ) : R.packet.FamilyReadings slots (R.dividedGaussian part₀ regular cc inside order) where
  coordinate z := (R.packet.menu z.val (R.subset z.property)).coordinates
  enumeration _ _ := slots
  label _ _ := rfl
  column z a j := ((R.packet.templateRaw_columns slots z.val (R.subset z.property) a j).1).trans
    (R.packet.common_column R.haar R.compact z.val (R.subset z.property) (slots j)).symm
  read z a := (R.packet.templateRaw_columns slots z.val (R.subset z.property) a a).2.2.1
  mask _ _ := rfl
  guard _ _ := rfl

theorem OriginalSpatialSiteRoom.dividedEnergy (order:ℕ) (j:Fin R.packet.count) :
    let G := R.dividedGaussian part₀ regular cc inside order
    GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j) :=
  let pol := R.polarization part₀ regular cc inside order j
  ⟨pol.active,pol.leading⟩

open GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Evaluate the prepaid mean primitive on the exact divided table and
polarization of this source room. -/
theorem OriginalSpatialSiteRoom.divided_material_price {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order J:ℕ) (v:{t:ℝ // 0<t}) (scalar price:ℝ)
    (paid:R.packet.PhysicalMeanPrice slots site idx J v scalar price) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let pol:=R.dividedEnergy part₀ regular cc inside order
    ForcingJet J v Nd.domain (Nd.domain∩site.obs idx)
      (Nd.materialMeanDifference Ad (G.table pol) site.demand scalar 0) price ∧
    (∀ z:Nd.domain,z.val∈site.obs idx→∀ j:Fin R.packet.count,
      (Ad z).guard (G.labels z j).1=1→0<(Ad z).selected 0 scalar
        (Nd.readGlobalMeanTensor site.demand z.val) (G.labels z j).1 (G.labels z j).2) ∧
    price≤price*site.δ^(-1:ℝ) := by
  intro G pol
  exact paid h Nd rfl R.subset _ R.packet.commonBody Ad G pol
    (R.divided_template_readings part₀ regular cc inside slots order)

open GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
theorem OriginalSpatialSiteRoom.divided_material_price_with_floor {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order J:ℕ) (v:{t:ℝ // 0<t}) (scalar price:ℝ)
    (paid:R.packet.PhysicalMeanPrice slots site idx J v scalar price (keepFloor:=true)) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let pol:=R.dividedEnergy part₀ regular cc inside order
    ForcingJet J v Nd.domain (Nd.domain∩site.obs idx)
      (Nd.materialMeanDifference Ad (G.table pol) site.demand scalar 0) price ∧
    (∀ z:Nd.domain,z.val∈site.obs idx→∀ j:Fin R.packet.count,
      (Ad z).guard (G.labels z j).1=1→1≤(Ad z).selected 0 scalar
        (Nd.readGlobalMeanTensor site.demand z.val) (G.labels z j).1 (G.labels z j).2) ∧
    price≤price*site.δ^(-1:ℝ) := by
  intro G pol
  exact paid h Nd rfl R.subset _ R.packet.commonBody Ad G pol
    (R.divided_template_readings part₀ regular cc inside slots order)

/-- For every intensity and every degree the transformed table reads
the very same operator. This identifies the full triangular recurrence
and the selected stress difference in the normalization used for the
mixed-site block. -/
theorem OriginalSpatialSiteRoom.divided_table_reads (order:ℕ) (C₀:ℝ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    let pol := R.dividedEnergy part₀ regular cc inside order
    let T := G.table pol
    let old := R.table part₀ regular cc inside order
    (∀ z:Nd.domain,∀ k B,(Ad z).selected k C₀ B=(Aₚ z).selected k C₀ B) ∧
    (∀ k (t:MeanIntensityField Ad),T.operator k t=old.operator k t) ∧
    ∀ k,Nd.materialMeanDifference Ad T site.demand C₀ k =
      Nₚ.materialMeanDifference Aₚ old site.demand C₀ k := by
  intro G pol T old
  refine ⟨fun _ _ _=>rfl,fun _ _=>rfl,?_⟩
  intro k
  rfl

/-- The same jointly smooth polynomial mark, signed density, and compact
center buffer certify the coefficient of the divided family. -/
def OriginalSpatialSiteRoom.dividedCoefficient (order:ℕ) (j:Fin R.packet.count)
    (t:MeanIntensityField Aₚ) (E₁:(R.gaussian part₀ regular cc inside order).Coefficients j t) :
    (R.dividedGaussian part₀ regular cc inside order).Coefficients j t where
  buffer:=E₁.buffer
  openBuffer:=E₁.openBuffer
  centers:=E₁.centers
  inside:=E₁.inside
  placed:=E₁.placed
  raw:=E₁.raw
  smooth:=E₁.smooth
  marks:=E₁.marks
  density:=E₁.density
  smoothDensity:=E₁.smoothDensity
  certified:=E₁.certified
  compactCenters:=E₁.compactCenters
  compact:=E₁.compact
  contains:=E₁.contains
  definite:=E₁.definite

theorem OriginalSpatialSiteRoom.divided_stage_coefficients (order:ℕ) (C₀:ℝ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    let pol := R.dividedEnergy part₀ regular cc inside order
    let T := G.table pol
    let target := fun z:Nd.domain=>Nd.readGlobalMeanTensor site.demand z.val
    ∀ k,∃ E₁:∀ j,G.Coefficients j (constructedMeanGrade Ad target C₀ T.operator k).2,
      ∀ j,closure Nd.domain⊆interior (E₁ j).compactCenters := by
  intro G pol T target k
  obtain ⟨E,thick⟩ := (R.recursive_intensities part₀ regular cc inside order C₀ k).2
  exact ⟨fun j=>R.dividedCoefficient part₀ regular cc inside order j _ (E j),thick⟩

/-- In the chart used by the mixed-site estimates, the exact selected
grade-zero density is strictly positive simultaneously on all labels
once the physical target bound has been inserted in the amplitude. -/
theorem OriginalSpatialSiteRoom.divided_positive_price (order:ℕ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    ∃ rate>0,∀ bound C₀:ℝ,0≤bound→rate*(1+bound)≤C₀→∀ z:Nd.domain,
      ∀ j:Fin R.packet.count,∀ H₁:StrongDual ℝ S₀,‖H₁‖≤bound →
        0<(Ad z).selected 0 C₀ H₁ (G.labels z j).1 (G.labels z j).2 :=
  R.positive_intensity part₀ regular cc inside order

end PlacedFiniteMaterialTables


section GlobalReachedGaussianTables

open Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence Convergence.Smoothing
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)}
  {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)

local notation "chartOf" x => site.chart (owner x)
local notation "activeOf" x => (R x).active
local notation "coreOf" x => (R x).center

/-- The finite set of original material points and the one physical
partition used in every later Gaussian table. The Euclidean weights are
the zero extensions from these same charts. -/
structure ReachedGaussianPartition where
  labels : Finset M
  width : M→ℝ
  gap : ℝ
  positiveGap : 0<gap
  buffer : ∀ x,0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x ∩ (chartOf x).target
  gap_le : ∀ x∈labels,gap≤width x/2
  covers : ∀ p:M,∃ x∈labels,p∈(chartOf x).source ∩ (chartOf x) ⁻¹' Metric.ball (coreOf x) (width x/2)
  part : SmoothPartitionOfUnity ↥labels IM M (univ:Set M)
  subordinate : part.IsSubordinate (fun i => (chartOf i.val).source ∩
    (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2))
  sum : ∀ p:M,∑ i,part i p=1
  charts : ∀ i:↥labels,let f₀ := materialChartPart (chartOf i.val) (part i)
    ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧ tsupport f₀⊆activeOf i.val ∧
    EqOn f₀ ((part i:M→ℝ) ∘ ((chartOf i.val).symm:Model→M)) (chartOf i.val).target ∧
    (∀ z,f₀ z∈Icc (0:ℝ) 1) ∧
    (∀ z∈(chartOf i.val).target,∀ k:ℕ,iteratedFDeriv ℝ k f₀ z=
      iteratedFDeriv ℝ k ((part i:M→ℝ) ∘ ((chartOf i.val).symm:Model→M)) z) ∧
    ∀ k:ℕ,tsupport (iteratedFDeriv ℝ k f₀)⊆activeOf i.val
  prices : ∀ J:ℕ,∃ b>0,∀ i:↥labels,∀ k≤J,∀ z:Model,
    ‖iteratedFDeriv ℝ k (materialChartPart (chartOf i.val) (part i)) z‖≤b

  amplitudeBase : SmoothPartitionOfUnity ↥labels IM M (univ:Set M)
  squares : part=materialSquarePartition amplitudeBase

private theorem original_mixed_chart_maximal (i : L) :
    site.chart i∈IsManifold.maximalAtlas IM ∞ M :=
  nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale

/-- Select the finite physical cover using half of each purchased source
radius. Compactness selects labels and does not decrease their radii. -/
theorem exists_reached_gaussian_partition_with_width :
    ∃F₀:ReachedGaussianPartition R,F₀.width=(fun x=>(R x).radius/2) := by
  classical
  let width:=fun x:M=>(R x).radius/2
  have buffer (x:M):0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x ∩ (chartOf x).target:=by
    have hr:0<(R x).radius:=(R x).positive
    refine ⟨half_pos hr,?_⟩
    intro z hz
    have h:z∈activeOf x:=Metric.closedBall_subset_ball (half_lt_self hr) hz
    exact ⟨h,(R x).normal.inside ((R x).packet.inDomain ((R x).subset h))⟩
  let B:=fun x:M=>(chartOf x).source∩(chartOf x) ⁻¹' Metric.ball (coreOf x) (width x/2)
  have bo (x:M):IsOpen (B x):=(chartOf x).continuousOn.isOpen_inter_preimage (chartOf x).open_source Metric.isOpen_ball
  have all:(univ:Set M)⊆⋃x,B x:=by
    intro x _
    have target:(coreOf x)∈(chartOf x).target:=(R x).normal.inside (R x).inside
    refine mem_iUnion.mpr ⟨x,?_,?_⟩
    · simpa only [(R x).material] using (chartOf x).map_target target
    · have same:(chartOf x) x=coreOf x:=
        (congrArg (fun z:M=>(chartOf x) z) (R x).material.symm).trans ((chartOf x).right_inv target)
      change (chartOf x) x∈Metric.ball (coreOf x) (width x/2)
      rw [same]
      exact Metric.mem_ball_self (half_pos (buffer x).1)
  obtain ⟨I,chosen⟩:=isCompact_univ.elim_finite_subcover B bo all
  have cover (z:M):∃x∈I,z∈B x:=mem_iUnion₂.mp (chosen (mem_univ z))
  let rad:=insert 1 (I.image (fun x=>width x/2))
  have present:rad.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  let gap:=rad.min' present
  have pos:0<gap:=by
    have hg:=rad.min'_mem present
    rcases Finset.mem_insert.mp hg with h|h
    · change 0<rad.min' present
      rw [h] <;> exact one_pos
    · obtain ⟨x,_,eq⟩:=Finset.mem_image.mp h
      change 0<rad.min' present
      rw [←eq]
      exact half_pos (buffer x).1
  have floor (x) (hx:x∈I):gap≤width x/2:=
    rad.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  have coverI:(univ:Set M)⊆⋃i:↥I,B i.val:=by
    intro z _
    obtain ⟨x,hx,hit⟩:=cover z
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hit⟩
  obtain ⟨p,sub⟩:=SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ
    (fun i:↥I=>B i.val) (fun i=>bo i.val) coverI
  let q := materialSquarePartition p
  have subq : q.IsSubordinate (fun i:↥I => (chartOf i.val).source ∩
      (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2)) :=
    materialSquarePartition_subordinate p sub
  have collar (i:↥I) : Metric.closedBall (coreOf i.val) (width i.val)⊆
      (chartOf i.val).target ∩ activeOf i.val :=
    fun _ hz => ⟨((buffer i.val).2 hz).2,((buffer i.val).2 hz).1⟩
  obtain ⟨each,_,price⟩ := finite_euclidean_material_partition q (fun i:↥I=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) (fun i=>coreOf i.val)
    (fun i=>width i.val) (fun i=>activeOf i.val) (fun i=>subq i) collar
  refine ⟨⟨I,width,gap,pos,buffer,floor,cover,q,subq,?_,?_,price,p,rfl⟩,rfl⟩
  · intro x
    exact materialSquareAmplitude_sum_sq p x
  · intro i
    obtain ⟨reg,compact,_,support,range,jets,interiorSupport⟩ := each i
    exact ⟨reg,compact,support,materialChartPart_on_target (chartOf i.val) (q i),range,jets,interiorSupport⟩


/-- This number depends on the original finite chart index and dimension.
The reached centers, root width and global Gaussian tables come later. -/
def physicalMaterialOverlap (M₀:Type*) [TopologicalSpace M₀] [ChartedSpace Model M₀]
    [T2Space M₀] [IsManifold IM ∞ M₀] [BoundarylessManifold IM M₀] [CompactSpace M₀]
    (L₀:Type*) [Fintype L₀] : ℕ :=
  (exists_quantitative_material_partition (n:=n) (M:=M₀) (L₀:=L₀)).choose

/-- Certificates for the bumps actually used by the partition of a
reached Gaussian family, in the same chart and at the same center. -/
def ReachedGaussianPartition.PhysicalBumps (E₀:ReachedGaussianPartition R) (w:ℝ) : Prop :=
  ∃ hw:0<w,w≤1 ∧
    let scale:{s:ℝ//0<s}:=⟨w,hw⟩
    let bump:=fun i:↥E₀.labels=>materialPhysicalBump (chartOf i.val) (coreOf i.val) scale
    (∀i:↥E₀.labels,Metric.closedBall (coreOf i.val) (4*w)⊆activeOf i.val∩(chartOf i.val).target) ∧
    (∀p:M,∃i:↥E₀.labels,bump i p=1) ∧
    (∀p:M,(Finset.univ.filter (fun i:↥E₀.labels=>p∈tsupport (bump i))).card≤
      physicalMaterialOverlap (n:=n) M L) ∧
    (∀i:↥E₀.labels,tsupport (E₀.amplitudeBase i:M→ℝ)=tsupport (bump i)) ∧
    ∀i p,materialSquareAmplitude E₀.amplitudeBase i p=bump i p*(Real.sqrt (∑ j,(bump j p)^2))⁻¹

/-- Choose the labels before the Gaussian plans are built. Their amplitudes
are the normalized fixed-profile bumps of the original common flight scale. -/
theorem exists_reached_gaussian_partition_on_flight (w:ℝ) (hw:0<w) (small:w≤1)
    (room:∀x:M,(R x).radius=32*w) :
    ∃E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
      E₀.PhysicalBumps R w := by
  classical
  let scale:{s:ℝ//0<s}:=⟨w,hw⟩
  let width:=fun x:M=>(R x).radius/2
  have centerTarget (x:M):coreOf x∈(chartOf x).target:=(R x).normal.inside (R x).inside
  have full (x:M):0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x∩(chartOf x).target:=by
    have positive:0<(R x).radius:=(R x).positive
    refine ⟨half_pos positive,?_⟩
    intro z hz
    have here:z∈activeOf x:=Metric.closedBall_subset_ball (half_lt_self positive) hz
    exact ⟨here,(R x).normal.inside ((R x).packet.inDomain ((R x).subset here))⟩
  have buf (x:M):Metric.closedBall (coreOf x) (4*w)⊆activeOf x∩(chartOf x).target:=by
    apply (Metric.closedBall_subset_closedBall ?_).trans (full x).2
    dsimp [width]
    rw [room x]
    linarith
  obtain ⟨I,p,cover,sub,support,overlap,chart,actual⟩ :=
    (exists_quantitative_material_partition (n:=n) (M:=M) (L₀:=L)).choose_spec
      site.chart (fun l=>original_mixed_chart_maximal (site:=site) l)
      owner (fun x=>coreOf x) centerTarget (fun x=>(R x).material) scale
      (fun x=>(buf x).trans inter_subset_right)
  have eight (x:M):width x/2=8*w:=by dsimp [width]; rw [room x]; ring
  have covered (x:M):∃y∈I,x∈(chartOf y).source∩(chartOf y) ⁻¹' Metric.ball (coreOf y) (width y/2):=by
    obtain ⟨y,hy,src,near⟩:=cover x
    refine ⟨y,hy,src,?_⟩
    change dist ((chartOf y) x) (coreOf y)<width y/2
    rw [eight]
    change dist ((chartOf y) x) (coreOf y)<2*w at near
    linarith only [near,hw]
  have subp:p.IsSubordinate (fun i:↥I=>(chartOf i.val).source∩
      (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2)):=by
    simpa only [eight] using sub
  let q:=materialSquarePartition p
  have subq:=materialSquarePartition_subordinate p subp
  have collar (i:↥I):Metric.closedBall (coreOf i.val) (width i.val)⊆(chartOf i.val).target∩activeOf i.val:=
    fun _ hz=>⟨((full i.val).2 hz).2,((full i.val).2 hz).1⟩
  obtain ⟨each,_,prices⟩:=finite_euclidean_material_partition q (fun i:↥I=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val))
    (fun i=>coreOf i.val) (fun i=>width i.val) (fun i=>activeOf i.val) (fun i=>subq i) collar
  let E₀:ReachedGaussianPartition R:=
    ⟨I,width,8*w,by positivity,full,(fun x _=>(eight x).ge),covered,q,subq,
      materialSquareAmplitude_sum_sq p,(fun i=>by
        obtain ⟨reg,cc,_,subt,range,jets,supported⟩:=each i
        exact ⟨reg,cc,subt,materialChartPart_on_target (chartOf i.val) (q i),range,jets,supported⟩),
      prices,p,rfl⟩
  refine ⟨E₀,rfl,hw,small,fun i=>buf i.val,?_,overlap,support,actual⟩
  intro x
  obtain ⟨y,hy,src,near⟩:=cover x
  exact ⟨⟨y,hy⟩,materialPhysicalBump_one _ _ scale src near.le⟩

theorem exists_reached_gaussian_partition : Nonempty (ReachedGaussianPartition R) :=
  ⟨(exists_reached_gaussian_partition_with_width R).choose⟩

variable (E₀ : ReachedGaussianPartition R)

/-- This is the physical oscillatory amplitude. On every chart its square
is precisely the mask consumed by the two-position Gaussian table. -/
def ReachedGaussianPartition.amplitude (i : ↥E₀.labels) : M→ℝ :=
  materialSquareAmplitude E₀.amplitudeBase i


/-- The transition and amplitude constants are fixed by the original
unscaled atlas, compact material windows, and requested order. -/
def materialNativeAmplitudePrice {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (J:ℕ) : ℝ :=
  let transitions:=compact_material_native_transition_price base.chart base.smoothChart geometry.window
    (fun j=>(geometry.closed j).isCompact) geometry.inside J
  (quantitative_material_amplitude_observer_prices (n:=n) (M:=M) J
    (physicalMaterialOverlap (n:=n) M L₀) transitions.choose transitions.choose_spec.1).choose

/-- An observer pays only the actual overlap: its material point and
the active bump both lie in the corresponding original compact chart
windows. The fee is independent of scale and of the chosen centers. -/
theorem ReachedGaussianPartition.physical_amplitude_observer (w:ℝ)
    (bumps:E₀.PhysicalBumps R w) (scaleSmall:(site.scale:ℝ)≤1) (J:ℕ) (o:L)
    (Z:Set Model) (observed:Z⊆CenteredGaussianMenu.sourceInterior site o) :
    ∃pos:0<w,∀i:↥E₀.labels,WeightedJetBound J (⟨w,pos⟩:{s:ℝ//0<s}) Z
      ((E₀.amplitude R i) ∘ ((site.chart o).symm:Model→M))
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ J) := by
  obtain ⟨hw,small,inner,covered,overlap,_,amplitude⟩:=bumps
  let scale:{s:ℝ//0<s}:=⟨w,hw⟩
  let shape:=fun i:↥E₀.labels=>materialPhysicalBump (chartOf i.val) (coreOf i.val) scale
  let trans:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside J
  let A:=trans.choose
  have one:1≤A:=trans.choose_spec.1
  let cost:=quantitative_material_amplitude_observer_prices (n:=n) (M:=M) J
    (physicalMaterialOverlap (n:=n) M L) A one
  refine ⟨hw,?_⟩
  apply cost.choose_spec.2 (fun i:↥E₀.labels=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) (fun i=>coreOf i.val)
    scale small (fun i=>(inner i).trans inter_subset_right) covered overlap E₀.amplitudeBase amplitude
    (site.chart o) (original_mixed_chart_maximal (site:=site) o) Z
    (fun z hz=>(interior_subset (observed hz)).1)
  intro i z hz live k positive enough
  let x:=(site.chart o).symm z
  have atObserver:z∈(site.chart o).target ∧ x∈site.window o:=interior_subset (observed hz)
  have inOwner:=materialPhysicalBump_support_read (chartOf i.val) (coreOf i.val) scale
    ((inner i).trans inter_subset_right) live
  have active:(chartOf i.val) x∈activeOf i.val:=(inner i (Metric.mem_closedBall.mpr inOwner.2)).1
  have gain:(chartOf i.val) x∈CenteredGaussianMenu.sourceInterior site (owner i.val):=
    (R i.val).source (subset_closure active)
  have member:(chartOf i.val).symm ((chartOf i.val) x)∈site.window (owner i.val):=(interior_subset gain).2
  rw [(chartOf i.val).left_inv inOwner.1] at member
  exact trans.choose_spec.2 (owner i.val) o (site.center (owner i.val)) (site.center o) site.scale
    scaleSmall k positive enough z atObserver.1 ⟨member,atObserver.2⟩

theorem ReachedGaussianPartition.amplitude_data :
    (∀ i,(ContMDiff IM 𝓘(ℝ,ℝ) ∞ (E₀.amplitude R i)) ∧
      (∀ x,(E₀.amplitude R i x)∈Icc (0:ℝ) 1) ∧
      tsupport (E₀.amplitude R i)=tsupport (E₀.part i : M→ℝ) ∧
      ∀ x,E₀.part i x=(E₀.amplitude R i x)^2) ∧
    (∀ x:M,∑ i,(E₀.amplitude R i x)^2=1) ∧
    let a := fun i : ↥E₀.labels => materialChartPart (chartOf i.val) (E₀.amplitude R i)
    (∀ i,ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧ tsupport (a i)⊆activeOf i.val ∧
      materialChartPart (chartOf i.val) (E₀.part i)=(fun z=>(a i z)^2)) ∧
      ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (a i) z‖≤C := by
  classical
  let p := E₀.amplitudeBase
  have same (i:↥E₀.labels) : tsupport (E₀.part i : M→ℝ)=tsupport (p i : M→ℝ) := by
    rw [E₀.squares]
    exact materialSquarePartition_tsupport p i
  have ownerSupport (i:↥E₀.labels) : tsupport (p i : M→ℝ)⊆(chartOf i.val).source := by
    rw [←same i]
    exact (E₀.subordinate i).trans inter_subset_left
  obtain ⟨each,_,price⟩ := materialSquarePartition_chart p (fun i:↥E₀.labels=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) ownerSupport
  refine ⟨?_,materialSquareAmplitude_sum_sq p,?_,price⟩
  · intro i
    refine ⟨materialSquareAmplitude_contMDiff p i,
      fun x=>⟨materialSquareAmplitude_nonneg p i x,materialSquareAmplitude_le_one p i x⟩,
      (materialSquareAmplitude_tsupport p i).trans (same i).symm,?_⟩
    intro x
    exact congrArg (fun q : SmoothPartitionOfUnity ↥E₀.labels IM M (univ:Set M) => q i x) E₀.squares
  · intro i
    obtain ⟨reg,cc,image,square⟩ := each i
    refine ⟨reg,cc,?_,?_⟩
    · rw [image,←same i]
      rintro _ ⟨x,hx,rfl⟩
      have half := (E₀.subordinate i hx).2
      have full := Metric.mem_closedBall.mpr
        ((Metric.mem_ball.mp half).le.trans (half_le_self (E₀.buffer i.val).1.le))
      exact ((E₀.buffer i.val).2 full).1
    · rw [E₀.squares]
      exact square

abbrev ReachedGaussianPartition.equation (i : ↥E₀.labels) :=
  (R i.val).allocatedNormal (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

abbrev ReachedGaussianPartition.cover (i : ↥E₀.labels) :=
  (R i.val).allocatedCover (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

abbrev ReachedGaussianPartition.gaussian (order : ℕ) (i : ↥E₀.labels) :=
  (R i.val).gaussian (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order

abbrev ReachedGaussianPartition.energy (order : ℕ) (i : ↥E₀.labels) :=
  (R i.val).polarization (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order

abbrev ReachedGaussianPartition.table (order : ℕ) (i : ↥E₀.labels) :=
  (E₀.gaussian R order i).table (E₀.energy R order i)

/-- For each later order the exact physical Gaussian tables, with their
native mother positions, are used both for the finite mean and its placed
correction. One choice of all local fields realizes the target in every
observer and for every observer derivative. -/
theorem ReachedGaussianPartition.place_tables (order : ℕ) (intensity : ℝ) :
    let eqn := E₀.equation R
    let cov := E₀.cover R
    let tab := E₀.table R order
    let Δ := fun i => (eqn i).materialMeanDifference (cov i) (tab i) site.demand intensity 0
    let lead := fun i => (eqn i).primaryMeanLeadingOnChart (cov i) (tab i) site.demand intensity
    let K := fun i : ↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
    (∀ J:ℕ,∃ B≥0,∀ i,∀ k≤J,∀ z∈K i,‖iteratedFDeriv ℝ k (Δ i) z‖≤B) ∧
    ∃ fields : ↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (fields i).field⊆tsupport (E₀.part i)) ∧
      ∀ (j : S≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i : ↥E₀.labels => ((chartOf i.val):M→Model) ∘ (obs.symm:Model→M)
        let loss := fun z => integerFeedbackStressRead j (chartTensorField obs site.demand.val z) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ fields).field) z)
        let paid := fun z => ∑ i,(E₀.part i (obs.symm z)) • ((lead i (back i z)).comp
          (meanObserverStressMap j (eqn i).stress (fderiv ℝ (back i) z)))
        EqOn loss paid obs.target ∧ ∀ k:ℕ,EqOn (iteratedFDerivWithin ℝ k loss obs.target)
          (iteratedFDerivWithin ℝ k paid obs.target) obs.target := by
  classical
  intro eqn cov tab Δ lead K
  have inside (i : ↥E₀.labels) : K i⊆(eqn i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have compact (i : ↥E₀.labels) : IsCompact (K i) := isCompact_closedBall _ _
  have smooth (i : ↥E₀.labels) : ContDiffOn ℝ ∞ (Δ i) (eqn i).domain :=
    (R i.val).table_smooth (materialChartPart (chartOf i.val) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order intensity
  have buffers (i : ↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
    intro p hp
    obtain ⟨src,half⟩ := E₀.subordinate i hp
    exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp half).le.trans
      (half_le_self (E₀.buffer i.val).1.le))⟩
  constructor
  · intro J
    obtain ⟨B,positive,buy⟩ := exists_compact_coefficient_jet_price K compact Δ
      (fun i z hz=>(smooth i).contDiffAt ((eqn i).openDomain.mem_nhds (inside i hz))) 0 J
    exact ⟨B,positive,fun i k hk z hz=>by simpa only [Nat.add_zero] using buy i k hk z hz⟩
  · have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    obtain ⟨fields,support,_,read⟩ := finite_placed_material_table_zero site.reference site.σ site.smooth
      scale site.demand intensity (fun i:↥E₀.labels=>chartOf i.val)
      (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) eqn
      (fun i:↥E₀.labels=>(R i.val).packet.commonBody) cov tab smooth E₀.part K compact inside buffers
    exact ⟨fields,support,read⟩


/-- For each positive grade a single finite normal displacement cancels
the true diagonal of the table in every observing chart. Its weights are
the squares of the already chosen physical amplitudes. The estimates are
bought after the local site is known and hold for every smaller width. -/
theorem ReachedGaussianPartition.place_positive_tables (order : ℕ) (intensity : ℝ) :
    let N := E₀.equation R
    let A := E₀.cover R
    let tab := E₀.table R order
    let delta := fun k i => (N i).materialMeanDifference (A i) (tab i) site.demand intensity (k+1)
    let rows := fun k i => materialPositiveTableRow (N i) (A i) (tab i) site.demand intensity k
    (∀ K J:ℕ,∃ B≥0,∃ cost:Fin (K+1)→↥E₀.labels→ℝ,
      ∀ k i,0≤cost k i ∧ cost k i≤B ∧
        ∀ v:{w:ℝ//0<w},(v:ℝ)≤1→WeightedJetBound J v (N i).domain (delta k.val i) (cost k i)) ∧
    ∃ fields : ℕ→↥E₀.labels→QuarticMeanField n M,
      (∀ k i,tsupport (fields k i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (k:ℕ) (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i : ↥E₀.labels => ((chartOf i.val):M→Model) ∘ (obs.symm:Model→M)
        let complete := fun y => integerFeedbackStressRead j (chartTensorField obs
          (linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (fields k)).field) y) +
          ∑ i,(E₀.amplitude R i (obs.symm y))^2 • ((rows k i (back i y)).comp
            (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        EqOn complete 0 obs.target ∧ ∀ l:ℕ,EqOn (iteratedFDerivWithin ℝ l complete obs.target)
          (iteratedFDerivWithin ℝ l (0:Model→StrongDual ℝ S) obs.target) obs.target := by
  classical
  intro N A tab delta rows
  have buy (J k:ℕ) (i:↥E₀.labels) :
      ContDiffOn ℝ ∞ (delta k i) (N i).domain ∧ ∃ cost≥0,∀ v:{w:ℝ//0<w},(v:ℝ)≤1→
        WeightedJetBound J v (N i).domain (delta k i) cost :=
    (R i.val).positive_grade_price (materialChartPart (chartOf i.val) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order intensity k J
  constructor
  · intro K J
    choose cost nonneg price using fun (k:Fin (K+1)) (i:↥E₀.labels) => (buy J k.val i).2
    let B := ∑ k,∑ i,cost k i
    have line (k:Fin (K+1)) : 0≤∑ i,cost k i := Finset.sum_nonneg (fun i _=>nonneg k i)
    refine ⟨B,Finset.sum_nonneg (fun k _ => line k),cost,?_⟩
    intro k i
    exact ⟨nonneg k i,(Finset.single_le_sum (fun u _=>nonneg k u) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun u _=>line u) (Finset.mem_univ k)),price k i⟩
  · let K (i:↥E₀.labels) := Metric.closedBall (coreOf i.val) (E₀.width i.val)
    have inside (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
    have cover (i:↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
      intro x hx
      obtain ⟨src,half⟩ := E₀.subordinate i hx
      exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp half).le.trans
        (half_le_self (E₀.buffer i.val).1.le))⟩
    have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    choose F support germ observed using fun (k:ℕ) (i:↥E₀.labels) =>
      placed_material_table_succ (N i) (A i) (tab i) site.demand intensity k (buy 0 k i).1
        (K i) (isCompact_closedBall _ _) (inside i) (E₀.part i) (E₀.part i).contMDiff
        (original_mixed_chart_maximal (site:=site) (owner i.val)) (cover i) site.smooth scale
    have amplitude := (E₀.amplitude_data R).1
    refine ⟨F,fun k i=>(support k i).trans (amplitude i).2.2.1.ge,?_⟩
    intro k j obs atlas back complete
    have identity : EqOn complete 0 obs.target := by
      intro y hy
      let linear := fun i : ↥E₀.labels => integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) site.σ site.reference (F k i).field) y)
      let diagonal := fun i : ↥E₀.labels => (E₀.amplitude R i (obs.symm y))^2 •
        (rows k i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y))
      have each (i:↥E₀.labels) : linear i+diagonal i=0 := by
        have read := (observed k i j obs atlas).1 hy
        change linear i+E₀.part i (obs.symm y) • _=0 at read
        rw [(amplitude i).2.2.2] at read
        exact read
      change integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (F k)).field) y)+∑ i,diagonal i=0
      rw [finite_placed_tensor_read site.reference site.σ (F k) j obs y]
      change (∑ i,linear i)+(∑ i,diagonal i)=0
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun i _=>each i)
    exact ⟨identity,fun l=>identity.iteratedFDerivWithin (𝕜:=ℝ) l⟩

/-- The closed ball is an actual compact support certificate for the
divided equation. It contains the smaller ball supporting the squared
material amplitude, and it lies inside the original normal domain. -/
def ReachedGaussianPartition.collarEquation (i : ↥E₀.labels) :
    NormalMeanChart S h site.G (chartOf i.val) site.slope := by
  let D₀ := (R i.val).dividedEquation (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let K := Metric.closedBall (coreOf i.val) (E₀.width i.val)
  have source : tsupport (E₀.part i : M→ℝ)⊆(chartOf i.val).source :=
    (E₀.subordinate i).trans inter_subset_left
  have support : D₀.support⊆K := by
    change tsupport (materialChartPart (chartOf i.val) (E₀.part i))⊆K
    rw [materialChartPart_tsupport (chartOf i.val) (E₀.part i) source]
    rintro _ ⟨p,hp,rfl⟩
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (E₀.subordinate i hp).2).le.trans
      (half_le_self (E₀.buffer i.val).1.le))
  exact {D₀ with support:=K,compact:=isCompact_closedBall _ _,
    buffered:=(E₀.buffer i.val).2.trans inter_subset_left,
    vanishes:=fun z hz off=>D₀.vanishes z hz (fun h=>off (support h))}

/-- One mesh size serves all the original buffered atlas charts on this
reached site. Every occupied grid cell, including its whole closed
material support, is sent by the actual chart transition into a single
purchased normal room. -/
theorem ReachedGaussianPartition.occupied_material_cells :
    ∃ η>0,∀ (o:L→Model) (b:{w:ℝ//0<w}),2*materialGridRadius n b≤η→
      ∀ (i:L) (index:Fin n→ℤ),
        let e := site.chart i
        let B := physicalGridSourceBody site.atlas site.center site.scale o b i index
        B.Nonempty → ∃ j:↥E₀.labels,
          let own := chartOf j.val
          let D₀ := E₀.collarEquation R j
          let back := (own:M→Model) ∘ (e.symm:Model→M)
          B⊆e.target ∩ (e.symm:Model→M) ⁻¹' own.source ∧
          MapsTo back B (Metric.ball (coreOf j.val) (E₀.width j.val/2)) ∧
          MapsTo back B D₀.support ∧ MapsTo back B D₀.domain := by
  classical
  let W (j:↥E₀.labels) := (chartOf j.val).source ∩
    (chartOf j.val) ⁻¹' Metric.ball (coreOf j.val) (E₀.width j.val/2)
  have openW (j:↥E₀.labels) : IsOpen (W j) :=
    (chartOf j.val).continuousOn.isOpen_inter_preimage (chartOf j.val).open_source Metric.isOpen_ball
  let U (i:L) (j:↥E₀.labels) := (site.chart i).target ∩ ((site.chart i).symm:Model→M) ⁻¹' W j
  have openU (i:L) (j:↥E₀.labels) : IsOpen (U i j) :=
    (site.chart i).isOpen_inter_preimage_symm (openW j)
  let K (i:L) := (site.chart i) '' tsupport (site.atlas.part i)
  have compact (i:L) : IsCompact (K i) :=
    (isClosed_tsupport (site.atlas.part i)).isCompact.image_of_continuousOn
      ((site.chart i).continuousOn.mono (site.atlas.subordinate i))
  have cover (i:L) : K i⊆⋃ j:↥E₀.labels,U i j := by
    rintro _ ⟨p,hp,rfl⟩
    let e := site.chart i
    have src : p∈e.source := site.atlas.subordinate i hp
    obtain ⟨j,member,active⟩ := E₀.covers p
    apply mem_iUnion.mpr
    refine ⟨⟨j,member⟩,e.map_source src,?_⟩
    change e.symm (e p)∈W ⟨j,member⟩
    rw [e.left_inv src]
    exact active
  choose δ pos room using fun i:L=>lebesgue_number_lemma_of_metric (compact i) (openU i) (cover i)
  have near : ∀ᶠ η in 𝓝[>] (0:ℝ),∀ i:L,η<δ i :=
    eventually_all.mpr (fun i=>(eventually_lt_nhds (pos i)).filter_mono nhdsWithin_le_nhds)
  have positive : ∀ᶠ η in 𝓝[>] (0:ℝ),0<η := self_mem_nhdsWithin
  obtain ⟨η,etaPos,small⟩ := (positive.and near).exists
  refine ⟨η,etaPos,?_⟩
  intro o b price i index e B occupied
  obtain ⟨anchor,hit⟩ := occupied
  have body : B⊆K i := Set.image_mono (physicalGridMask_tsupport site.atlas site.center site.scale o b i index)
  obtain ⟨j,chosen⟩ := room i anchor (body hit)
  let center := nativeGridCenter (o i) b index
  have ball : B⊆Metric.ball center (materialGridRadius n b) := physicalGridSourceBody_ball site o b i index
  have backCenter : dist center anchor<materialGridRadius n b := by
    rw [dist_comm]
    exact Metric.mem_ball.mp (ball hit)
  have all (z:Model) (hz:z∈B) : z∈U i j := by
    apply chosen
    apply Metric.mem_ball.mpr
    calc
      dist z anchor ≤ dist z center+dist center anchor := dist_triangle _ _ _
      _ < materialGridRadius n b+materialGridRadius n b := add_lt_add (Metric.mem_ball.mp (ball hz)) backCenter
      _ = 2*materialGridRadius n b := (two_mul _).symm
      _ ≤ η := price
      _ < δ i := small i
  refine ⟨j,fun z hz=>⟨(all z hz).1,(all z hz).2.1⟩,fun z hz=>(all z hz).2.2,?_,?_⟩
  · intro z hz
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (all z hz).2.2).le.trans
      (half_le_self (E₀.buffer j.val).1.le))
  · intro z hz
    have closed := Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (all z hz).2.2).le.trans
      (half_le_self (E₀.buffer j.val).1.le))
    exact ((E₀.buffer j.val).2 closed).1


/-- One shared tensor is fitted in every physical room. Higher stages have no
positive broad offset. The placed field and the actual zero-width Gaussian
operator pay the target in every overlap using the one squared partition. -/
theorem ReachedGaussianPartition.place_common_tensor (order grade : ℕ) (C₀ : ℝ)
    (T₀ : SymmetricTensorSection (I:=IM) (M:=M))
    (regular : ∀ i:↥E₀.labels,ContDiffOn ℝ ∞ (chartTensorField (chartOf i.val) T₀.val)
      (E₀.equation R i).domain) :
    let N := E₀.equation R
    let A := E₀.cover R
    let table := E₀.table R order
    let selected := fun i:↥E₀.labels => fitMeanField (A i) grade C₀
      (fun z:(N i).domain => (N i).readGlobalMeanTensor T₀ z.val)
    let leading := fun (i:↥E₀.labels) (z:Model) =>
      if hz:z∈(N i).domain then (table i).operator 0 (selected i) ⟨z,hz⟩ else 0
    ∃ P:↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i:↥E₀.labels => (chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let left := fun y => integerFeedbackStressRead j (chartTensorField obs T₀.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ P).field) y)
        let right := fun y => ∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((leading i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        EqOn left right obs.target ∧ ∀ k:ℕ,EqOn (iteratedFDerivWithin ℝ k left obs.target)
          (iteratedFDerivWithin ℝ k right obs.target) obs.target := by
  classical
  intro N A table selected leading
  let broad := if grade=0 then C₀ else 0
  have equalSelection (i:↥E₀.labels) : selected i =
      fitMeanField (A i) 0 broad (fun z:(N i).domain=>(N i).readGlobalMeanTensor T₀ z.val) := by
    funext z v j
    change (A i z).selected grade C₀ _ v j = (A i z).selected 0 broad _ v j
    by_cases eq:grade=0 <;> simp [PhysicalMeanCover.selected,broad,eq]
  have stage (i:↥E₀.labels) :
      (N i).primaryMeanLeadingOnChart (A i) (table i) T₀ broad = leading i := by
    funext y
    by_cases hy:y∈(N i).domain
    · rw [NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hy]
      dsimp only [leading]
      rw [dif_pos hy,(constructedMeanGrade_initial (A i)
        (fun z:(N i).domain=>(N i).readGlobalMeanTensor T₀ z.val) broad (table i).operator).2,
        equalSelection i]
    · simp only [NormalMeanChart.primaryMeanLeadingOnChart,leading,dif_neg hy]
  have smooth (i:↥E₀.labels) :
      ContDiffOn ℝ ∞ ((N i).materialMeanDifference (A i) (table i) T₀ broad 0) (N i).domain := by
    let p := materialChartPart (chartOf i.val) (E₀.part i)
    let R₁ := R i.val
    have named := R₁.packet.spatial_table_selected_field (site:=site) (i:=owner i.val)
      R₁.haar R₁.compact R₁.active Metric.isOpen_ball R₁.subset p (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 R₁.signed (table i) T₀ broad
    exact (R₁.packet.selected_table_zero_price (N i) (A i) (table i) T₀ broad
      R₁.subset R₁.signed (regular i) named).2.1
  let K := fun i:↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
  have inside (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have buffers (i:↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
    intro x hx
    obtain ⟨src,dist⟩ := E₀.subordinate i hx
    exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp dist).le.trans
      (half_le_self (E₀.buffer i.val).1.le))⟩
  have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  obtain ⟨P,support,_,read⟩ := finite_placed_material_table_zero site.reference site.σ site.smooth scale
    T₀ broad (fun i:↥E₀.labels => chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) N
    (fun i:↥E₀.labels=>(R i.val).packet.commonBody) A table smooth E₀.part K
    (fun i=>isCompact_closedBall _ _) inside buffers
  have amp := (E₀.amplitude_data R).1
  refine ⟨P,fun i=>by simpa only [(amp i).2.2.1] using support i,?_⟩
  intro j obs atlas back left right
  have actual := (read j obs atlas).1
  have equal : EqOn left right obs.target := by
    intro y hy
    apply (actual hy).trans
    apply Finset.sum_congr rfl
    intro i _
    rw [(amp i).2.2.2,stage i]
  exact ⟨equal,fun k=>equal.iteratedFDerivWithin (𝕜:=ℝ) k⟩


/-- A shared material target, together with actual smooth coordinate
representatives of its readings on the already selected rooms. -/
structure ReachedGaussianTarget where
  tensorField : SymmetricTensorSection (I:=IM) (M:=M)
  chartRead : ↥E₀.labels → Model → StrongDual ℝ S
  smooth : ∀ i,ContDiff ℝ ∞ (chartRead i)
  same : ∀ i,EqOn (chartRead i) ((E₀.equation R i).readGlobalMeanTensor tensorField) (activeOf i.val)

/-- Start with the given prescribed tensor of the physical site. -/
def ReachedGaussianPartition.initialTarget : ReachedGaussianTarget R E₀ where
  tensorField := site.demand
  chartRead i := (R i.val).targetExtension
  smooth i := (R i.val).targetExtension_smooth
  same i := (R i.val).targetExtension_read (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

/-- Read the same newly formed global tensor back into every old chart
through its own buffer. Each buffer equals one on that entire room. -/
def ReachedGaussianPartition.readTarget (T:SymmetricTensorSection (I:=IM) (M:=M))
    (reg:∀ (e:OpenPartialHomeomorph M Model),e∈IsManifold.maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target) : ReachedGaussianTarget R E₀ where
  tensorField := T
  chartRead i z := (R i.val).ground.gate z • (E₀.equation R i).readGlobalMeanTensor T z
  smooth i := by
    let R₁ := R i.val
    let N := E₀.equation R i
    have valid : R₁.packet.window⊆(chartOf i.val).target := R₁.packet.inDomain.trans R₁.normal.inside
    have read : ContDiffOn ℝ ∞ (N.readGlobalMeanTensor T) R₁.packet.window := by
      rw [N.readGlobalMeanTensor_eq_fixedStressRead]
      exact (integerFeedbackStressRead N.stress).contDiff.comp_contDiffOn
        ((reg _ (original_mixed_chart_maximal (site:=site) (owner i.val))).mono valid)
    exact ground_cut_extension R₁.packet.window R₁.packet.openWindow _ read
      R₁.ground.gate R₁.ground.smoothGate R₁.ground.gateSupport
  same i z hz := by
    rw [((R i.val).ground.plateau z (subset_closure hz)).eq_of_nhds,one_smul]

variable (H₁:ReachedGaussianTarget R E₀)

private theorem ReachedGaussianTarget.chart_regular (i:↥E₀.labels) :
    ContDiffOn ℝ ∞ (chartTensorField (chartOf i.val) H₁.tensorField.val) (E₀.equation R i).domain := by
  let N := E₀.equation R i
  have smooth := ((covectorChartForm N.stress).contDiff.comp (H₁.smooth i)).contDiffOn
  apply smooth.congr
  intro z hz
  ext u v
  change quarticPacketComponent (chartOf i.val) u v H₁.tensorField.val z=
    covectorChartForm N.stress (H₁.chartRead i z) u v
  rw [covectorChartForm_apply,H₁.same i hz,N.readGlobalMeanTensor_slot]

def ReachedGaussianTarget.intensities (k:ℕ) (C:ℝ) (i:↥E₀.labels) :
    MeanIntensityField (E₀.cover R i) :=
  fitMeanField (E₀.cover R i) k C (fun z=>(E₀.equation R i).readGlobalMeanTensor H₁.tensorField z.val)

def ReachedGaussianTarget.coefficient (order k:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    (E₀.gaussian R order i).Coefficients a (H₁.intensities R E₀ k C i) := by
  let R₁ := R i.val
  let part := materialChartPart (chartOf i.val) (E₀.part i)
  let geo := R₁.selectedGeometry part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a
  let unit := (R₁.gaussian_unit_with_prices part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose
  apply unit.of_unit (H₁.intensities R E₀ k C i) (geo.extendedSelected k C (H₁.chartRead i))
    (geo.extendedSelected_smooth k C (H₁.chartRead i) (H₁.smooth i))
  intro z
  rw [geo.extendedSelected_same k C (H₁.chartRead i) z,H₁.same i z.property]
  rfl

theorem ReachedGaussianTarget.thick (order k:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    closure (E₀.equation R i).domain⊆interior (H₁.coefficient R E₀ order k C i a).compactCenters :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.1

private def ReachedGaussianTarget.nativeExtension (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    Model→StrongDual ℝ S :=
  (buffered_spatial_operator (E₀.gaussian R order i) (E₀.energy R order i)
    (H₁.intensities R E₀ k C i) grade (R i.val).ground.compactCenter
    (H₁.coefficient R E₀ order k C i) (H₁.thick R E₀ order k C i)).choose

private theorem ReachedGaussianTarget.nativeExtension_read (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    ContDiff ℝ ∞ (H₁.nativeExtension R E₀ order k grade C i) ∧
      ∀ z:(E₀.equation R i).domain,H₁.nativeExtension R E₀ order k grade C i z.val =
        (E₀.table R order i).operator grade (H₁.intensities R E₀ k C i) z :=
  (buffered_spatial_operator (E₀.gaussian R order i) (E₀.energy R order i)
    (H₁.intensities R E₀ k C i) grade (R i.val).ground.compactCenter
    (H₁.coefficient R E₀ order k C i) (H₁.thick R E₀ order k C i)).choose_spec

private def ReachedGaussianTarget.localPrimary (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) (z:Model) :
    ChartForm Model :=
  let α := materialChartPart (chartOf i.val) (E₀.amplitude R i)
  α z ^ 2 • covectorChartForm (E₀.equation R i).stress (H₁.nativeExtension R E₀ order k grade C i z) +
    materialSlotForm (materialAmplitudeCorrectionSlots (E₀.gaussian R order i)
      (H₁.coefficient R E₀ order k C i) α grade z)

private theorem ReachedGaussianTarget.localPrimary_symmetric (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z u v:Model) :
    H₁.localPrimary R E₀ order k grade C i z u v=H₁.localPrimary R E₀ order k grade C i z v u := by
  dsimp only [ReachedGaussianTarget.localPrimary]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,covectorChartForm_apply]
  rw [symmetricSquareProduct_comm Model u v,materialSlotForm_symmetric _
    (materialAmplitudeCorrectionSlots_symmetric _ _ _ grade z) u v]

private theorem amplitudeCorrection_zero {Θ L' I : Type*} [Fintype L'] [Fintype I]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ:Set Θ} {site':MixedPhysicalSite (ℕ⊕ℕ) L' n M} {index:L'} {σ':ℝ}
    {F':M→CriticalEmbedding.E (criticalDim n)} {N':NormalMeanChart S h F' (site'.chart index) σ'}
    {A':(z:N'.domain)→PhysicalMeanCover N' z.val z.property Kθ}
    (G:SpatialGaussianFamily (site:=site') (i:=index) A' I) {t:MeanIntensityField A'}
    (c:∀a,G.Coefficients a t) (α:Model→ℝ) (grade:ℕ) (z:Model) (vanish:α=ᶠ[𝓝 z] 0) :
    materialSlotForm (materialAmplitudeCorrectionSlots G c α grade z)=0 := by
  have der : fderiv ℝ α z=0 := by rw [vanish.fderiv_eq (𝕜:=ℝ)]; simp
  have zero (i j:Fin n) : materialAmplitudeCorrectionSlots G c α grade z (i,j)=0 := by
    simp [materialAmplitudeCorrectionSlots,der,vanish.eq_of_nhds]
  simp [materialSlotForm,zero]

private theorem ReachedGaussianTarget.localPrimary_regular (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    ContDiff ℝ ∞ (H₁.localPrimary R E₀ order k grade C i) := by
  let α := materialChartPart (chartOf i.val) (E₀.amplitude R i)
  let G := E₀.gaussian R order i
  let c := H₁.coefficient R E₀ order k C i
  have a := (E₀.amplitude_data R).2.2.1 i
  have reg := (H₁.nativeExtension_read R E₀ order k grade C i).1
  have core := (((a.1.pow 2).smul ((covectorChartForm (E₀.equation R i).stress).contDiff.comp reg)).contDiffOn).add
    (materialAmplitudeCorrection_regular G c α a.1 grade (H₁.thick R E₀ order k C i))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x∈tsupport α
  · exact core.contDiffAt ((E₀.equation R i).openDomain.mem_nhds (a.2.2.1 hx))
  · have openOff := (isClosed_tsupport α).isOpen_compl.mem_nhds hx
    have dead : H₁.localPrimary R E₀ order k grade C i =ᶠ[𝓝 x] 0 := by
      filter_upwards [openOff] with y hy
      have gone : α=ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      change α y^2 • _ + materialSlotForm (materialAmplitudeCorrectionSlots G c α grade y)=0
      rw [amplitudeCorrection_zero G c α grade y gone,gone.eq_of_nhds]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq dead

private theorem ReachedGaussianTarget.localPrimary_off (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z:Model) (hz:z∈(chartOf i.val).target) (off:(chartOf i.val).symm z∉tsupport (E₀.amplitude R i)) :
    H₁.localPrimary R E₀ order k grade C i z=0 := by
  let e := chartOf i.val
  let α := materialChartPart e (E₀.amplitude R i)
  have src : tsupport (E₀.amplitude R i)⊆e.source := by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have non : z∉tsupport α := by
    rw [show tsupport α=e '' tsupport (E₀.amplitude R i) from materialChartPart_tsupport e _ src]
    rintro ⟨x,hx,eq⟩
    have same : e.symm z=x := eq ▸ e.left_inv (src hx)
    exact off (same.symm ▸ hx)
  have gone : α=ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp non
  dsimp only [ReachedGaussianTarget.localPrimary]
  rw [amplitudeCorrection_zero _ _ α grade z gone]
  change α z^2 • _ + 0=0
  rw [gone.eq_of_nhds]
  simp


def materialTensorSum {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) : SymmetricTensorSection (I:=IM) (M:=M) := by
  classical
  refine ⟨fun x => c • ∑ i,(fields i).val x,?_⟩
  intro x
  constructor
  intro u v
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  exact congrArg (c*·) (Finset.sum_congr rfl (fun i _=>(fields i).property x |>.eq u v))

private theorem materialTensorSum_chart {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) (ob:OpenPartialHomeomorph M Model) (y:Model) :
    chartTensorField ob (materialTensorSum c fields).val y = c • ∑ i,chartTensorField ob (fields i).val y := by
  classical
  ext u v
  change (c • ∑ i,(fields i).val (ob.symm y)) (inverseChartTangent ob y u) (inverseChartTangent ob y v) = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,smul_eq_mul]
  all_goals rfl

private theorem materialTensorSum_regular {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) (ob:OpenPartialHomeomorph M Model)
    (smooth:∀ i,ContDiffOn ℝ ∞ (chartTensorField ob (fields i).val) ob.target) :
    ContDiffOn ℝ ∞ (chartTensorField ob (materialTensorSum c fields).val) ob.target := by
  exact ((ContDiffOn.sum (s:=Finset.univ) (fun i _=>smooth i)).const_smul c).congr
    (fun y _=>materialTensorSum_chart c fields ob y)

/-- The complete coefficient, from a prior intensity, is placed with both
of its actual cotangent slots in the owner's chart. -/
def ReachedGaussianTarget.contribution (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  materialPatchTensor (chartOf i.val) (H₁.localPrimary R E₀ order k grade C i)
    (H₁.localPrimary_symmetric R E₀ order k grade C i)

private theorem ReachedGaussianTarget.contribution_regular (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (obs:OpenPartialHomeomorph M Model) (atlas:obs∈IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField obs (H₁.contribution R E₀ order k grade C i).val) obs.target := by
  apply materialPatchTensor_regular (chartOf i.val) (original_mixed_chart_maximal (site:=site) _) _ _
    (H₁.localPrimary_regular R E₀ order k grade C i).contDiffOn (tsupport (E₀.amplitude R i))
    (isClosed_tsupport _) _ (H₁.localPrimary_off R E₀ order k grade C i) obs atlas
  rw [((E₀.amplitude_data R).1 i).2.2.1]
  exact (E₀.subordinate i).trans inter_subset_left

/-- Both native matrix slots see the original Gaussian table coefficient
and the amplitude moment with its third- and fourth-order shifts. -/
theorem ReachedGaussianTarget.contribution_slot (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z:(E₀.equation R i).domain) (a b:Fin n) :
    let e := chartOf i.val
    let u := nativeSlotBasis n a
    let v := nativeSlotBasis n b
    let α := materialChartPart e (E₀.amplitude R i)
    let h₀ := (E₀.table R order i).operator grade (H₁.intensities R E₀ k C i) z
    chartTensorField e (H₁.contribution R E₀ order k grade C i).val z.val u v =
      α z.val^2 * h₀ ((E₀.equation R i).stress.symm (symmetricSquareProduct Model u v)) +
      materialAmplitudeCorrectionSlots (E₀.gaussian R order i)
        (H₁.coefficient R E₀ order k C i) α grade z.val (a,b) := by
  intro e u v α h₀
  have target : z.val∈e.target := (E₀.equation R i).inside z.property
  have e_reg : e∈IsManifold.maximalAtlas IM ∞ M := original_mixed_chart_maximal (site:=site) _
  have chart := materialPatchTensor_observed e e e_reg e_reg
    (H₁.localPrimary R E₀ order k grade C i) (H₁.localPrimary_symmetric R E₀ order k grade C i)
    target (e.map_target target)
  have germ : (e:M→Model) ∘ (e.symm:Model→M) =ᶠ[𝓝 z.val] id :=
    eventuallyEq_of_mem (e.open_target.mem_nhds target) (fun y hy=>e.right_inv hy)
  change chartTensorField e (materialPatchTensor e _ _).val z.val u v=_
  rw [chart,germ.fderiv_eq (𝕜:=ℝ),fderiv_id,e.right_inv target]
  change (α z.val)^2 * covectorChartForm (E₀.equation R i).stress
    (H₁.nativeExtension R E₀ order k grade C i z.val) u v + materialSlotForm _ u v=_
  rw [covectorChartForm_apply,(H₁.nativeExtension_read R E₀ order k grade C i).2 z,materialSlotForm_read]

def ReachedGaussianTarget.totalCoefficient (order k grade:ℕ) (C:ℝ) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  materialTensorSum 1 (H₁.contribution R E₀ order k grade C)

private theorem ReachedGaussianTarget.total_regular (order k grade:ℕ) (C:ℝ)
    (ob:OpenPartialHomeomorph M Model) (atlas:ob∈IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField ob (H₁.totalCoefficient R E₀ order k grade C).val) ob.target :=
  materialTensorSum_regular 1 _ ob (fun i=>H₁.contribution_regular R E₀ order k grade C i ob atlas)

private def materialResidualStep (order:ℕ) (C:ℝ) (k:ℕ)
    (previous:(m:ℕ)→m<k→ReachedGaussianTarget R E₀) : ReachedGaussianTarget R E₀ :=
  if hk:k=0 then E₀.initialTarget R else
    let lower := fun j:Fin k=>k-(j.val+1)
    let prev := fun j:Fin k=>previous (lower j) (by dsimp only [lower]; have := j.isLt; omega)
    let terms := fun j:Fin k=>(prev j).totalCoefficient R E₀ order (lower j) (j.val+1) C
    E₀.readTarget R (materialTensorSum (-1) terms) (fun e atlas=>
      materialTensorSum_regular (-1) terms e (fun j=>(prev j).total_regular R E₀ order (lower j) (j.val+1) C e atlas))

/-- The single global triangular recursion. Every earlier stage contributes
a full intrinsic tensor first. All current rooms read the negative of this
one sum, including its mixed and square-amplitude derivatives. -/
def ReachedGaussianPartition.sharedTargets (order:ℕ) (C:ℝ) (k:ℕ) : ReachedGaussianTarget R E₀ :=
  Nat.strongRecOn k (materialResidualStep R E₀ order C)

theorem ReachedGaussianPartition.sharedTargets_zero (order:ℕ) (C:ℝ) :
    (E₀.sharedTargets R order C 0).tensorField = site.demand := by
  rw [ReachedGaussianPartition.sharedTargets,Nat.strongRecOn_eq]
  simp only [materialResidualStep,dif_pos rfl,ReachedGaussianPartition.initialTarget]

theorem ReachedGaussianPartition.sharedTargets_succ (order k:ℕ) (C:ℝ) :
    let stages := E₀.sharedTargets R order C
    (stages (k+1)).tensorField = materialTensorSum (-1) (fun j:Fin (k+1) =>
      let lower := (k+1)-(j.val+1)
      (stages lower).totalCoefficient R E₀ order lower (j.val+1) C) := by
  intro stages
  change (Nat.strongRecOn (k+1) (materialResidualStep R E₀ order C)).tensorField=_
  rw [Nat.strongRecOn_eq]
  simp only [materialResidualStep,Nat.succ_ne_zero,dif_neg,ReachedGaussianPartition.readTarget] <;> rfl

/-- At every global stage one actual, compactly supported normal field
per old room pays the new tensor, and the power-series density on that
room is exactly the one sent to its later spatial moments. -/
theorem ReachedGaussianPartition.sharedTargets_placed (order k:ℕ) (C:ℝ) :
    let stage := E₀.sharedTargets R order C k
    let lead := fun (i:↥E₀.labels) (z:Model) => if hz:z∈(E₀.equation R i).domain then
      (E₀.table R order i).operator 0 (stage.intensities R E₀ k C i) ⟨z,hz⟩ else 0
    ∃ fields:↥E₀.labels→QuarticMeanField n M,
      (∀ i,tsupport (fields i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back:=fun i:↥E₀.labels=>(chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let lhs:=fun y=>integerFeedbackStressRead j (chartTensorField obs stage.tensorField.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ fields).field) y)
        let rhs:=fun y=>∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((lead i (back i y)).comp (meanObserverStressMap j (E₀.equation R i).stress (fderiv ℝ (back i) y)))
        EqOn lhs rhs obs.target ∧ ∀ m:ℕ,EqOn (iteratedFDerivWithin ℝ m lhs obs.target)
          (iteratedFDerivWithin ℝ m rhs obs.target) obs.target := by
  intro stage lead
  exact E₀.place_common_tensor R order k C stage.tensorField (stage.chart_regular R E₀)


private theorem compact_positive_density (K:Set Model) (compactK:IsCompact K)
    (v:ℕ→Model→ℝ) (reg:∀ k,ContDiff ℝ ∞ (v k))
    (lead:∀x∈K,0<v 0 x) (upper:ℝ) (positive:0<upper) (N:ℕ) :
    ∃ cap>0,cap≤1 ∧ cap≤upper ∧ ∀ d∈Icc (0:ℝ) cap,∀ x∈K,0<∑ k:Fin (N+1),d^k.val*v k.val x := by
  classical
  by_cases present : K.Nonempty
  · obtain ⟨x,hx,lo⟩ := compactK.exists_isMinOn present (reg 0).continuous.continuousOn
    let floor := v 0 x
    have hp : 0<floor := lead x hx
    let tail := fun p:Model=>∑ k:Fin N,|v (k.val+1) p|
    have smoothTail : Continuous tail := continuous_finset_sum _ fun k _=>(reg (k.val+1)).continuous.abs
    obtain ⟨U,hU⟩ := compactK.bddAbove_image smoothTail.continuousOn
    let gain := 1+max U 0
    have gainPos : 0<gain := by dsimp [gain]; positivity
    let cap := min (min 1 upper) (floor/(2*gain))
    have first : 0<min 1 upper := lt_min zero_lt_one positive
    have positiveCap : 0<cap := lt_min first (div_pos hp (by positivity))
    have one : cap≤1 := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨cap,positiveCap,one,(min_le_left _ _).trans (min_le_right _ _),?_⟩
    intro d hd y hy
    have oneD := hd.2.trans one
    have paid : d*(2*gain)≤floor :=
      (le_div_iff₀ (by positivity : 0<2*gain)).mp (hd.2.trans (min_le_right _ _))
    have each (k:Fin N) :
        -(d * |v (k.val+1) y|)≤d^(k.val+1)*v (k.val+1) y := by
      have power : d^k.val ≤ 1 := pow_le_one₀ hd.1 oneD
      have bounded : |d^k.val * v (k.val+1) y| ≤ |v (k.val+1) y| := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hd.1 _)]
        exact (mul_le_mul_of_nonneg_right power (abs_nonneg _)).trans_eq (one_mul _)
      have low := (abs_le.mp bounded).1
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left low hd.1]
    have sumLow : -(d*tail y) ≤ ∑ k:Fin N,d^(k.val+1)*v (k.val+1) y := by
      calc
        -(d*tail y)=∑ k:Fin N,-(d*|v (k.val+1) y|) := by
          dsimp only [tail]
          rw [Finset.mul_sum,Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum (fun k _=>each k)
    have tailBound : tail y≤gain := (hU ⟨y,hy,rfl⟩).trans ((le_max_left _ _).trans (by dsimp [gain]; linarith))
    have leadBound : floor≤v 0 y := lo hy
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
    nlinarith only [sumLow,paid,leadBound,hp,mul_le_mul_of_nonneg_left tailBound hd.1]
  · exact ⟨min 1 upper,lt_min zero_lt_one positive,
      min_le_left _ _,min_le_right _ _,fun _ _ x hx=>False.elim (present ⟨x,hx⟩)⟩


def ReachedGaussianTarget.densityRead (order k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) : Model→ℝ :=
  ((R i.val).selectedGeometry (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedSelected k C (H₁.chartRead i)

theorem ReachedGaussianTarget.densityRead_spec (order k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    let G := E₀.gaussian R order i
    ContDiff ℝ ∞ (H₁.densityRead R E₀ order k C i a) ∧ ∀z:(E₀.equation R i).domain,
      H₁.densityRead R E₀ order k C i a z.val=(H₁.intensities R E₀ k C i z)
        ((G.labels z a).1) ((G.labels z a).2) := by
  intro G
  let geo := (R i.val).selectedGeometry (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a
  refine ⟨geo.extendedSelected_smooth k C _ (H₁.smooth i),?_⟩
  intro z
  change geo.extendedSelected k C (H₁.chartRead i) z.val=_
  rw [geo.extendedSelected_same k C _ z,H₁.same i z.property]
  rfl

/-- Positivity of the zeroth density for the already fixed scalar C
buys a positive width for its full finite intensity history. -/
theorem ReachedGaussianPartition.sharedTargets_positive_of_initial (order : ℕ) (C : ℝ) :
    let N := E₀.equation R
    let G := E₀.gaussian R order
    let K := fun i : ↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
    let stages := E₀.sharedTargets R order C
    (∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (N i).domain), z.val ∈ K i →
      0 < (stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∀ p : ℕ,
      let density := fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (N i).domain) (d : ℝ) =>
        ∑ k : Fin (p+1), d^k.val * (stages k.val).intensities R E₀ k.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃ η > 0, η ≤ 1 ∧ (∀ i a, η ≤ ((G i).plan a).cap) ∧
        ∀ d ∈ Icc (0 : ℝ) η, ∀ i a (z : (N i).domain), z.val ∈ K i → 0 < density i a z d := by
  classical
  intro N G K stages initial p density
  let v := fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (k : ℕ) =>
    (stages k).densityRead R E₀ order k C i a
  have spec (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (k : ℕ) :=
    (stages k).densityRead_spec R E₀ order k C i a
  have lead (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) : ∀ y ∈ K i, 0 < v i a 0 y := by
    intro y hy
    let z : (N i).domain := ⟨y, ((E₀.buffer i.val).2 hy).1⟩
    exact (initial i a z hy).trans_eq ((spec i a 0).2 z).symm
  choose cap hcap one plan good using fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
    compact_positive_density (K i) (isCompact_closedBall _ _) (v i a) (fun k => (spec i a k).1)
      (lead i a) ((G i).plan a).cap ((G i).plan a).positive p
  have all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : ↥E₀.labels, ∀ a : Fin (R i.val).packet.count, δ < cap i a :=
    eventually_all.mpr (fun i => eventually_all.mpr fun a =>
      (eventually_lt_nhds (hcap i a)).filter_mono nhdsWithin_le_nhds)
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,lo⟩ := (pos.and all).exists
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, min_le_left _ _,
    fun i a => (min_le_right _ _).trans ((lo i a).le.trans (plan i a)), ?_⟩
  intro d hd i a z hz
  have below : d ≤ cap i a := hd.2.trans ((min_le_right _ _).trans (lo i a).le)
  apply (good i a d ⟨hd.1,below⟩ z.val hz).trans_eq
  exact Finset.sum_congr rfl fun k _ => congrArg (fun b : ℝ => d^k.val*b) ((spec i a k.val).2 z)

/-- All labels and all rooms use one positive width cap for the density
of the shared tensor recurrence. The broad constant is paid from the
zeroth target and is fixed before the truncation degree. -/
theorem ReachedGaussianPartition.sharedTargets_positive (order:ℕ) :
    let N := E₀.equation R
    let G := E₀.gaussian R order
    let K := fun i:↥E₀.labels=>Metric.closedBall (coreOf i.val) (E₀.width i.val)
    ∃ minimum>0,∀ C:ℝ,minimum≤C→∀ p:ℕ,
      let stages := E₀.sharedTargets R order C
      let density := fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(N i).domain) (d:ℝ) =>
        ∑ k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃ η>0,η≤1 ∧ (∀ i a,η≤((G i).plan a).cap) ∧
        ∀ d∈Icc (0:ℝ) η,∀ i a (z:(N i).domain),z.val∈K i→0<density i a z d := by
  classical
  intro N G K
  have body (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  choose rate positive buy using fun i:↥E₀.labels=> (R i.val).positive_intensity
    (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1 (E₀.charts i).2.1
    (E₀.charts i).2.2.1 order
  have bounded (i:↥E₀.labels) : ∃ B≥0,∀ z∈K i,‖(R i.val).targetExtension z‖≤B := by
    obtain ⟨c,bd⟩ := (isCompact_closedBall (coreOf i.val) (E₀.width i.val)).bddAbove_image
      (R i.val).targetExtension_smooth.continuous.norm.continuousOn
    exact ⟨max c 0,le_max_right _ _,fun z hz=>(bd ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩
  choose B nonnegative limit using bounded
  let need := fun i:↥E₀.labels=>rate i*(1+B i)
  have plus (i:↥E₀.labels) : 0<need i := mul_pos (positive i) (by linarith [nonnegative i])
  let minimum := 1+∑ i,need i
  have zero : 0≤∑ i,need i := Finset.sum_nonneg (fun i _=>(plus i).le)
  have compare (i:↥E₀.labels) : need i≤minimum :=
    (Finset.single_le_sum (fun j _=>(plus j).le) (Finset.mem_univ i)).trans (by dsimp [minimum]; linarith)
  refine ⟨minimum,by dsimp [minimum]; linarith,?_⟩
  intro C enough
  refine E₀.sharedTargets_positive_of_initial R order C ?_
  intro i a point hx
  change 0 < ((E₀.cover R i) point).selected 0 C
    ((N i).readGlobalMeanTensor ((E₀.sharedTargets R order C 0).tensorField) point.val)
      ((G i).labels point a).1 ((G i).labels point a).2
  rw [E₀.sharedTargets_zero R order C, ← (R i.val).targetExtension_read
    (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 point.property]
  exact buy i (B i) C (nonnegative i) ((compare i).trans enough) point a _ (limit i point.val hx)

/-- Reweight the actual masked two-position mother at an occupied center.
The positive square root is constant in the observation variable; every
material derivative of the physical amplitude remains in the kernel. -/
theorem ReachedGaussianPartition.sharedTargets_primaries (order:ℕ) :
    let G := E₀.gaussian R order
    let N := E₀.equation R
    ∃ minimum>0,∀ C:ℝ,minimum≤C→∀ p:ℕ,∃ η>0,∀ d∈Ioc (0:ℝ) η,
      ∀ (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (point:(N i).domain),
        point.val∈Metric.closedBall (coreOf i.val) (E₀.width i.val) →
        let stages := E₀.sharedTargets R order C
        let density := ∑ k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i point
          ((G i).labels point a).1 ((G i).labels point a).2
        let P := (G i).plan a
        let V := P.family d point.val
        let α := E₀.amplitude R i
        let pair := (materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight (fun _=>density)
        0<density ∧
        ∀ θ y u v,let e:=chartOf i.val
          let z:=point.val+d • y
          let m:=((G i).menu a).mark θ (d,point.val)
          let c:=m.chartAmplitude ((G i).menu a).cutoff ((G i).menu a).coordinate
            ((G i).menu a).grade ((G i).menu a).multi true
          z∈e.target →
            pair.realPosition θ (e.symm z)=Real.sqrt density • (α (e.symm z) • V.realPosition θ (e.symm z)) ∧
            pair.imagPosition θ (e.symm z)=Real.sqrt density • (α (e.symm z) • V.imagPosition θ (e.symm z)) ∧
            pair.chartMean e θ z u v = density * spatialAmplitudeKernel m.frequency
              (c false ((G i).radius a d)) (c true ((G i).radius a d)) d y (α (e.symm z))
              (fderiv ℝ (α ∘ (e.symm:Model→M)) z) u v := by
  intro G N
  obtain ⟨minimum,hmin,buy⟩:=E₀.sharedTargets_positive R order
  refine ⟨minimum,hmin,?_⟩
  intro C hc p
  obtain ⟨η,hη,_,plans,good⟩:=buy C hc p
  refine ⟨η,hη,?_⟩
  intro d hd i a point hx stages density P V α pair
  have positive : 0<density:=good d ⟨hd.1.le,hd.2⟩ i a point hx
  refine ⟨positive,?_⟩
  intro θ y u v e z m c hit
  refine ⟨rfl,rfl,?_⟩
  let masked:=materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1
  have weight:=masked.chartMean_reweight (fun _=>density) (fun _=>positive.le) e θ z
  change pair.chartMean e θ z u v=density*_
  rw [weight]
  change density*masked.chartMean e θ z u v=_
  exact congrArg (density*·) (materialAmplitudePrimary_gaussian P α ((E₀.amplitude_data R).1 i).1
    ⟨hd.1,hd.2.trans (plans i a)⟩ (P.tube.centers (subset_closure point.property)) θ y u v hit)

end GlobalReachedGaussianTables

section MovingCenterTaylor

open Endpoint GaussianPrimary CriticalEmbedding.Convergence

private def smoothParameterFunctions : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g}
  zero_mem' := contDiff_const
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun c _ ha => ha.const_smul c

private def parameterDerivation (v : ℝ × ℝ) : Module.End ℝ smoothParameterFunctions where
  toFun f := ⟨fun p => fderiv ℝ f.val p v,
    (f.property.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    change (fderiv ℝ (f.val+g.val) p) v = fderiv ℝ f.val p v + fderiv ℝ g.val p v
    rw [fderiv_add (f.property.differentiable (by simp) p) (g.property.differentiable (by simp) p)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (c • f.val) p v = c • fderiv ℝ f.val p v
    rw [fderiv_const_smul (f.property.differentiable (by simp) p) c]
    rfl

private theorem parameterDerivation_add (v w : ℝ × ℝ) :
    parameterDerivation (v+w) = parameterDerivation v+parameterDerivation w := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  exact map_add (fderiv ℝ f.val p) v w

private theorem parameterDerivation_commute (v w : ℝ × ℝ) :
    Commute (parameterDerivation v) (parameterDerivation w) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  have smooth : ContDiff ℝ ∞ (fderiv ℝ f.val) := f.property.fderiv_right (by simp)
  have second (a b : ℝ × ℝ) :
      fderiv ℝ (fun t => fderiv ℝ f.val t b) p a = fderiv ℝ (fderiv ℝ f.val) p a b := by
    simp only [fderiv_clm_apply (smooth.differentiable (by simp) p)
      (differentiableAt_const (c:=b)),fderiv_fun_const,ContinuousLinearMap.comp_zero,zero_add,
      ContinuousLinearMap.flip_apply]
  change fderiv ℝ (fun t => fderiv ℝ f.val t w) p v =
    fderiv ℝ (fun t => fderiv ℝ f.val t v) p w
  rw [second,second]
  exact (f.property.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private theorem parameterDerivation_line (v : ℝ × ℝ) (f : smoothParameterFunctions)
    (base : ℝ × ℝ) (j : ℕ) (s : ℝ) :
    ((parameterDerivation v ^ j) f).val (base+s • v) =
      iteratedDeriv j (fun t : ℝ => f.val (base+t • v)) s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    let h := ((parameterDerivation v ^ j) f)
    have eq : (fun t : ℝ => h.val (base+t • v)) =
        iteratedDeriv j (fun t : ℝ => f.val (base+t • v)) := funext ih
    rw [pow_succ',Module.End.mul_apply,iteratedDeriv_succ,←eq]
    exact ((h.property.differentiable (by simp) _).deriv_comp_add_smul
      (x:=base) (t:=s) (y:=v)).symm

/-- The moving-center derivative contains every width/center split.
The two differentiations commute on the actual two-parameter function.
Their binomial multiplicities cancel the factorial of the joint order. -/
theorem movingCenterTaylor_coefficient (g : ℝ × ℝ → ℝ) (reg : ContDiff ℝ ∞ g) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => g (d,d)) 0 =
      ∑ j : Fin (k+1), ((k-j.val).factorial:ℝ)⁻¹ *
        iteratedDeriv (k-j.val) (fun t : ℝ =>
          (j.val.factorial:ℝ)⁻¹ * iteratedDeriv j.val (fun s : ℝ => g (s,t)) 0) 0 := by
  classical
  let f : smoothParameterFunctions := ⟨g,reg⟩
  let a : ℝ × ℝ := (1,0)
  let b : ℝ × ℝ := (0,1)
  let A := parameterDerivation a
  let B := parameterDerivation b
  let read : Module.End ℝ smoothParameterFunctions →ₗ[ℝ] ℝ :=
    { toFun := fun U => (U f).val (0,0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have commute : Commute A B := parameterDerivation_commute _ _
  have diag : read ((A+B)^k) = iteratedDeriv k (fun t : ℝ => g (t,t)) 0 := by
    change (((parameterDerivation a+parameterDerivation b)^k) f).val (0,0)=_
    rw [←parameterDerivation_add]
    simpa [a,b,f,Prod.smul_mk] using parameterDerivation_line (a+b) f 0 k 0
  have split (j r : ℕ) :
      read (A^j*B^r) = iteratedDeriv r (fun t : ℝ =>
        iteratedDeriv j (fun s : ℝ => g (s,t)) 0) 0 := by
    rw [(commute.pow_pow j r).eq]
    have width (t : ℝ) : ((A^j) f).val (0,t) = iteratedDeriv j (fun s : ℝ => g (s,t)) 0 := by
      simpa [A,a,f,Prod.smul_mk] using parameterDerivation_line a f (0,t) j 0
    have center := parameterDerivation_line b ((A^j) f) 0 r 0
    change ((B ^ r) ((A ^ j) f)).val (0,0) = _
    simpa [B,b,Prod.smul_mk,width] using center
  have count := congrArg read (commute.add_pow' k)
  rw [map_sum] at count
  simp_rw [map_nsmul, nsmul_eq_mul,split] at count
  rw [Nat.sum_antidiagonal_eq_sum_range_succ] at count
  rw [←diag,count,Finset.mul_sum,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have le : j.val≤k := by omega
  have choice : (k.choose j.val:ℝ)*(j.val.factorial:ℝ)*((k-j.val).factorial:ℝ)=(k.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have fac : (k.factorial:ℝ)⁻¹*(k.choose j.val:ℝ)=
      ((k-j.val).factorial:ℝ)⁻¹*(j.val.factorial:ℝ)⁻¹ := by
    field_simp
    nlinarith only [choice]
  rw [iteratedDeriv_const_mul_field]
  change (k.factorial:ℝ)⁻¹*((k.choose j.val:ℝ)*_) = ((k-j.val).factorial:ℝ)⁻¹*((j.val.factorial:ℝ)⁻¹*_)
  rw [←mul_assoc,fac,mul_assoc]


/-- Reading the signed spatial moment along its defining straight line
uses the original offset twice, in the fixed last slot and in the
direction of the center translation. -/
private theorem signedSpatialMoment_line (h : Model × Model → ℝ) (smooth : ContDiff ℝ ∞ h)
    (r : ℕ) (z y : Model) :
    signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r h (z,y) =
      (r.factorial:ℝ)⁻¹ * iteratedDeriv r (fun t : ℝ => h (z-t•y,y)) 0 := by
  let base : Model × Model := (z,y)
  let v : Model × Model := (-y,0)
  let line := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have translated (t : ℝ) : base+line t=(z-t•y,y) := by
    simp [base,line,v,Prod.smul_mk,sub_eq_add_neg]
  have jets:=material_affine_slice_jet h smooth base line 0 r
  simp only [translated] at jets
  rw [iteratedDeriv_eq_iteratedFDeriv,jets]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,line,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul,zero_smul,sub_zero]
  rfl

/-- At a fixed native offset and an original material parameter, the
Taylor coefficient along the actual moving center is the complete sum
of the material width coefficients and signed center moments. -/
theorem moving_native_coefficient {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : (Z × (ℝ × Model)) × Model → ℝ) (sf : ContDiff ℝ ∞ F)
    (θ : Z) (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => F ((θ,(d,z-d•y)),y)) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (fun p : Model × Model => materialWidthCoefficient j.val F ((θ,p.1),p.2)) (z,y) := by
  let g := fun w : ℝ × ℝ => F ((θ,(w.1,z-w.2•y)),y)
  have smooth : ContDiff ℝ ∞ g := sf.comp (by dsimp; fun_prop)
  rw [movingCenterTaylor_coefficient g smooth k]
  apply Finset.sum_congr rfl
  intro j _
  have sub : ContDiff ℝ ∞ (fun p : Model × Model => materialWidthCoefficient j.val F ((θ,p.1),p.2)) :=
    (materialWidthCoefficient_smooth _ F sf).comp (by fun_prop)
  rw [signedSpatialMoment_line _ sub]
  congr 2
  funext t
  simpa only [smul_eq_mul,g] using
    (materialWidthCoefficient_apply j.val F sf θ (z-t•y) y).symm

/-- This is the coefficient of the physical Gaussian mass or of its
offset derivative, in the same velocity direction used in the mixed
term. The statement applies to each original quadrature angle. -/
theorem positionMassRead_moving_coefficient {Z J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [Fintype J] (A : GrowingPrimaryMenu J (Z × (ℝ × Model)) n)
    (flat : ∀ y:Model, ‖y‖<1 → A.cutoff y=1) (test : Fin n) (dir : Option Model)
    (θ : Z) (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => positionMassRead A dir ((θ,(d,z-d•y)),y)) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (fun p : Model × Model => materialWidthCoefficient j.val (positionMassRead A dir) ((θ,p.1),p.2)) (z,y) :=
  moving_native_coefficient (positionMassRead A dir) (positionMassRead_price A flat test dir 0).1 θ z y k


end MovingCenterTaylor

section OriginalAngularTaylor

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory

variable {Ω θSpace : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
  [MetricSpace θSpace] [MeasurableSpace θSpace] [BorelSpace θSpace] [CompactSpace θSpace]

private theorem compactAngle_deriv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (μ : Measure θSpace) [IsFiniteMeasure μ]
    (key : θSpace → Ω) (ck : Continuous key) (f : Ω × ℝ → B) (sf : ContDiff ℝ ∞ f)
    (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t => ∫ θ, f (key θ,t) ∂μ) x =
      ∫ θ, iteratedDeriv j (fun t : ℝ => f (key θ,t)) x ∂μ := by
  let L := ContinuousLinearMap.inr ℝ Ω ℝ
  have slice (p : Ω) (u : ℝ) (k : ℕ) :
      iteratedFDeriv ℝ k (fun t : ℝ => f (p,t)) u =
        (iteratedFDeriv ℝ k f (p,u)).compContinuousLinearMap (fun _ => L) := by
    have same (t : ℝ) : (p,(0:ℝ))+L t=(p,t) := by simp [L]
    simpa only [same] using material_affine_slice_jet f sf (p,0) L u k
  let obs : NativeMeanObservation θSpace ℝ B j :=
    { domain:=univ
      openDomain:=isOpen_univ
      window:=∅
      compact:=isCompact_empty
      inside:=empty_subset _
      field θ t:=f (key θ,t)
      regular θ:=(sf.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint k _:=by
        let pull := ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k=>L)
        have reg := (sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).continuous
        have c : Continuous (fun w : ℝ × θSpace => (key w.2,w.1)) :=
          (ck.comp continuous_snd).prodMk continuous_fst
        exact (pull.continuous.comp (reg.comp c)).continuousOn.congr (fun t _=>slice _ _ _) }
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j=>ℝ) B (fun _=>1)
  have jet := obs.mean_jet μ j (by omega) (Set.mem_univ x)
  have hi := obs.jet_integrable μ j (by omega) (Set.mem_univ x)
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  change ev (iteratedFDeriv ℝ j (obs.mean μ) x) = ∫ θ,ev (obs.jet j x θ) ∂μ
  rw [jet]
  exact (ev.integral_comp_comm hi).symm

/-- The mixed Taylor formula survives averaging with the original angle
law. All derivatives still act at the actual translated center before
the spatial Gaussian is integrated. -/
theorem angular_moving_native_coefficient (μ : Measure θSpace) [IsFiniteMeasure μ]
    (key : θSpace → Ω) (ck : Continuous key)
    (F : (Ω × (ℝ × Model)) × Model → ℝ) (sf : ContDiff ℝ ∞ F)
    (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k
      (fun d : ℝ => ∫ θ,F ((key θ,(d,z-d•y)),y) ∂μ) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (angularIntegral μ key (materialWidthCoefficient j.val F)) (z,y) := by
  let g := fun w : ℝ × ℝ => angularIntegral μ key F ((w.1,z-w.2•y),y)
  have sd : ContDiff ℝ ∞ g :=
    (angularIntegral_smooth μ key ck F sf).comp (by dsimp; fun_prop)
  change (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ=>g (d,d)) 0=_
  rw [movingCenterTaylor_coefficient g sd k]
  apply Finset.sum_congr rfl
  intro j _
  let V:=materialWidthCoefficient j.val F
  have smooth := angularIntegral_smooth μ key ck V (materialWidthCoefficient_smooth j.val F sf)
  rw [signedSpatialMoment_line _ smooth]
  have field : (fun t : ℝ => (j.val.factorial:ℝ)⁻¹ *
      iteratedDeriv j.val (fun d:ℝ=>g (d,t)) 0) =
      fun t : ℝ => angularIntegral μ key V (z-t•y,y) := by
    funext t
    let a := fun p : Ω × ℝ => F ((p.1,(p.2,z-t•y)),y)
    have ha : ContDiff ℝ ∞ a := sf.comp (by dsimp; fun_prop)
    change (j.val.factorial:ℝ)⁻¹ * iteratedDeriv j.val (fun d:ℝ=>∫ θ,a (key θ,d) ∂μ) 0 =
      ∫ θ,V ((key θ,z-t•y),y) ∂μ
    rw [compactAngle_deriv μ key ck a ha,← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall (fun θ=>by simpa only [V,a,smul_eq_mul] using
      (materialWidthCoefficient_apply j.val F sf (key θ) (z-t•y) y).symm)
  rw [field]

end OriginalAngularTaylor


section OriginalIntegratedTaylor

open Endpoint GaussianPrimary CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing MeasureTheory
open scoped NNReal ENNReal

variable {Ω J : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω} [Fintype J]

private theorem integrated_moving_coefficient (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω × (ℝ × Model)) n)
    (flat : ∀ y:Model,‖y‖<1→A.cutoff y=1) (test:Fin n) (dir:Option Model)
    (k:ℕ) (O:Set Model) (op:IsOpen O)
    (admitted:∀θ:Kθ,∀x∈O,(θ.val,((0:ℝ),x))∈A.parameters) (z:Model) (hz:z∈O) :
    (∫ y:Model,(k.factorial:ℝ)⁻¹ * iteratedDeriv k
      (fun d:ℝ=>∫ θ:Kθ,positionMassRead A dir ((θ.val,(d,z-d•y)),y) ∂μ) 0) =
      ∑ j:Fin (k+1),sampledPositionMoment μ A dir j.val (k-j.val) z := by
  classical
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compactAngle
  let U:=positionMassRead A dir
  have smooth : ContDiff ℝ ∞ U := (positionMassRead_price A flat test dir 0).1
  let term := fun (j:Fin (k+1)) (y:Model) =>
    signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
       (angularIntegral μ ((↑):Kθ→Ω) (materialWidthCoefficient j.val U)) (z,y)
  have existsIntegral (j:Fin (k+1)) : Integrable (term j) := by
    obtain ⟨row⟩ := sampledPositionMoment_rows μ compactAngle A flat test dir j.val
      (k-j.val) O op admitted 0
    exact row.value_integrable hz
  calc
    _ = ∫ y:Model,∑ j:Fin (k+1),term j y := by
      apply integral_congr_ae
      exact .of_forall (fun y=>angular_moving_native_coefficient μ ((↑):Kθ→Ω)
        continuous_subtype_val U smooth z y k)
    _ = ∑ j:Fin (k+1),∫ y:Model,term j y := integral_finsetSum _ (fun j _=>existsIntegral j)
    _ = _ := rfl

variable {L I : Type*} [Fintype L] [Fintype I]
  {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {index:L}
  {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h:ℕ}
  {F:M→CriticalEmbedding.E (criticalDim n)} {σ:ℝ} {N:NormalMeanChart S h F (site.chart index) σ}
  {A:(z:N.domain)→PhysicalMeanCover N z.val z.property Kθ}
  (G:SpatialGaussianFamily (site:=site) (i:=index) A I) {t:MeanIntensityField A}

/-- The original parameter, signed density, and moving center are
retained before averaging. There is no spatial center change in the
outer integration variable. -/
def originalMovingPositionRead (a:I) (c:G.Coefficients a t) (dir:Option Model)
    (θ:Kθ) (d:ℝ) (z y:Model) : ℝ :=
  positionMassRead (originalPositionMenu G a c) dir ((θ.val,(d,z-d•y)),y)

/-- Each term used by the global residual recursion is the integrated
Taylor coefficient of its original angle-averaged position mass or
mixed velocity. The center is translated before differentiation, and
the integral of every summand in the finite expansion exists. -/
theorem nativePositionCoefficient_moving_read (coeff:∀a,G.Coefficients a t) (dir:Option Model)
    (k:ℕ) (test:Fin n) (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters)
    (z:N.domain) :
    nativePositionCoefficient G coeff dir k z.val =
      ∑ a,∫ y:Model,(k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d:ℝ =>
        ∫ θ:Kθ,originalMovingPositionRead G a (coeff a) dir θ d z.val y ∂G.law₀) 0 := by
  classical
  letI := G.law₀_finite
  apply Finset.sum_congr rfl
  intro a _
  apply Eq.symm
  apply integrated_moving_coefficient G.law₀ G.compactAngle (originalPositionMenu G a (coeff a))
    (G.menu a).plateau test dir k (interior (coeff a).compactCenters) isOpen_interior _
    z.val (thick a (subset_closure z.property))
  intro θ u hu
  exact ⟨θ.property,by simp,interior_subset hu⟩

end OriginalIntegratedTaylor

section JointMaterialPrimary

open Endpoint GaussianPrimary CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GlobalEmbedding.Offline IsManifold MeasureTheory

local notation "PhysicalTarget" => CriticalEmbedding.E (criticalDim n)

variable {P Θ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Θ]

/-- The angle is held fixed only in the spatial derivative. Its value
remains a continuous parameter of the entire multilinear derivative. -/
private theorem joint_spatial_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (H : P × X → Y) (O : Set X) (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ H (univ ×ˢ O)) (key : Θ→P) (ck : Continuous key) (k:ℕ) :
    ContinuousOn (fun q:X×Θ=>iteratedFDeriv ℝ k (fun z:X=>H (key q.2,z)) q.1) (O ×ˢ univ) := by
  let U : Set (P×X):=univ ×ˢ O
  have ou : IsOpen U:=isOpen_univ.prod op
  let L:=ContinuousLinearMap.inr ℝ P X
  let pull := ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k=>L)
  have cont : ContinuousOn (iteratedFDeriv ℝ k H) U :=
    (smooth.continuousOn_iteratedFDerivWithin (m:=k) (by simp) ou.uniqueDiffOn).congr
      (fun x hx=>(iteratedFDerivWithin_of_isOpen k ou hx).symm)
  have slice (p:P) (z:X) (hz:z∈O) :
      iteratedFDeriv ℝ k (fun a:X=>H (p,a)) z =
        pull (iteratedFDeriv ℝ k H (p,z)) := by
    let trans:=fun q:P×X=>(p,(0:X))+q
    have tr : ContDiffOn ℝ ∞ trans U := (contDiff_const.add contDiff_id).contDiffOn
    have reg : ContDiffOn ℝ ∞ (H ∘ trans) U := smooth.comp tr (fun q hq=>by simpa [trans,U] using hq)
    have zL : L z ∈ U := by simpa [L,U] using hz
    have eq := L.iteratedFDerivWithin_comp_right reg ou.uniqueDiffOn
      ((ou.preimage L.continuous).uniqueDiffOn) zL (i:=k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k (ou.preimage L.continuous) zL,
      iteratedFDerivWithin_of_isOpen k ou zL] at eq
    have same : (H ∘ trans) ∘ L = (fun a:X=>H (p,a)) := by funext a; simp [trans,L]
    rw [same] at eq
    change _ = (iteratedFDeriv ℝ k H (p,z)).compContinuousLinearMap (fun _=>L)
    rw [eq]
    change (iteratedFDeriv ℝ k (fun q : P×X=>H ((p,(0:X))+q)) (L z)).compContinuousLinearMap _=_
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  have read : Continuous (fun q:X×Θ=>(key q.2,q.1)) := (ck.comp continuous_snd).prodMk continuous_fst
  apply ((pull.continuous.comp_continuousOn (cont.comp read.continuousOn
    (fun q hq=>⟨mem_univ _,hq.1⟩)))).congr
  exact fun q hq=>slice _ _ hq.1

private theorem smooth_masked_chart_position
    (e ob:OpenPartialHomeomorph M Model) (he:e∈maximalAtlas IM ∞ M) (ho:ob∈maximalAtlas IM ∞ M)
    (α:M→ℝ) (hα:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (support:tsupport α⊆e.source)
    (φ:P×Model→PhysicalTarget) (reg:ContDiff ℝ ∞ φ) (b:ℝ) :
    ContDiffOn ℝ ∞ (fun q:P×Model=>b • (α (ob.symm q.2) • φ (q.1,e (ob.symm q.2))))
      (univ ×ˢ ob.target) := by
  intro q hq
  have target := hq.2
  have obs := contMDiffAt_symm_of_mem_maximalAtlas ho target
  by_cases hit:ob.symm q.2∈e.source
  · have a : ContDiffAt ℝ ∞ (fun u:Model=>α (ob.symm u)) q.2 :=
      ((hα (ob.symm q.2)).comp q.2 obs).contDiffAt
    have back : ContDiffAt ℝ ∞ (fun u:Model=>e (ob.symm u)) q.2 :=
      ((contMDiffAt_of_mem_maximalAtlas he hit).comp q.2 obs).contDiffAt
    exact (((a.comp q contDiffAt_snd).smul
      (reg.contDiffAt.comp q (contDiffAt_fst.prodMk (back.comp q contDiffAt_snd)))).const_smul b).contDiffWithinAt
  · have out : ob.symm q.2∉tsupport α := fun h=>hit (support h)
    have near : ∀ᶠ u in 𝓝 q.2,ob.symm u∉tsupport α :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds target)).preimage_mem_nhds
        ((isClosed_tsupport α).isOpen_compl.mem_nhds out)
    have zero : (fun t:P×Model=>b • (α (ob.symm t.2) • φ (t.1,e (ob.symm t.2)))) =ᶠ[𝓝 q] fun _=>0 :=
      (continuousAt_snd.preimage_mem_nhds near).mono fun t ht=>by rw [image_eq_zero_of_notMem_tsupport ht,
        zero_smul,smul_zero]
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

private theorem chartForm_eq_of_slots {F G : ChartForm Model}
    (same:∀i j,F (nativeSlotBasis n i) (nativeSlotBasis n j)=G (nativeSlotBasis n i) (nativeSlotBasis n j)) :
    F=G := by
  have line (i:Fin n) : F (nativeSlotBasis n i)=G (nativeSlotBasis n i) := by
    have h : (F (nativeSlotBasis n i)).toLinearMap=(G (nativeSlotBasis n i)).toLinearMap :=
      (nativeSlotBasis n).ext (fun j=>same i j)
    exact ContinuousLinearMap.ext fun v=>DFunLike.congr_fun h v
  have h : F.toLinearMap=G.toLinearMap := (nativeSlotBasis n).ext line
  exact ContinuousLinearMap.ext fun v=>DFunLike.congr_fun h v

private theorem whole_pair_joint_jets (V : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M Model) (ho : ob∈maximalAtlas IM ∞ M)
    (key : Θ→P) (ck : Continuous key) (u v : P×Model→PhysicalTarget)
    (su : ContDiffOn ℝ ∞ u (univ ×ˢ ob.target)) (sv : ContDiffOn ℝ ∞ v (univ ×ˢ ob.target))
    (realEq : ∀θ z,z∈ob.target→V.realPosition θ (ob.symm z)=u (key θ,z))
    (imagEq : ∀θ z,z∈ob.target→V.imagPosition θ (ob.symm z)=v (key θ,z)) (k:ℕ) :
    ContinuousOn (fun q:Model×Θ=>iteratedFDeriv ℝ k (V.chartMean ob q.2) q.1) (ob.target ×ˢ univ) := by
  let U : Set (P×Model):=univ ×ˢ ob.target
  have ou : IsOpen U:=isOpen_univ.prod ob.open_target
  let dir:=fun (w:P×Model→PhysicalTarget) (i:Fin n) (q:P×Model)=>
    fderiv ℝ w q ((0:P),nativeSlotBasis n i)
  let coeff:=fun (q:P×Model) (ij:Fin n×Fin n)=>(1/2:ℝ)*
    (inner ℝ (dir u ij.1 q) (dir u ij.2 q)+inner ℝ (dir v ij.1 q) (dir v ij.2 q))
  let H:=fun q:P×Model=>materialSlotForm (coeff q)
  have regDir (w:P×Model→PhysicalTarget) (sw:ContDiffOn ℝ ∞ w U) (i:Fin n) :
      ContDiffOn ℝ ∞ (dir w i) U :=
    (sw.fderiv_of_isOpen ou (m:=∞) (by simp)).clm_apply contDiffOn_const
  have reg : ContDiffOn ℝ ∞ H U := by
    unfold H materialSlotForm
    refine ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>?_))
    have real := (regDir u su i).inner ℝ (regDir u su j)
    have imag := (regDir v sv i).inner ℝ (regDir v sv j)
    exact ((real.add imag).const_smul (1/2:ℝ)).smul contDiffOn_const
  have read (θ:Θ) : EqOn (V.chartMean ob θ) (fun z=>H (key θ,z)) ob.target := by
    intro z hz
    have jet (w:P×Model→PhysicalTarget) (sw:ContDiffOn ℝ ∞ w U)
        (f:M→PhysicalTarget) (sf:ContMDiff IM 𝓘(ℝ,PhysicalTarget) ∞ f)
        (same:∀x∈ob.target,f (ob.symm x)=w (key θ,x)) (i:Fin n) :
        weightChartVelocity ob f z (nativeSlotBasis n i) = dir w i (key θ,z) := by
      have near : (f ∘ (ob.symm:Model→M)) =ᶠ[𝓝 z] (fun x=>w (key θ,x)) :=
        (ob.open_target.mem_nhds hz).mono (fun x hx=>same x hx)
      have st : DifferentiableAt ℝ w (key θ,z) := (sw.contDiffAt (ou.mem_nhds ⟨trivial,hz⟩)).differentiableAt (by simp)
      have ins : HasFDerivAt (fun x:Model=>(key θ,x)) (ContinuousLinearMap.inr ℝ P Model) z := hasFDerivAt_prodMk_right _ _
      have deriv := (st.hasFDerivAt.comp z ins).fderiv
      rw [←fderiv_chart_repr_apply f ob ho hz (sf.contMDiffAt.mdifferentiableAt (by simp)),
        near.fderiv_eq (𝕜:=ℝ),deriv]
      rfl
    apply chartForm_eq_of_slots
    intro i j
    change (1/2:ℝ)*(inner ℝ (weightChartVelocity ob (V.realPosition θ) z _) (weightChartVelocity ob (V.realPosition θ) z _) +
      inner ℝ (weightChartVelocity ob (V.imagPosition θ) z _) (weightChartVelocity ob (V.imagPosition θ) z _)) =
      materialSlotForm (coeff (key θ,z)) (nativeSlotBasis n i) (nativeSlotBasis n j)
    rw [materialSlotForm_read,jet _ su _ (V.realSmooth θ) (realEq θ) i,jet _ su _ (V.realSmooth θ) (realEq θ) j,
      jet _ sv _ (V.imagSmooth θ) (imagEq θ) i,jet _ sv _ (V.imagSmooth θ) (imagEq θ) j]
  apply (joint_spatial_derivative H ob.target ob.open_target reg key ck k).congr
  intro q hq
  exact ((read q.2).eventuallyEq_of_mem (ob.open_target.mem_nhds hq.1)).iteratedFDeriv ℝ k |>.eq_of_nhds


private def markedPositionPair {J : Type*} [Fintype J]
    (m : P→PolynomialMark J n (criticalDim n)) (χ:Model→ℝ)
    (coord : Fin n→Model→L[ℝ]ℝ) (grade:J→ℕ) (multi:J→Fin n→ℕ)
    (ρ d:ℝ) (x:Model) (b:Bool) (q:P×Model) : PhysicalTarget :=
  let M₀:=m q.1
  let amp:=M₀.chartAmplitude χ coord grade multi true
  if b then imagPosition M₀.frequency (amp false ρ) (amp true ρ) x d q.2
  else realPosition M₀.frequency (amp false ρ) (amp true ρ) x d q.2

private theorem markedPositionPair_smooth {J : Type*} [Fintype J]
    [FiniteDimensional ℝ P] (m:P→PolynomialMark J n (criticalDim n)) (sm:PolynomialMarkSmooth m)
    (χ:Model→ℝ) (sχ:ContDiff ℝ ∞ χ) (coord:Fin n→Model→L[ℝ]ℝ)
    (grade:J→ℕ) (multi:J→Fin n→ℕ) (ρ d:ℝ) (x:Model) (b:Bool) :
    ContDiff ℝ ∞ (markedPositionPair m χ coord grade multi ρ d x b) := by
  let arg:=fun q:P×Model=>offset x d q.2
  have sa : ContDiff ℝ ∞ arg := (contDiff_snd.sub contDiff_const).const_smul d⁻¹
  let angle:=fun q:P×Model=>phase (m q.1).frequency x q.2 / d^2
  have sc : ContDiff ℝ ∞ angle := ((sm.frequency.comp contDiff_fst).clm_apply
    (contDiff_snd.sub contDiff_const)).div_const _
  let amp := fun (b:Bool) (q:P×Model)=>positionAmplitude
    ((m q.1).chartAmplitude χ coord grade multi true b ρ) x d q.2
  have shp (c:Bool) : ContDiff ℝ ∞ (amp c) := by
    have core := (GaussianPrimary.chartAmplitude_joint m sm χ sχ coord grade multi
      (fun _=>ρ) contDiff_const c).comp (contDiff_fst.prodMk sa)
    exact (((envelope_smooth.comp sa).smul core).const_smul (d^2))
  cases b
  · have eq : markedPositionPair m χ coord grade multi ρ d x false = fun q => Real.cos (angle q) • amp false q - Real.sin (angle q) • amp true q :=
      funext (fun q=>(position_rotation _ _ _ _ _ _).1)
    rw [eq]
    exact ((Real.contDiff_cos.comp sc).smul (shp false)).sub ((Real.contDiff_sin.comp sc).smul (shp true))
  · have eq : markedPositionPair m χ coord grade multi ρ d x true = fun q => Real.sin (angle q) • amp false q + Real.cos (angle q) • amp true q :=
      funext (fun q=>(position_rotation _ _ _ _ _ _).2)
    rw [eq]
    exact ((Real.contDiff_sin.comp sc).smul (shp false)).add ((Real.contDiff_cos.comp sc).smul (shp true))

/-- Both actual indicator positions of a placed packet admit joint
spatial jets on every observer, including the chart boundary. On the
complement of the original amplitude support the two positions vanish
in one neighborhood simultaneously for all angles. -/
theorem gaussian_amplitude_observer_jets {L:Type*} [Fintype L] {P:Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {Kθ:Set P}
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {a:L} {G:CenteredGaussianMenu Kθ n}
    {K W:Set Model} {ρ:ℝ→ℝ} (plan:GaussianSourcePlan G site a K W ρ)
    {d:ℝ} (hd:d∈Ioc 0 plan.cap) {x:Model} (hx:x∈plan.tube.centerWindow)
    (mark:P→PolynomialMark (Fin G.size) n (criticalDim n)) (sm:PolynomialMarkSmooth mark)
    (atMark:∀θ:Kθ,mark θ.val=G.mark θ (d,x))
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (supp:tsupport α⊆(site.chart a).source)
    (density:ℝ) (ob:OpenPartialHomeomorph M Model) (ho:ob∈maximalAtlas IM ∞ M) (k:ℕ) :
    let pair:=(materialAmplitudePrimary (plan.family d x) α reg).reweight (fun _=>density)
    ContinuousOn (fun q:Model×Kθ=>iteratedFDeriv ℝ k (pair.chartMean ob q.2) q.1)
      (ob.target ×ˢ univ) := by
  intro pair
  let e:=site.chart a
  have he : e∈maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  let φ:=markedPositionPair mark G.cutoff G.coordinate G.grade G.multi (ρ d) d x
  let h:=fun (b:Bool) (q:P×Model)=>Real.sqrt density • (α (ob.symm q.2) • φ b (q.1,e (ob.symm q.2)))
  have smooth (b:Bool) : ContDiffOn ℝ ∞ (h b) (univ ×ˢ ob.target) :=
    smooth_masked_chart_position e ob he ho α reg supp _ (markedPositionPair_smooth mark sm _ G.regularCutoff
      _ _ _ _ _ _ b) _
  apply whole_pair_joint_jets pair ob ho ((↑):Kθ→P) continuous_subtype_val
    (h false) (h true) (smooth false) (smooth true) _ _ k
  · intro θ z hz
    by_cases hit:ob.symm z∈e.source
    · obtain ⟨rr,_⟩ := plan.family_chart_germs hd hx θ (e.map_source hit)
      have same := rr.eq_of_nhds
      simp only [Function.comp_apply,e.left_inv hit] at same
      change Real.sqrt density • (α (ob.symm z) • (plan.family d x).realPosition θ (ob.symm z)) = _
      dsimp only [h,φ,markedPositionPair,Bool.false_eq_true,if_false]
      rw [atMark θ,same]
    · have zero:=image_eq_zero_of_notMem_tsupport (fun hα=>hit (supp hα))
      change Real.sqrt density • (α (ob.symm z) • _) = Real.sqrt density • (α (ob.symm z) • _)
      rw [zero,zero_smul,zero_smul]
  · intro θ z hz
    by_cases hit:ob.symm z∈e.source
    · obtain ⟨_,ii⟩ := plan.family_chart_germs hd hx θ (e.map_source hit)
      have same := ii.eq_of_nhds
      simp only [Function.comp_apply,e.left_inv hit] at same
      change Real.sqrt density • (α (ob.symm z) • (plan.family d x).imagPosition θ (ob.symm z)) = _
      dsimp only [h,φ,markedPositionPair,if_true]
      rw [atMark θ,same]
    · have zero:=image_eq_zero_of_notMem_tsupport (fun hα=>hit (supp hα))
      change Real.sqrt density • (α (ob.symm z) • _) = Real.sqrt density • (α (ob.symm z) • _)
      rw [zero,zero_smul,zero_smul]


private def finiteRoomObservations {T : Type*} [TopologicalSpace T] {jCount labelCount:ℕ}
    (P₀:Fin labelCount→GlobalSamplingPrimary T n M) (obs:Fin jCount→OpenPartialHomeomorph M Model)
    (atlas:∀j,obs j∈maximalAtlas IM ∞ M) (windows:Fin jCount→Set Model)
    (comp:∀j,IsCompact (windows j)) (inside:∀j,windows j⊆(obs j).target) (m:ℕ)
    (paid:∀u j k,ContinuousOn (fun q:Model×T=>iteratedFDeriv ℝ k ((P₀ u).chartMean (obs j) q.2) q.1)
      ((obs j).target ×ˢ univ)) : GlobalPrimaryObservations (Fin labelCount) (Fin jCount) T n M m where
  primary:=P₀
  chart:=obs
  maximal:=atlas
  window:=windows
  compact:=comp
  inside:=inside
  jets:=fun u j k _=>paid u j k
  joint:=by
    intro j k _ q hq
    have z : q.1.2∈(obs j).target := inside j hq.1.2
    have get : Continuous (fun t:(Fin labelCount × Model) × T => (t.1.2,t.2)) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    have localReg := ((paid q.1.1 j k).continuousAt
      (((obs j).open_target.prod isOpen_univ).mem_nhds ⟨z,trivial⟩)).comp q get.continuousAt
    have same : ∀ᶠ t : (Fin labelCount × Model) × T in 𝓝 q, t.1.1=q.1.1 :=
      ((continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
        ((isOpen_discrete ({q.1.1}:Set (Fin labelCount))).mem_nhds rfl))
    exact (localReg.congr_of_eventuallyEq (same.mono (fun t eq=>by rw [eq]))).continuousWithinAt

private theorem centerWidthBuffer {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) (U:Set (ℝ×X)) (op:IsOpen U)
    (atZero:∀x∈K,((0:ℝ),x)∈U) : ∃v>0,∀d∈Icc (0:ℝ) v,∀x∈K,(d,x)∈U := by
  have prod : ({(0:ℝ)}:Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨d,x⟩ ⟨hd,hx⟩
    obtain rfl : d=0 := hd
    exact atZero x hx
  obtain ⟨A,B,hA,_,center,allX,sub⟩ := generalized_tube_lemma isCompact_singleton hK op prod
  have zero : (0:ℝ)∈A:=center (mem_singleton 0)
  obtain ⟨v,pos,small⟩:=Metric.mem_nhds_iff.mp (hA.mem_nhds zero)
  refine ⟨v/2,half_pos pos,?_⟩
  intro d hd x hx
  apply sub
  refine ⟨small ?_,allX hx⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hd.1]
  linarith [hd.2]


end JointMaterialPrimary

section ElectedAngularObservations

open Endpoint GaussianPrimary MeasureTheory Metric IsManifold
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)}
  {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

local notation "coreOf" x => (R x).center

/-- The scale is bought for all original occupied collars before the
mesh is specified. On every subsequently selected finite list of
centers and labels, the actual globally placed two-position family is
a simultaneous observation of all its spatial jets in any finite
list of maximal charts. Its positive density is the truncation of the
single global recursion, with the original angular coordinates. -/
theorem ReachedGaussianPartition.sharedTargets_observations (order:ℕ) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    ∃minimum>0,∀C:ℝ,minimum≤C→∀p:ℕ,
      let stages:=E₀.sharedTargets R order C
      let K:=fun i:↥E₀.labels=>Metric.closedBall (coreOf i.val) (E₀.width i.val)
      let value:=fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(N i).domain) (d:ℝ)=>
        ∑ j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀ j.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃η>0,∀d∈Ioc (0:ℝ) η,∀(i:↥E₀.labels) (m points observers:ℕ)
        (slot:Fin points→Fin (R i.val).packet.count) (x:Fin points→(N i).domain),
        (∀l,(x l).val∈K i) →
        ∀ (ob:Fin observers→OpenPartialHomeomorph M Model) (_:∀b,ob b∈maximalAtlas IM ∞ M)
          (W:Fin observers→Set Model) (_:∀b,IsCompact (W b)) (_:∀b,W b⊆(ob b).target),
        (∀l,0<value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ)) ∧
        ∃A:GlobalPrimaryObservations (Fin points) (Fin observers) (R i.val).packet.commonBody n M m,
          A.primary=(fun l=>(materialAmplitudePrimary (((G i).plan (slot l)).family d (x l).val)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1).reweight
              (fun _=>value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ))) ∧ A.chart=ob ∧ A.window=W ∧
          ∀vmax ε:ℝ,0≤vmax→0<ε→∃Q:OriginalAngularAtoms (G i).law₀,
            (∀j,0<Real.sqrt (Q.weight j)) ∧ (∑j,(Real.sqrt (Q.weight j))^2=(G i).law₀.real univ) ∧
            (∀l b,∀z∈W b,∀k≤m,∀v,0≤v→v≤vmax→
              v^k*‖iteratedFDeriv ℝ k (Q.diagonal (A.primary l) (ob b)-A.continuum (G i).law₀ l b) z‖ < ε) ∧
            ∀l (wave:Fin Q.count→ℝ) (carrier:WeightCarrierTable (Q.weightField (A.primary l) wave)),
              ∀ b z u w,(∑j:Fin (Q.weightField (A.primary l) wave).count,
                fourierHermitianPair (weightFourierVelocity (Q.weightField (A.primary l) wave) carrier.phase
                  (ob b) (some j) z u) (weightFourierVelocity (Q.weightField (A.primary l) wave) carrier.phase
                  (ob b) (some j) z w))=Q.diagonal (A.primary l) (ob b) z u w := by
  classical
  intro N G
  obtain ⟨minimum,hmin,paid⟩:=E₀.sharedTargets_positive R order
  refine ⟨minimum,hmin,?_⟩
  intro C enough p stages K value
  obtain ⟨v,hv,_,plans,positive⟩:=paid C enough p
  let cert:=fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>(stages 0).coefficient R E₀ order 0 C i a
  have housed (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  choose cap hp covers using fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>
    centerWidthBuffer (isCompact_closedBall (coreOf i.val) (E₀.width i.val))
      (cert i a).buffer (cert i a).openBuffer (fun x hx=>(cert i a).centers x (housed i hx))
  have small : ∀ᶠ b in 𝓝[>] (0:ℝ),∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,b<cap i a :=
    eventually_all.mpr (fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (hp i a)).filter_mono nhdsWithin_le_nhds)
  have pos : ∀ᶠ b in 𝓝[>] (0:ℝ),0<b := self_mem_nhdsWithin
  obtain ⟨v',hv',all⟩:=(pos.and small).exists
  refine ⟨min v v',lt_min hv hv',?_⟩
  intro d hd i m points observers slot x hits ob atlas W compact inside
  have below : d≤v:=hd.2.trans (min_le_left _ _)
  refine ⟨fun l=>mul_pos (positive d ⟨hd.1.le,below⟩ i (slot l) (x l) (hits l))
    ((R i.val).packet.density_strict (R i.val).haar (R i.val).compact (slot l)),?_⟩
  let prim:=fun l:Fin points=>(materialAmplitudePrimary (((G i).plan (slot l)).family d (x l).val)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1).reweight (fun _=>value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ))
  have jets (l:Fin points) (b:Fin observers) (k:ℕ) :
      ContinuousOn (fun q:Model×(R i.val).packet.commonBody=>iteratedFDeriv ℝ k ((prim l).chartMean (ob b) q.2) q.1)
        ((ob b).target ×ˢ univ) := by
    let a:=slot l
    let E₁:=cert i a
    have inBuf : (d,(x l).val)∈E₁.buffer :=
      covers i a d ⟨hd.1.le,hd.2.trans ((min_le_right _ _).trans (all i a).le)⟩ _ (hits l)
    let Q:=fun θ=>E₁.raw (θ,(d,(x l).val))
    have sr : PolynomialMarkSmooth Q := by
      let φ:=fun θ : ((j:Fin (R i.val).packet.count)→NativeMarkSource 96 ((R i.val).packet.arity j))=> (θ,(d,(x l).val))
      have sf : ContDiff ℝ ∞ φ:=contDiff_id.prodMk contDiff_const
      exact ⟨E₁.smooth.width.comp sf,E₁.smooth.weight.comp sf,E₁.smooth.frequency.comp sf,
        E₁.smooth.damping.comp sf,E₁.smooth.chirp.comp sf,
        fun u=>(E₁.smooth.realCoeff u).comp sf,fun u=>(E₁.smooth.imagCoeff u).comp sf⟩
    have footprint : tsupport (E₀.amplitude R i)⊆(site.chart (owner i.val)).source := by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    exact gaussian_amplitude_observer_jets ((G i).plan a) ⟨hd.1,below.trans (plans i a)⟩ (E₁.placed _ inBuf)
      Q sr (E₁.marks _ inBuf) (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 footprint
      (value i a (x l) d * ((R i.val).packet.density a:ℝ)) (ob b) (atlas b) k
  let V:=finiteRoomObservations prim ob atlas W compact inside m jets
  letI : CompactSpace (R i.val).packet.commonBody := isCompact_iff_compactSpace.mp (G i).compactAngle
  letI := (G i).law₀_finite
  exact ⟨V,rfl,rfl,rfl,fun vmax ε hmax he=>exists_positive_global_primary_weight V (G i).law₀ vmax ε hmax he⟩

end ElectedAngularObservations

section PositiveMaterialWidth

open Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- The original signed density and mark agree with their certified
material values on a whole positive-width collar. The same collar
retains half the original quadratic damping floor at every angle. -/
theorem positive_original_material_tube (a : I) (E₁ : G.Coefficients a t)
    (K : Set Model) (compact : IsCompact K) (inside : K ⊆ N.domain) :
    ∃ cap > 0, cap ≤ 1 ∧
      (∀ d, |d| ≤ cap → ∀ z ∈ K, (d,z) ∈ E₁.buffer) ∧
      ∀ θ ∈ Kθ, ∀ d, |d| ≤ cap → ∀ z ∈ K, ∀ y : Model,
        (E₁.floor.choose/2)*‖y‖^2 ≤ (E₁.raw (θ,(d,z))).damping y y := by
  let c := E₁.floor.choose
  have hc : 0 < c := E₁.floor.choose_spec.1
  let shift := fun q : ℝ × (Ω × Model) =>
    (E₁.raw (q.2.1,(q.1,q.2.2))).damping - (E₁.raw (q.2.1,(0,q.2.2))).damping
  have cont : Continuous shift := by
    apply Continuous.sub
    · exact E₁.smooth.damping.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    · exact E₁.smooth.damping.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨u,hu,V,_,all,near⟩ := exists_material_track_tube (Kθ ×ˢ K)
    (G.compactAngle.prod compact) (Iio (c/2)) isOpen_Iio
    (fun q=>‖shift q‖) (fun _ _=>cont.norm.continuousAt) (by
      rintro ⟨θ,z⟩ _
      change ‖(E₁.raw (θ,(0,z))).damping - (E₁.raw (θ,(0,z))).damping‖ < c/2
      simpa using half_pos hc)
  obtain ⟨v,hv,W,_,contains,buffer⟩ := exists_material_width_tube K compact E₁.buffer E₁.openBuffer
    (fun z hz=>E₁.centers z (inside hz))
  let cap := min 1 (min u v)
  have underU : cap≤u := (min_le_right _ _).trans (min_le_left _ _)
  have underV : cap≤v := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cap,lt_min one_pos (lt_min hu hv),min_le_left _ _,
    fun d hd z hz=>buffer d (hd.trans underV) z (contains hz),?_⟩
  intro θ hθ d hd z hz y
  let T := shift (d,(θ,z))
  have normT : ‖T‖ ≤ c/2 := (near d (hd.trans underU) (θ,z) (all ⟨hθ,hz⟩)).le
  have lower := E₁.floor.choose_spec.2 (θ,((0:ℝ),z)) ⟨hθ,rfl,E₁.contains (inside hz)⟩ y
  have err : ‖T y y‖ ≤ (c/2)*‖y‖^2 := calc
    ‖T y y‖ ≤ ‖T y‖*‖y‖ := (T y).le_opNorm y
    _ ≤ (‖T‖*‖y‖)*‖y‖ := mul_le_mul_of_nonneg_right (T.le_opNorm y) (norm_nonneg _)
    _ ≤ (c/2*‖y‖)*‖y‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right normT (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
  have value : T y y = (E₁.raw (θ,(d,z))).damping y y - (E₁.raw (θ,(0,z))).damping y y := rfl
  have e := (neg_le_abs (T y y)).trans (show |T y y| ≤ (c/2)*‖y‖^2 by exact err)
  rw [value] at e
  change c*‖y‖^2≤_ at lower
  change (c/2)*‖y‖^2≤_
  linarith

/-- One tag reads either a full two-slot Hermitian mean or one of the
two position terms in the derivative of the actual material amplitude. -/
def translatedPacketSlot {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (menu : GrowingPrimaryMenu J P n)
    (slot : (Model × Model) ⊕ Option Model) : P × Model → ℝ :=
  match slot with
  | .inl uv => menu.fullSlot uv.1 uv.2
  | .inr v => positionMassRead menu v

/-- Price the actual derivatives on any prescribed compact width
interval having the indicated physical damping floor. The width is
an input and is independent of the derivative and Taylor orders. -/
theorem original_slot_price_at_width_of_floor (a:I) (E₁:G.Coefficients a t) (K:Set Model) (compact:IsCompact K)
    (cap rate:ℝ) (ratePos:0<rate) (coercive:∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (order:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j read ((θ,(d,z)),y)‖≤B*Real.exp (-(rate/4)*‖y‖^2) := by
  let U := Kθ ×ˢ (Icc (-cap) cap ×ˢ K)
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity U
    (G.compactAngle.prod (isCompact_Icc.prod compact)) (rate/2)
    (half_pos ratePos) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact coercive θ hθ d (abs_le.mpr hd) x hx y)
  intro test slot order read
  have paid : ContDiff ℝ ∞ (translatedPacketSlot menu slot) ∧
      ∃ B>0,∀p∈menu.parameters,∀ y:Model,∀ j≤order,
        ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖
          ≤B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2) := by
    cases slot with
    | inl uv => exact ⟨menu.fullSlot_smooth uv.1 uv.2,menu.fullSlot_mixed_price (G.menu a).plateau uv.1 uv.2 order⟩
    | inr v => exact positionMassRead_price menu (G.menu a).plateau test v order
  have agree : read = translatedPacketSlot menu slot := by cases slot <;> rfl
  rw [agree]
  obtain ⟨smooth,B,hB,bound⟩ := paid
  refine ⟨smooth,B,hB,?_⟩
  intro θ hθ d hd x hx y j hj
  have h := bound (θ,(d,x)) ⟨hθ,abs_le.mp hd,hx⟩ y j hj
  change _ ≤ B*Real.exp (-(rate/2/2)*‖y‖^2) at h
  rwa [show rate/2/2=rate/4 by ring] at h

theorem original_slot_price_at_width (a:I) (E₁:G.Coefficients a t) (K:Set Model) (compact:IsCompact K)
    (cap:ℝ) (coercive:∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,
      (E₁.floor.choose/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (order:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j read ((θ,(d,z)),y)‖≤B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) :=
  original_slot_price_at_width_of_floor G a E₁ K compact cap E₁.floor.choose E₁.floor.choose_spec.1 coercive


theorem positive_original_slot_price (a : I) (E₁ : G.Coefficients a t)
    (K : Set Model) (compact : IsCompact K) (inside : K ⊆ N.domain) :
    ∃ cap > 0, cap ≤ 1 ∧ (∀ d, |d|≤cap → ∀ x∈K, (d,x)∈E₁.buffer) ∧
      ∀ (test : Fin n) (slot : (Model × Model) ⊕ Option Model) (order : ℕ),
        let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
        ContDiff ℝ ∞ read ∧ ∃ B>0,∀θ∈Kθ,∀ d, |d|≤cap → ∀ x∈K,∀ y : Model,∀ j≤order,
          ‖iteratedFDeriv ℝ j read ((θ,(d,x)),y)‖ ≤ B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) := by
  obtain ⟨cap,pos,one,buffer,coercive⟩ := positive_original_material_tube G a E₁ K compact inside
  exact ⟨cap,pos,one,buffer,original_slot_price_at_width G a E₁ K compact cap coercive⟩

/-- All intermediate centers of a packet whose scaled offset meets
the actual compact cutoff stay in the paid material ball. The radius
is independent of the subsequently chosen offset. -/
theorem positive_offset_collar (c:Model) {r L:ℝ} (hr:0<r) (hL:0<L) :
    ∃ η>0, η≤1 ∧ ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖Real.sqrt d • y‖≤L → ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r := by
  let a := r/(2*L)
  have ha : 0<a := div_pos hr (by positivity)
  refine ⟨min 1 (a^2),lt_min one_pos (pow_pos ha _),min_le_left _ _,?_⟩
  intro d hd z hz y hy s hs
  have hsq : Real.sqrt d ≤ a := by
    simpa [Real.sqrt_sq ha.le] using Real.sqrt_le_sqrt (hd.2.trans (min_le_right _ _))
  have hprod : Real.sqrt d * ‖y‖≤L := by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg d)] using hy
  have dh : d*‖y‖ ≤ r/2 := calc
    _ = Real.sqrt d * (Real.sqrt d * ‖y‖) := by rw [← mul_assoc,Real.mul_self_sqrt hd.1.le]
    _ ≤ a*L := mul_le_mul hsq hprod (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha.le
    _ = _ := by dsimp [a]; field_simp [hL.ne'] <;> ring
  have ds : dist (z-s•y) z ≤ r/2 := by
    rw [dist_eq_norm,show z-s•y-z= -(s•y) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans dh
  exact (dist_triangle (z-s•y) z c).trans (by
    have := mem_closedBall.mp hz
    linarith)

/-- With inverse radius d^ν the material displacement is at most
(d/d^ν)L whenever the cutoff sees the offset. The strict upper bound
on ν pays this before integrating any translated Taylor derivative. -/
theorem power_offset_collar_of_ratio (c:Model) {r L d ρ:ℝ} (hd:0<d) (hρ:0<ρ)
    (ratio:(d/ρ)*L≤r/2) {z y:Model} (hz:z∈closedBall c (r/2)) (hy:‖ρ•y‖≤L)
    {s:ℝ} (hs:s∈Icc (0:ℝ) d) : z-s•y∈closedBall c r := by
  have scale:ρ*‖y‖≤L:=by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hρ] using hy
  have dmag:d*‖y‖≤r/2:=calc
    _ = (d/ρ)*(ρ*‖y‖):=by rw [←mul_assoc,div_mul_cancel₀ d hρ.ne']
    _ ≤ (d/ρ)*L:=mul_le_mul_of_nonneg_left scale (div_nonneg hd.le hρ.le)
    _ ≤ _ :=ratio
  have bound:dist (z-s•y) z≤r/2:=by
    rw [dist_eq_norm,show z-s•y-z= -(s•y) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans dmag
  exact (dist_triangle (z-s•y) z c).trans (by have := mem_closedBall.mp hz; linarith)

theorem positive_power_offset_collar (c:Model) {r L:ℝ} (hr:0<r) (hL:0<L)
    (ν:ℝ) (small:ν<1) :
    ∃η>0,η≤1 ∧ ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤L →
      ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r := by
  let cap:=(r/(2*L))^((1-ν)⁻¹)
  have pos:0<cap:=Real.rpow_pos_of_pos (div_pos hr (by positivity)) _
  refine ⟨min 1 cap,lt_min one_pos pos,min_le_left _ _,?_⟩
  intro d hd z hz y hy s hs
  have exp:0<1-ν:=sub_pos.mpr small
  have bounded:=Real.rpow_le_rpow hd.1.le (hd.2.trans (min_le_right 1 cap)) exp.le
  change d^(1-ν)≤((r/(2*L))^((1-ν)⁻¹))^(1-ν) at bounded
  rw [Real.rpow_inv_rpow (div_nonneg hr.le (by positivity)) exp.ne',Real.rpow_sub hd.1,Real.rpow_one] at bounded
  apply power_offset_collar_of_ratio c hd.1 (Real.rpow_pos_of_pos hd.1 ν) _ hz hy hs
  apply (mul_le_mul_of_nonneg_right bounded hL.le).trans_eq
  field_simp [hL.ne']
  <;> ring

end PositiveMaterialWidth

section TranslatedGaussianRemainder

open Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
  [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω}

/-- A material derivative along the translated center inserts exactly
the vector with width component one and center component minus y. -/
private theorem material_translated_line_price
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (read : (Ω × (ℝ × Model)) × Model → B) (smooth : ContDiff ℝ ∞ read)
    (θ : Ω) (z y : Model) (s : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (fun d:ℝ=>read ((θ,(d,z-d•y)),y)) s‖ ≤
      ‖iteratedFDeriv ℝ j read ((θ,(s,z-s•y)),y)‖ * (1+‖y‖)^j := by
  let base : (Ω × (ℝ × Model)) × Model := ((θ,(0,z)),y)
  let vec : (Ω × (ℝ × Model)) × Model := ((0,(1,-y)),0)
  have eq (d : ℝ) : base+d•vec=((θ,(d,z-d•y)),y) := by
    simp [base,vec,Prod.smul_mk,sub_eq_add_neg]
  have line : (fun d:ℝ=>read ((θ,(d,z-d•y)),y)) = GlobalEmbedding.Offline.lineProfile read base vec := by
    funext d
    change _ = read (base+d•vec)
    rw [eq]
  have nv : ‖vec‖ ≤ 1+‖y‖ := by
    dsimp only [vec,Prod.norm_mk,norm_zero,norm_one,norm_neg]
    exact max_le (max_le (by positivity) (max_le (by simp) (by linarith))) (by positivity)
  rw [line,GlobalEmbedding.Offline.lineProfile_iteratedDeriv smooth base vec j (by simp) s,eq]
  apply ((iteratedFDeriv ℝ j read ((θ,(s,z-s•y)),y)).le_opNorm (fun _=>vec)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nv _) (norm_nonneg _)

/-- One integrable Gaussian bounds the width derivatives of the
original angular integral, uniformly in the translated center. -/
private theorem angular_translated_line_price_fixed
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure ↥Kθ) [IsFiniteMeasure μ] (compact : IsCompact Kθ)
    (read : (Ω × (ℝ × Model)) × Model → Y) (smooth : ContDiff ℝ ∞ read)
    (K : Set Model) {cap λ₀ B : ℝ} (hλ : 0<λ₀) (hB : 0<B) (order : ℕ)
    (price : ∀θ∈Kθ,∀s, |s|≤cap → ∀x∈K,∀y : Model,∀j≤order,
      ‖iteratedFDeriv ℝ j read ((θ,(s,x)),y)‖ ≤ B*Real.exp (-λ₀*‖y‖^2)) :
    let P:=(1+μ.real univ)*(B*((order.factorial:ℝ)*Real.exp (1+1/(2*λ₀))))
    0<P ∧ Integrable (fun y:Model=>P*Real.exp (-(λ₀/2)*‖y‖^2)) ∧
      ∀z y : Model,∀s:ℝ,|s|≤cap → z-s•y∈K → ∀ j≤order,
        ‖iteratedDeriv j (fun d:ℝ=>∫θ:Kθ, read ((θ.val,(d,z-d•y)),y) ∂μ) s‖ ≤
          P*Real.exp (-(λ₀/2)*‖y‖^2) := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compact
  let H := (order.factorial:ℝ)*Real.exp (1+1/(2*λ₀))
  intro P
  have hH : 0<H := by dsimp [H]; positivity
  have pm : 0≤μ.real univ := ENNReal.toReal_nonneg
  have hP : 0<P := mul_pos (by linarith) (mul_pos hB hH)
  refine ⟨hP,(integrable_floor_gaussian n (half_pos hλ)).const_mul P,?_⟩
  intro z y s hs hx j hj
  let g := fun q : Ω × ℝ => read ((q.1,(q.2,z-q.2•y)),y)
  have sg : ContDiff ℝ ∞ g := smooth.comp (by dsimp; fun_prop)
  rw [show (fun d:ℝ=>∫θ:Kθ,read ((θ.val,(d,z-d•y)),y) ∂μ)=
    (fun d:ℝ=>∫θ:Kθ,g (θ.val,d) ∂μ) from rfl,
    compactAngle_deriv μ ((↑):Kθ→Ω) continuous_subtype_val g sg]
  let maj := B*H*Real.exp (-(λ₀/2)*‖y‖^2)
  have point (θ : ↥Kθ) : ‖iteratedDeriv j (fun d:ℝ=>g (θ.val,d)) s‖≤maj := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ j read ((θ.val,(s,z-s•y)),y)‖*(1+‖y‖)^j :=
        material_translated_line_price read smooth θ.val z y s j
      _ ≤ (B*Real.exp (-λ₀*‖y‖^2))*(1+‖y‖)^order :=
        mul_le_mul (price θ.val θ.property s hs _ hx y j hj)
          (pow_le_pow_right₀ (by simp) hj) (by positivity) (by positivity)
      _ ≤ _ := by
        have q := mul_le_mul_of_nonneg_left (absorb_gaussian_power order hλ ‖y‖ (norm_nonneg _)) hB.le
        dsimp [maj,H]
        convert q using 1 <;> ring
  have bound : ‖∫ θ:Kθ,iteratedDeriv j (fun d:ℝ=>g (θ.val,d)) s ∂μ‖ ≤ maj*μ.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ point)
  have hm : 0≤maj := mul_nonneg (mul_nonneg hB.le hH.le) (Real.exp_pos _).le
  calc
    _ ≤ _ := bound
    _ ≤ P*Real.exp (-(λ₀/2)*‖y‖^2) := by
      change maj*μ.real univ≤(1+μ.real univ)*(B*H)*Real.exp (-(λ₀/2)*‖y‖^2)
      dsimp only [maj] at *
      nlinarith only [hm]

private theorem angular_translated_line_price
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure ↥Kθ) [IsFiniteMeasure μ] (compact : IsCompact Kθ)
    (read : (Ω × (ℝ × Model)) × Model → Y) (smooth : ContDiff ℝ ∞ read)
    (K : Set Model) {cap λ₀ B : ℝ} (hλ : 0<λ₀) (hB : 0<B) (order : ℕ)
    (price : ∀θ∈Kθ,∀s, |s|≤cap → ∀x∈K,∀y : Model,∀j≤order,
      ‖iteratedFDeriv ℝ j read ((θ,(s,x)),y)‖ ≤ B*Real.exp (-λ₀*‖y‖^2)) :
    ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(λ₀/2)*‖y‖^2)) ∧
      ∀z y : Model,∀s:ℝ,|s|≤cap → z-s•y∈K → ∀ j≤order,
        ‖iteratedDeriv j (fun d:ℝ=>∫θ:Kθ, read ((θ.val,(d,z-d•y)),y) ∂μ) s‖ ≤
          P*Real.exp (-(λ₀/2)*‖y‖^2) := by
  exact ⟨_,angular_translated_line_price_fixed μ compact read smooth K hλ hB order price⟩

variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- The actual integral in the original angular law before the offset
integration. All three readings retain the same signed density. -/
def movingAngularSlot (a : I) (E₁ : G.Coefficients a t) (slot : (Model × Model) ⊕ Option Model)
    (z y : Model) (d : ℝ) : ℝ :=
  ∫ θ:Kθ, translatedPacketSlot (originalPositionMenu G a E₁) slot ((θ.val,(d,z-d•y)),y) ∂G.law₀

/-- The same positive width works for all three kinds of slots and
every Taylor order. At offsets touched by the growing cutoff, the
Taylor error along the actual moving center has an integrable majorant
of order d^(q+1). The coefficient bound at width zero holds also on
the complement of the cutoff. -/
theorem power_spatial_taylor_on_cutoff (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r L₀:ℝ} (hr:0<r) (hl:0<L₀)
    (inside:closedBall c r ⊆ N.domain) :
    ∃η>0, η≤1 ∧ (∀ d, |d|≤η → ∀ x∈closedBall c r, (d,x)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0‖ ≤ P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤L₀ →
        ‖movingAngularSlot G a E₁ slot z y d -
          materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖
          ≤ (P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨cap,hcap,one,buffer,slots⟩ := positive_original_slot_price G a E₁ (closedBall c r)
    (isCompact_closedBall _ _) inside
  obtain ⟨v,hv,_,track⟩ := positive_power_offset_collar c hr hl ν small
  refine ⟨min cap v,lt_min hcap hv,(min_le_left _ _).trans one,
    fun d hd x hx=>buffer d (hd.trans (min_le_left _ _)) x hx,?_⟩
  intro test slot q
  let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
  obtain ⟨smooth,B,hB,price⟩ := slots test slot (q+1)
  have hλ : 0<E₁.floor.choose/4 := div_pos E₁.floor.choose_spec.1 (by norm_num)
  obtain ⟨P,hP,hi,paid⟩ := angular_translated_line_price G.law₀ G.compactAngle read smooth
    (closedBall c r) hλ hB (q+1) price
  rw [show E₁.floor.choose/4/2=E₁.floor.choose/8 by ring] at hi paid
  refine ⟨P,hP,hi,?_,?_⟩
  · intro z hz y j hj
    apply paid z y 0 (by simpa using hcap.le) _ j hj
    simpa using (closedBall_subset_closedBall (show r/2≤r by linarith) hz)
  intro d hd z hz y hy
  have cts : ContDiff ℝ ∞ (movingAngularSlot G a E₁ slot z y) :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val read smooth).comp
      (show ContDiff ℝ ∞ (fun s:ℝ=>((s,z-s•y),y)) by fun_prop)
  apply materialTaylor_remainder _ hd.1 (fun s _=>cts.contDiffAt.of_le (by simp)) _ ⟨hd.1.le,le_rfl⟩
  intro s hs
  exact paid z y s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans (hd.2.trans (min_le_left _ _)))
    (track d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩ z hz y hy s hs) (q+1) le_rfl

theorem original_spatial_taylor_on_cutoff (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r L₀:ℝ} (hr:0<r) (hl:0<L₀)
    (inside:closedBall c r ⊆ N.domain) :
    ∃η>0, η≤1 ∧ (∀ d, |d|≤η → ∀ x∈closedBall c r, (d,x)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0‖ ≤ P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀ y:Model,‖Real.sqrt d • y‖≤L₀ →
        ‖movingAngularSlot G a E₁ slot z y d -
          materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖
          ≤ (P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_spatial_taylor_on_cutoff G (1/2) (by norm_num) a E₁ c hr hl inside

end TranslatedGaussianRemainder

section GrowingCutoffSlots

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private def packetCutGram (menu : GrowingPrimaryMenu J P n) (u v : Model) (ρ : ℝ)
    (q : P × Model) : ℝ :=
  (menu.mark q.1).cutSlot menu.cutoff menu.coordinate menu.grade menu.powers ρ q.2 u v

private def packetOffsetDerivative (dir:Option Model) (H:P × Model → ℝ) (q:P × Model) : ℝ :=
  match dir with
  | none => H q
  | some w => fderiv ℝ H q (0,w)

/-- Read the original finite-radius cutoff, including the derivative
of the cutoff in the mixed position and velocity term. -/
def cutTranslatedPacketSlot (menu : GrowingPrimaryMenu J P n)
    (slot : (Model × Model) ⊕ Option Model) (ρ:ℝ) : P × Model → ℝ :=
  match slot with
  | .inl uv => packetCutGram menu uv.1 uv.2 ρ
  | .inr dir => packetOffsetDerivative dir (packetCutMass menu ρ)

private theorem gram_cut_mass (menu:GrowingPrimaryMenu J P n) (test:Fin n) (ρ:ℝ) :
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    packetCutGram (positionMassMenu menu ξ) w w ρ = packetCutMass menu ρ := by
  intro w ξ
  have one : ξ w=1 := by simp [ξ,w,Module.Basis.coord_apply]
  funext q
  let m:=menu.mark q.1
  let c:=(positionMassMark m menu.grade ξ).chartAmplitude menu.cutoff menu.coordinate (fun _=>0) menu.powers true
  change m.weight*kernel ξ (c false ρ) (c true ρ) 0 q.2 w w=_
  rw [zero_width,one,←envelope_sq]
  change m.weight*(1/2:ℝ)*envelope q.2^2*(_+_)=_
  dsimp only [c]
  rw [positionMassMark_amplitude,positionMassMark_amplitude]
  rfl

private theorem packetCutGram_regular (menu:GrowingPrimaryMenu J P n) (u v:Model) (ρ:ℝ) :
    ContDiff ℝ ∞ (packetCutGram menu u v ρ) :=
  PolynomialMark.cutSlot_joint menu.mark menu.smoothMark menu.cutoff menu.smoothCutoff
    menu.coordinate menu.grade menu.powers (fun _=>ρ) contDiff_const u v

theorem cutTranslatedPacketSlot_regular (menu:GrowingPrimaryMenu J P n)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (ρ:ℝ) :
    ContDiff ℝ ∞ (cutTranslatedPacketSlot menu slot ρ) := by
  cases slot with
  | inl uv => exact packetCutGram_regular menu uv.1 uv.2 ρ
  | inr dir =>
    have mass : ContDiff ℝ ∞ (packetCutMass menu ρ) := by
      rw [← gram_cut_mass menu test ρ]
      exact packetCutGram_regular _ _ _ _
    cases dir with
    | none => exact mass
    | some w => exact (mass.fderiv_right (by simp)).clm_apply contDiff_const

private theorem packetCutMass_mixed (menu:GrowingPrimaryMenu J P n) (test:Fin n) (ρ:ℝ) (p:P) (y w:Model) :
    cutTranslatedPacketSlot menu (.inr (some w)) ρ (p,y)=
      let m:=menu.mark p
      let c:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
      m.weight*envelope y^2*(inner ℝ (c false ρ y) (envelopeRow (c false ρ) y w) +
        inner ℝ (c true ρ y) (envelopeRow (c true ρ) y w)) := by
  have sm : ContDiff ℝ ∞ (packetCutMass menu ρ) := by
    rw [←gram_cut_mass menu test ρ]
    exact packetCutGram_regular _ _ _ _
  let L:=ContinuousLinearMap.inr ℝ P Model
  have dh : HasFDerivAt (fun z:Model=>(p,z)) L y := by
    have affine : (fun z:Model=>(p,z))=fun z=>(p,0)+L z:=by funext z; simp [L]
    rw [affine]
    simpa only [zero_add] using L.hasFDerivAt.const_add (p,0)
  have deriv:=((sm.differentiable (by simp) (p,y)).hasFDerivAt.comp y dh).fderiv
  change fderiv ℝ (fun z:Model=>packetCutMass menu ρ (p,z)) y=(fderiv ℝ (packetCutMass menu ρ) (p,y)).comp L at deriv
  exact (congrArg (fun R:Model→L[ℝ]ℝ=>R w) deriv).symm.trans (packetCutMass_offset menu ρ p y w)

/-- For the true finite cutoff, assembling the three Taylor readers
recovers the Hermitian tensor of the amplitude-weighted physical wave.
The mixed reader differentiates both the Gaussian and its cutoff. -/
theorem cutTranslatedPacketSlot_masked (menu:GrowingPrimaryMenu J P n) (test:Fin n)
    (ρ:ℝ) (p:P) (y:Model) (α:ℝ) (dα:Model→L[ℝ]ℝ) (u v:Model) :
    let m:=menu.mark p
    let c:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
    let d:=m.width
    m.weight*spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y α dα u v=
      α^2*cutTranslatedPacketSlot menu (.inl (u,v)) ρ (p,y)+
      d^3*((1/2:ℝ)*α*(dα u*cutTranslatedPacketSlot menu (.inr (some v)) ρ (p,y)+
        dα v*cutTranslatedPacketSlot menu (.inr (some u)) ρ (p,y)))+
      d^4*(dα u*dα v*cutTranslatedPacketSlot menu (.inr none) ρ (p,y)) := by
  intro m c d
  rw [packetCutMass_mixed menu test ρ p y v,packetCutMass_mixed menu test ρ p y u]
  change m.weight*spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y α dα u v=
    α^2*(m.weight*kernel m.frequency (c false ρ) (c true ρ) d y u v)+_+_
  simp only [spatialAmplitudeKernel,cutTranslatedPacketSlot,packetOffsetDerivative,packetCutMass,
    real_inner_self_eq_norm_sq,m,c,d]
  ring

private theorem packetCutGram_off (menu:GrowingPrimaryMenu J P n) (u v:Model)
    {ρ:ℝ} {x:P × Model} (off:ρ•x.2∉tsupport menu.cutoff) :
    packetCutGram menu u v ρ =ᶠ[𝓝 x] (fun _=>0) := by
  have c : Continuous (fun q:P×Model=>ρ•q.2) := continuous_const.smul continuous_snd
  filter_upwards [c.continuousAt.preimage_mem_nhds ((isClosed_tsupport menu.cutoff).isOpen_compl.mem_nhds off)]
    with q hq
  let m:=menu.mark q.1
  let a:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
  have near : ∀ᶠ y in 𝓝 q.2, ρ•y∉tsupport menu.cutoff :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport menu.cutoff).isOpen_compl.mem_nhds hq)
  have vanish (b:Bool) : a b ρ =ᶠ[𝓝 q.2] fun _=>0 := by
    filter_upwards [near] with y hy
    simp [a,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hy]
  change m.weight * kernel m.frequency (a false ρ) (a true ρ) m.width q.2 u v=0
  simp [kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜:=ℝ),
    (vanish true).fderiv_eq (𝕜:=ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]

theorem cutTranslatedPacketSlot_off (menu:GrowingPrimaryMenu J P n)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) {ρ:ℝ} {x:P×Model}
    (off:ρ•x.2∉tsupport menu.cutoff) : cutTranslatedPacketSlot menu slot ρ x=0 := by
  cases slot with
  | inl uv => exact (packetCutGram_off menu uv.1 uv.2 off).eq_of_nhds
  | inr dir =>
    have vanish : packetCutMass menu ρ =ᶠ[𝓝 x] fun _=>0 := by
      rw [← gram_cut_mass menu test ρ]
      exact packetCutGram_off _ _ _ off
    cases dir with
    | none => exact vanish.eq_of_nhds
    | some w =>
      change fderiv ℝ (packetCutMass menu ρ) x (0,w)=0
      rw [vanish.fderiv_eq]
      simp

private def gaussianEscapeOrder (ν:ℝ) (k:ℕ) : ℕ := ⌈(k:ℝ)/ν⌉₊

private theorem gaussianEscapeOrder_spec {ν:ℝ} (pos:0<ν) (k:ℕ) :
    (k:ℝ)≤(gaussianEscapeOrder ν k:ℝ)*ν :=
  (div_le_iff₀ pos).mp (Nat.le_ceil _)

private theorem radius_power_gain {ν d:ℝ} (pos:0<ν) (hd:d∈Ioc (0:ℝ) 1) (k:ℕ) :
    d^((gaussianEscapeOrder ν k:ℝ)*ν)≤d^k := by
  rw [← Real.rpow_natCast d k]
  exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (gaussianEscapeOrder_spec pos k)

private theorem cutGram_power_tail_price (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1→menu.cutoff y=1) (u v:Model) (dir:Option Model) (q:ℕ) :
    ∃C>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖packetOffsetDerivative dir (packetCutGram menu u v (d^ν)) (p,y) -
        packetOffsetDerivative dir (menu.fullSlot u v) (p,y)‖ ≤
      d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  let H:=fun w:(ℝ×P)×Model=>(menu.mark w.1.2).windowDifference menu.cutoff menu.coordinate
    menu.grade menu.powers u v w.1.1 w.2
  have diff (ρ:ℝ) : (fun x:P×Model=>H ((ρ,x.1),x.2))=packetCutGram menu u v ρ-menu.fullSlot u v := by
    funext x
    simp [H,PolynomialMark.windowDifference,GrowingPrimaryMenu.fullSlot,packetCutGram,PolynomialMark.cutSlot,
      PolynomialMark.chartAmplitude,flat 0 (by simp),mul_sub]
  obtain ⟨B,hB,_,_,reg,bound⟩ := finite_polynomial_growing_tail menu.mark menu.smoothMark menu.cutoff
    menu.compactCutoff menu.smoothCutoff flat menu.coordinate menu.grade menu.powers u v menu.parameters
    menu.compactParameters menu.positive menu.coercive 1 (gaussianEscapeOrder ν (q+1))
  let factor:=1+‖dir.getD 0‖
  have hf : 0<factor := by dsimp [factor]; positivity
  refine ⟨factor*B,mul_pos hf hB,?_⟩
  intro d hd p hp y
  let ρ:=d^ν
  have cost (j:ℕ) (hj:j≤1) : ‖iteratedFDeriv ℝ j H ((ρ,p),y)‖ ≤
      d^(q+1)*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
    have h:=bound (h:=d) (ν:=ν) hd hν.le p hp y j hj
    change ‖iteratedFDeriv ℝ j H ((ρ,p),y)‖ ≤ d^((gaussianEscapeOrder ν (q+1):ℝ)*ν)*_ at h
    exact h.trans (mul_le_mul_of_nonneg_right (radius_power_gain hν hd _) (by positivity))
  have regH : DifferentiableAt ℝ H ((ρ,p),y) := (reg ρ p hp y).differentiableAt (by simp)
  cases dir with
  | none =>
    have e:=congrFun (diff ρ) (p,y)
    have b:=cost 0 (by omega)
    rw [norm_iteratedFDeriv_zero,e] at b
    simpa [factor,packetOffsetDerivative] using b
  | some w =>
    let V:=((0:P×Model→L[ℝ]ℝ).prod (ContinuousLinearMap.fst ℝ P Model)).prod
      (ContinuousLinearMap.snd ℝ P Model)
    have has : HasFDerivAt (fun z:P×Model=>((ρ,z.1),z.2)) V (p,y) :=
      ((hasFDerivAt_const ρ _).prodMk (ContinuousLinearMap.fst ℝ P Model).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ P Model).hasFDerivAt
    have hcomp := regH.hasFDerivAt.comp (p,y) has
    have dcut := ((packetCutGram_regular menu u v ρ).differentiable (by simp) (p,y)).hasFDerivAt
    have dfull := ((menu.fullSlot_smooth u v).differentiable (by simp) (p,y)).hasFDerivAt
    have df : fderiv ℝ (packetCutGram menu u v ρ-menu.fullSlot u v) (p,y) =
        (fderiv ℝ H ((ρ,p),y)).comp V := by
      rw [← diff ρ]
      exact hcomp.fderiv
    rw [(dcut.sub dfull).fderiv] at df
    have e:=congrArg (fun L:P×Model→L[ℝ]ℝ=>L (0,w)) df
    change fderiv ℝ (packetCutGram menu u v ρ) (p,y) (0,w)-fderiv ℝ (menu.fullSlot u v) (p,y) (0,w)=
      fderiv ℝ H ((ρ,p),y) ((0,0),w) at e
    change ‖fderiv ℝ (packetCutGram menu u v ρ) (p,y) (0,w)-fderiv ℝ (menu.fullSlot u v) (p,y) (0,w)‖≤_
    rw [e]
    have b:=cost 1 le_rfl
    rw [norm_iteratedFDeriv_one] at b
    have nv : ‖(((0:ℝ),(0:P)),w)‖ ≤ 1+‖w‖ := by simp [Prod.norm_def]
    apply ((fderiv ℝ H ((ρ,p),y)).le_opNorm (((0:ℝ),(0:P)),w)).trans
    have m:=mul_le_mul b nv (norm_nonneg _) (by positivity)
    dsimp [factor] at *
    convert m using 1 <;> ring

/-- The error of introducing the growing cutoff is super-algebraic
for each original row and for the actual offset derivative of the
position mass. Its Gaussian is uniform throughout the paid menu. -/
theorem powerCutTranslatedPacketSlot_tail (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀ y:Model,‖y‖<1→menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ) :
    ∃C>0, ∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖cutTranslatedPacketSlot menu slot (d^ν) (p,y)-translatedPacketSlot menu slot (p,y)‖ ≤
        d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  cases slot with
  | inl uv => exact cutGram_power_tail_price ν hν menu flat uv.1 uv.2 none q
  | inr dir =>
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    let B:=positionMassMenu menu ξ
    have one : ξ w=1 := by simp [ξ,w,Module.Basis.coord_apply]
    have mf : B.fullSlot w w=positionMassDensity menu := mass_slot menu ξ w one
    change ∃C>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖packetOffsetDerivative dir (packetCutMass menu (d^ν)) (p,y)-
        positionMassRead menu dir (p,y)‖≤_
    have eq : positionMassRead menu dir=packetOffsetDerivative dir (positionMassDensity menu) := by cases dir <;> rfl
    simp_rw [eq,← gram_cut_mass menu test,←mf]
    exact cutGram_power_tail_price ν hν B flat w w dir q

theorem cutTranslatedPacketSlot_tail (menu:GrowingPrimaryMenu J P n)
    (flat:∀ y:Model,‖y‖<1→menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ) :
    ∃C>0, ∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖cutTranslatedPacketSlot menu slot (Real.sqrt d) (p,y)-translatedPacketSlot menu slot (p,y)‖ ≤
        d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  simpa only [Real.sqrt_eq_rpow] using
    powerCutTranslatedPacketSlot_tail (1/2) (by norm_num) menu flat test slot q

end GrowingCutoffSlots

section FullOffsetRemainder

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
open scoped NNReal ENNReal

private theorem escaping_power_gaussian (ν:ℝ) (pos:0<ν) (k:ℕ) {λ₀:ℝ} (hλ:0<λ₀)
    {d:ℝ} (hd:d∈Ioc (0:ℝ) 1) (y:Model) (outer:1≤‖d^ν • y‖) :
    Real.exp (-λ₀*‖y‖^2) ≤ d^k *
      (((gaussianEscapeOrder ν k).factorial:ℝ)*Real.exp (1+1/(2*λ₀))*Real.exp (-(λ₀/2)*‖y‖^2)) := by
  let m:=gaussianEscapeOrder ν k
  have hs : 1≤d^ν*‖y‖:=by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hd.1 ν)] using outer
  have p:=one_le_pow₀ hs m
  rw [mul_pow,←Real.rpow_natCast (d^ν) m,←Real.rpow_mul hd.1.le,mul_comm ν (m:ℝ)] at p
  have gain:=radius_power_gain pos hd k
  have on : 1≤d^k*‖y‖^m:=p.trans (mul_le_mul_of_nonneg_right gain (by positivity))
  have hp : ‖y‖^m≤(1+‖y‖)^m:=pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  calc
    _ ≤ (d^k*‖y‖^m)*Real.exp (-λ₀*‖y‖^2):=le_mul_of_one_le_left (Real.exp_pos _).le on
    _ ≤ d^k*((1+‖y‖)^m*Real.exp (-λ₀*‖y‖^2)):=by rw [mul_assoc]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_gaussian_power _ hλ _ (norm_nonneg _)) (pow_nonneg hd.1.le _)

private theorem original_taylor_polynomial_bound {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f:ℝ→Y) (q:ℕ) {d B:ℝ} (hd:d∈Icc (0:ℝ) 1) (hb:0≤B)
    (coeff:∀ j≤q, ‖iteratedDeriv j f 0‖≤B) :
    ‖materialTaylorPolynomial q f d‖ ≤ (q+1:ℕ)*B := by
  unfold materialTaylorPolynomial
  calc
    _ ≤ ∑ j∈Finset.range (q+1), ‖(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j f 0‖ := norm_sum_le _ _
    _ ≤ ∑ _j∈Finset.range (q+1), B := by
      apply Finset.sum_le_sum
      intro j hj
      have h1 : (1:ℝ)≤(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
      have gain : d^j*(j.factorial:ℝ)⁻¹≤1 :=
        mul_le_one₀ (pow_le_one₀ hd.1 hd.2) (by positivity) (inv_le_one_of_one_le₀ h1)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤d^j*(j.factorial:ℝ)⁻¹)]
      exact (mul_le_mul gain (coeff _ (by have := Finset.mem_range.mp hj; omega))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

def movingCutAngularSlot (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (d ρ:ℝ) (z y:Model) : ℝ :=
  ∫θ:Kθ,cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ ((θ.val,(d,z-d•y)),y) ∂G.law₀

private theorem angular_power_cut_difference (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (compact:IsCompact K) (inside:K⊆N.domain) :
    ∃u>0,u≤1 ∧ ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
    ∃B>0,∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutAngularSlot G a E₁ slot d (d^ν) z y-movingAngularSlot G a E₁ slot z y d‖ ≤
      d^(q+1)*(B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨u,hu,one,_,floor⟩ := positive_original_material_tube G a E₁ K compact inside
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity
    (Kθ ×ˢ (Icc (-u) u ×ˢ K)) (G.compactAngle.prod (isCompact_Icc.prod compact))
    (E₁.floor.choose/2) (half_pos E₁.floor.choose_spec.1) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact floor θ hθ d (abs_le.mpr hd) x hx y)
  refine ⟨u,hu,one,?_⟩
  intro test slot q
  have old : translatedPacketSlot (originalPositionMenu G a E₁) slot=translatedPacketSlot menu slot := by
    cases slot <;> rfl
  have cut (ρ:ℝ) : cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ=cutTranslatedPacketSlot menu slot ρ := by
    cases slot <;> rfl
  obtain ⟨B,positive,bd⟩ := powerCutTranslatedPacketSlot_tail ν hν menu (G.menu a).plateau test slot q
  let mass:=G.law₀.real univ
  have hm : 0≤mass := ENNReal.toReal_nonneg
  refine ⟨(1+mass)*B,mul_pos (by linarith) positive,?_⟩
  intro d hd z y hx
  let x:=z-d•y
  let get:=fun θ:Kθ=>((θ.val,(d,x)),y)
  have getCont : Continuous get := (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
  have reg : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price menu (G.menu a).plateau test dir 0).1
  have h1 := (((cutTranslatedPacketSlot_regular menu test slot (d^ν)).continuous.comp getCont)
    .integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  have h2 := ((reg.continuous.comp getCont).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact :
    Integrable _ G.law₀)
  unfold movingCutAngularSlot movingAngularSlot
  rw [cut,old,← integral_sub h1 h2]
  have p (θ:Kθ) := bd d ⟨hd.1,hd.2.trans one⟩ (θ.val,(d,x))
    ⟨θ.property,⟨by linarith [hd.1],hd.2⟩,hx⟩ y
  have e : menu.dampingFloor/2=E₁.floor.choose/4 := by change E₁.floor.choose/2/2=_; ring
  have b := norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ p)
  rw [e] at b
  apply b.trans
  change _*mass≤_
  have nonneg : 0≤ d^(q+1)*B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

/-- On the full offset space, the moving finite-width physical reading
differs from its width-zero Taylor polynomial by a power times one
integrable Gaussian. Outside the true compact offset support the cut
reading vanishes. In particular no damping hypothesis is imposed on
the raw material at centers outside the collar. -/
theorem power_spatial_full_offset_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutAngularSlot G a E₁ slot d ((d^ν)) z y-
        materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  obtain ⟨L0,out⟩ := (G.menu a).compactCutoff.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let L₀:=1+|L0|
  have hL : 1≤L₀ := by dsimp [L₀]; linarith [abs_nonneg L0]
  have hLp : 0<L₀ := zero_lt_one.trans_le hL
  obtain ⟨v,hv,one,buffer,priced⟩:=power_spatial_taylor_on_cutoff G ν small a E₁ c hr hLp inside
  obtain ⟨t₀,ht,_,track⟩:=positive_power_offset_collar c hr hLp ν small
  obtain ⟨u,hu,u1,cut⟩:=angular_power_cut_difference G ν hν a E₁ (closedBall c r) (isCompact_closedBall _ _) inside
  let η:=min v (min u t₀)
  have lowV : η≤v:=min_le_left _ _
  have lowU : η≤u:=(min_le_right _ _).trans (min_le_left _ _)
  have lowT : η≤t₀:=(min_le_right _ _).trans (min_le_right _ _)
  have ηone:=lowV.trans one
  refine ⟨η,lt_min hv (lt_min hu ht),ηone,fun d hd z hz=>buffer d (hd.trans lowV) z hz,?_⟩
  intro test slot q
  obtain ⟨P,hP,_,coeff,inner⟩:=priced test slot q
  obtain ⟨B,hB,cutPrice⟩:=cut test slot q
  let λ₀:=E₁.floor.choose/8
  have hλ : 0<λ₀:=div_pos E₁.floor.choose_spec.1 (by norm_num)
  let H:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*λ₀))
  have hH : 0<H:= by dsimp [H]; positivity
  let W:=((q+1:ℕ):ℝ)*P*H
  have hW : 0≤W:= by dsimp [W]; positivity
  let C:=B+P+W
  have hC : 0<C:=by dsimp [C]; linarith
  have half : E₁.floor.choose/16=λ₀/2 := by dsimp [λ₀]; ring
  refine ⟨C,hC,(integrable_floor_gaussian n (div_pos E₁.floor.choose_spec.1 (by norm_num : 0<(16:ℝ)))).const_mul C,?_⟩
  intro d hd z hz y
  let g:=Real.exp (-(λ₀/2)*‖y‖^2)
  have leG (b:ℝ) (hb:λ₀/2≤b) : Real.exp (-b*‖y‖^2)≤g := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)
  have gpos : 0≤g := (Real.exp_pos _).le
  rw [half]
  by_cases hit : ‖(d^ν) • y‖≤L₀
  · have d1 : d∈Ioc (0:ℝ) v := ⟨hd.1,hd.2.trans lowV⟩
    have d2 : d∈Ioc (0:ℝ) u := ⟨hd.1,hd.2.trans lowU⟩
    have hx:=track d ⟨hd.1,hd.2.trans lowT⟩ z hz y hit d ⟨hd.1.le,le_rfl⟩
    have hcut:=cutPrice d d2 z y hx
    have hrec:=inner d d1 z hz y hit
    let pow:=d^(q+1)
    have hp : 0≤pow:=pow_nonneg hd.1.le _
    have cutFee : ‖movingCutAngularSlot G a E₁ slot d ((d^ν)) z y-movingAngularSlot G a E₁ slot z y d‖≤pow*(B*g) :=
      hcut.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (leG _ (by dsimp [λ₀]; linarith [E₁.floor.choose_spec.1])) hB.le) hp)
    have fpos : (1:ℝ)≤(q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
    have innerFee : ‖movingAngularSlot G a E₁ slot z y d-materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖≤pow*(P*g) := by
      apply hrec.trans
      calc
        _ ≤ (P*Real.exp (-λ₀*‖y‖^2))*pow := div_le_self (by positivity) fpos
        _ ≤ (P*g)*pow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (leG λ₀ (by linarith)) hP.le) hp
        _ = _ := mul_comm _ _
    have triangle := dist_triangle (movingCutAngularSlot G a E₁ slot d ((d^ν)) z y)
      (movingAngularSlot G a E₁ slot z y d) (materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d)
    simp only [dist_eq_norm] at triangle
    apply triangle.trans
    apply (add_le_add cutFee innerFee).trans
    change pow*(B*g)+pow*(P*g)≤pow*(C*g)
    have fee : B+P≤C := by dsimp [C]; linarith
    calc
      _ = pow*((B+P)*g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee gpos) hp
  · have esc : L₀<‖(d^ν) • y‖:=lt_of_not_ge hit
    have off : (d^ν) • y∉tsupport (G.menu a).cutoff := by
      intro h
      have b:=out _ h
      change ‖(d^ν) • y‖≤L0 at b
      dsimp [L₀] at esc
      linarith [le_abs_self L0]
    have zero : movingCutAngularSlot G a E₁ slot d ((d^ν)) z y=0 := by
      unfold movingCutAngularSlot
      rw [show (fun θ:Kθ=>cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ((d^ν))
        ((θ.val,(d,z-d•y)),y))=fun _=>0 by funext θ; exact cutTranslatedPacketSlot_off _ test slot off]
      simp
    rw [zero,zero_sub,norm_neg]
    have poly:=original_taylor_polynomial_bound (movingAngularSlot G a E₁ slot z y) q
      ⟨hd.1.le,hd.2.trans ηone⟩ (mul_nonneg hP.le (Real.exp_pos _).le)
      (fun j hj=>coeff z hz y j (by omega))
    apply poly.trans
    have tail:=escaping_power_gaussian ν hν (q+1) hλ ⟨hd.1,hd.2.trans ηone⟩ y (hL.trans esc.le)
    have e:=mul_le_mul_of_nonneg_left tail (show 0≤((q+1:ℕ):ℝ)*P by positivity)
    change _ ≤ d^(q+1)*(C*g)
    calc
      _ ≤ d^(q+1)*(W*g) := by dsimp [W,H,g]; convert e using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show W≤C by dsimp [C]; linarith) gpos) (pow_nonneg hd.1.le _)

theorem original_spatial_full_offset_remainder (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z y-
        materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_spatial_full_offset_remainder G (1/2) (by norm_num) (by norm_num) a E₁ c hr inside

private theorem movingAngularSlot_derivative_continuous (a:I) (E₁:G.Coefficients a t)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (z:Model) (j:ℕ) :
    Continuous (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  have regular : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr v => exact (positionMassRead_price menu (G.menu a).plateau test v 0).1
  let H:=fun w:ℝ×Model=>movingAngularSlot G a E₁ slot z w.2 w.1
  have sf : ContDiff ℝ ∞ H :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ regular).comp
      (show ContDiff ℝ ∞ (fun w:ℝ×Model=>((w.1,z-w.1•w.2),w.2)) by fun_prop)
  let v:ℝ×Model:=(1,0)
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>ℝ×Model) ℝ (fun _=>v)
  have eq (y:Model) : iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0 = ev (iteratedFDeriv ℝ j H (0,y)) := by
    have path : movingAngularSlot G a E₁ slot z y=GlobalEmbedding.Offline.lineProfile H (0,y) v := by
      funext s
      change _=H ((0,y)+s•v)
      simp [H,v,Prod.smul_mk]
    rw [path,GlobalEmbedding.Offline.lineProfile_iteratedDeriv sf _ _ _ (by simp) 0]
    simp [ev]
  simp_rw [eq]
  exact ev.continuous.comp (((sf.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).continuous).comp
    (continuous_const.prodMk continuous_id))

/-- The positive-width continuum spatial integral and every signed
Taylor coefficient use the same original angle law and Lebesgue
offset measure. The single error price works throughout the material
half-ball and before choice of the positive width. -/
theorem power_integrated_spatial_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),
        Integrable (movingCutAngularSlot G a E₁ slot d ((d^ν)) z) ∧
        (∀j≤q,Integrable (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)) ∧
        ‖(∫y:Model,movingCutAngularSlot G a E₁ slot d ((d^ν)) z y)-
          ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖ ≤ B*d^(q+1) := by
  classical
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨η,hη,one,buffer,program⟩:=power_spatial_full_offset_remainder G ν hν small a E₁ c hr inside
  obtain ⟨_,_,_,_,baseJet⟩:=power_spatial_taylor_on_cutoff G ν small a E₁ c hr (by norm_num : 0<(1:ℝ)) inside
  refine ⟨η,hη,one,buffer,?_⟩
  intro test slot q
  obtain ⟨C,hC,intg,err⟩:=program test slot q
  obtain ⟨P,_,intp,jets,_⟩:=baseJet test slot q
  let g:=fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)
  let fee:=∫y:Model,g y
  have positive : 0≤fee:=integral_nonneg (fun y=>mul_nonneg hC.le (Real.exp_pos _).le)
  refine ⟨1+fee,by linarith,?_⟩
  intro d hd z hz
  let slotAt:=movingCutAngularSlot G a E₁ slot d ((d^ν)) z
  let coeff:=fun j (y:Model)=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0
  let poly:=fun y:Model=>materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d
  have coefInt (j) (hj:j≤q) : Integrable (coeff j) :=
    intp.mono' (movingAngularSlot_derivative_continuous G a E₁ test slot z j).aestronglyMeasurable
      (.of_forall fun y=>jets z hz y j (by omega))
  have terms (j) (hj:j∈Finset.range (q+1)) :
      Integrable (fun y=> (d^j*(j.factorial:ℝ)⁻¹) • coeff j y) :=
    (coefInt _ (by have := Finset.mem_range.mp hj; omega)).smul _
  have ip : Integrable poly := integrable_finsetSum _ terms
  let cut:=cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ((d^ν))
  have cts : Continuous slotAt :=
    ((angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val cut
      (cutTranslatedPacketSlot_regular _ test slot _)).continuous).comp
      (show Continuous (fun y:Model=>((d,z-d•y),y)) by fun_prop)
  have errInt : Integrable (fun y=>slotAt y-poly y) :=
    (intg.const_mul (d^(q+1))).mono' (cts.aestronglyMeasurable.sub ip.aestronglyMeasurable)
      (.of_forall (err d hd z hz))
  have icut : Integrable slotAt := by
    convert errInt.add ip using 1
    funext y
    exact (sub_add_cancel (slotAt y) (poly y)).symm
  have integralPoly : (∫y,poly y)=∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*(∫y,coeff j y)) := by
    change (∫y,∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • coeff j y)=_
    rw [integral_finsetSum _ terms]
    apply Finset.sum_congr rfl
    intro j _
    simp [integral_smul,mul_assoc]
  refine ⟨icut,coefInt,?_⟩
  change ‖(∫y,slotAt y)-_‖≤_
  rw [←integralPoly,←integral_sub icut ip]
  calc
    _ ≤ ∫y,‖slotAt y-poly y‖:=norm_integral_le_integral_norm _
    _ ≤ ∫y,d^(q+1)*g y:=integral_mono errInt.norm (intg.const_mul _) (err d hd z hz)
    _ = d^(q+1)*fee:=integral_const_mul _ _
    _ ≤ (1+fee)*d^(q+1):=by nlinarith only [pow_nonneg hd.1.le (q+1)]

theorem original_integrated_spatial_remainder (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),
        Integrable (movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z) ∧
        (∀j≤q,Integrable (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)) ∧
        ‖(∫y:Model,movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z y)-
          ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖ ≤ B*d^(q+1) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_integrated_spatial_remainder G (1/2) (by norm_num) (by norm_num) a E₁ c hr inside

end FullOffsetRemainder

section PhysicalBandGaussianPlans

open Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I)

/-- The original tube pays exactly the observation width and the
ratio of that width to the power cutoff. This numerical cap records
both tests, so admission of a fixed amplitude is checkable directly. -/
def powerPlanCap (tube ν:ℝ) : ℝ:=min tube (tube^((1-ν)⁻¹))

theorem powerPlanCap_iff {tube ν d:ℝ} (ht:0<tube) (hd:0<d) (hν:ν<1) :
    d≤powerPlanCap tube ν ↔ d≤tube ∧ d/d^ν≤tube := by
  let t:=1-ν
  have hp:0<t:=sub_pos.mpr hν
  have drel:d^t=d/d^ν:=by rw [show t=1-ν from rfl,Real.rpow_sub hd,Real.rpow_one]
  constructor
  · intro bound
    obtain ⟨one,two⟩:=le_min_iff.mp bound
    have ratio:=Real.rpow_le_rpow hd.le two hp.le
    rw [Real.rpow_inv_rpow ht.le hp.ne',drel] at ratio
    exact ⟨one,ratio⟩
  · rintro ⟨one,ratio⟩
    apply le_min one
    have gain:=Real.rpow_le_rpow (Real.rpow_nonneg hd.le t) (drel.trans_le ratio) (inv_nonneg.mpr hp.le)
    rwa [Real.rpow_rpow_inv hd.le hp.ne'] at gain

/-- Choose the radius of the positive-width positions on a material
tube already purchased for the original family. The mark, angles,
center domain, Jacobian, and tensor transport stay literal data of
that same family. The new cap is bought before using any positions. -/
def powerGaussianPlan (a:I) (ν:ℝ) (small:ν<1) :
    GaussianSourcePlan (G.menu a) site index (G.centers a) (G.offsets a) (fun d:ℝ=>d^ν) := by
  let T:=(G.plan a).tube
  refine { tube:=T,cap:=powerPlanCap T.cap ν,positive:=lt_min T.positive
      (Real.rpow_pos_of_pos T.positive _),observeScale:=min_le_left _ _,cutoffScale:=?_ }
  intro d hd
  have positive:=Real.rpow_pos_of_pos hd.1 ν
  refine ⟨positive.ne',?_⟩
  rw [abs_of_nonneg (div_nonneg hd.1.le positive.le)]
  exact ((powerPlanCap_iff T.positive hd.1 small).mp hd.2).2

def powerGaussianFamily (ν:ℝ) (pos:0<ν) (small:ν<1) : SpatialGaussianFamily (site:=site) (i:=index) A I :=
  { G with radius:=fun _ d=>d^ν,plan:=fun a=>powerGaussianPlan G a ν small,
    shrink:=fun _=>gaussian_inverseRadius_tendsto
      (show Tendsto (fun d:ℝ=>d) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds) pos }

variable (ν:ℝ) (pos:0<ν) (small:ν<1)
local notation "powered" => powerGaussianFamily G ν pos small
variable (pol:∀a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The original polarization identities are on the center tube and
zero-width mark. They apply directly to the chosen power schedule. -/
def powerGaussianEnergy (a:I) : GaussianSourcePlan.EnergyAgreement (powered.plan a) (powered.measureData a) :=
  ⟨(pol a).active,(pol a).leading⟩

/-- Transport the actual chosen primitive extension. This keeps its
buffer, signed density, operator, and every raw coefficient, including
values outside the physical center window used for differentiation. -/
def powerGaussianCoefficients {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) :
    powered.Coefficients a t where
  buffer:=E₁.buffer
  openBuffer:=E₁.openBuffer
  centers:=E₁.centers
  inside:=E₁.inside
  placed:=E₁.placed
  raw:=E₁.raw
  smooth:=E₁.smooth
  marks:=E₁.marks
  density:=E₁.density
  smoothDensity:=E₁.smoothDensity
  certified:=E₁.certified
  compactCenters:=E₁.compactCenters
  compact:=E₁.compact
  contains:=E₁.contains
  definite:=E₁.definite

theorem powerGaussian_resolved (a:I) :
    (powered.mother (powerGaussianEnergy G ν pos small pol) a).resolved =
      (G.mother pol a).resolved := rfl

/-- Both tables have the same Taylor *operator* in every grade even
though their true positive-width positions use different cutoffs. -/
theorem powerGaussian_table_operator :
    (powered.table (powerGaussianEnergy G ν pos small pol)).operator=(G.table pol).operator := by
  funext k t z
  unfold MaterialPrimaryTable.operator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have same :
      ((powered.table (powerGaussianEnergy G ν pos small pol)).source z i j).toTaylor =
        ((G.table pol).source z i j).toTaylor := rfl
  rw [same]

theorem powerGaussian_position_row {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t)
    (slot:(Model×Model)⊕Option Model) (θ:Kθ) (s:ℝ) (x y:Model) :
    translatedPacketSlot (originalPositionMenu powered a (powerGaussianCoefficients G ν pos small E₁))
      slot ((θ.val,(s,x)),y) =
    translatedPacketSlot (originalPositionMenu G a E₁) slot ((θ.val,(s,x)),y) := by
  cases slot <;> rfl

theorem physical_band_radius {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    0<2*P.β/x ∧ 2*P.β/x<1 ∧ ∀ h₀:ℝ,0<h₀ →
      (Real.sqrt (h₀^x))^(2*P.β/x)=h₀^P.β ∧
      Real.sqrt (h₀^x)/(Real.sqrt (h₀^x))^(2*P.β/x)=h₀^(x/2-P.β) := by
  have gap:=P.growing_radius_exponent band
  have hx:0<x:=by linarith only [gap,P.beta_pos]
  refine ⟨div_pos (mul_pos (by norm_num) P.beta_pos) hx,(div_lt_iff₀ hx).mpr (by linarith),?_⟩
  intro h₀ hh
  have radius : (Real.sqrt (h₀^x))^(2*P.β/x)=h₀^P.β := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    field_simp [hx.ne']
    <;> ring
  exact ⟨radius,by rw [radius]; exact P.growing_radius_identity hh⟩

/-- The support of the true power cutoff is contained in the elected
source chart and its physical window at every admitted band width. -/
theorem physical_band_cutoff_fits {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (a:I) {h₀:ℝ} (hh:0<h₀) :
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d₀:{s:ℝ // 0<s}:=⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
    ∀z∈(Q.plan a).tube.centerWindow, (d₀:ℝ)∈Ioc 0 (Q.plan a).cap →
      let K:=primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((h₀^P.β)•y)) z d₀
      K⊆(site.chart index).target ∧ (site.chart index).symm '' K⊆site.window index := by
  intro Q d₀ z hz hd K
  have matches : (Q.radius a d₀)=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  have s:=(Q.plan a).cutoffScale _ hd
  rw [matches] at s
  have full : K⊆CenteredGaussianMenu.sourceInterior site index :=
    (Q.plan a).tube.cutoff_body (G.menu a).cutoff subset_union_left z hz d₀ s.1 s.2
  exact ⟨fun v hv=>(interior_subset (full hv)).1,by rintro _ ⟨v,hv,rfl⟩; exact (interior_subset (full hv)).2⟩

/-- The quantity handed to the native growing-material constructor is
exactly the preselected h^β for the given band. The reference family
provides the stationary input, while this plan supplies both actual
positive-width fields, with its own cap and center window. -/
theorem physical_band_growing_material {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) {h₀:ℝ} (hh:0<h₀) :
    let exponent:=2*P.β/x
    let Q:=powerGaussianFamily G exponent (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d₀:{s:ℝ // 0<s}:=⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
    let r₀:{s:ℝ // 0<s}:=⟨h₀^P.β,Real.rpow_pos_of_pos hh _⟩
    ∀(z:Model) (hd:(d₀:ℝ)∈Ioc 0 (Q.plan a).cap) (hz:z∈(Q.plan a).tube.centerWindow)
      (hbuf:((d₀:ℝ),z)∈E₁.buffer) (θ:Kθ)
      (fit:primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((r₀:ℝ)•y)) z d₀⊆(site.chart index).target)
      (win:(site.chart index).symm '' primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((r₀:ℝ)•y)) z d₀⊆site.window index),
      growingPrimary_material (E₁.raw (θ.val,((d₀:ℝ),z))) (G.menu a).cutoff (G.menu a).compactCutoff
        (G.menu a).regularCutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi site index
        z d₀ r₀ fit win = (Q.plan a).selected d₀ hd z hz θ := by
  intro exponent Q d₀ r₀ z hd hz hbuf θ fit win
  let E' := powerGaussianCoefficients G exponent (physical_band_radius P band).1
    (physical_band_radius P band).2.1 E₁
  exact Q.growingMaterial_eq_selected E' hd hz hbuf θ r₀
    ((physical_band_radius P band).2.2 h₀ hh).1.symm fit win

/-- Quantitative all-offset remainder at the actual spatial band width.
The cutoff argument is literally h^β in the new family. Its zeroth
material data, hence the Taylor coefficients on the right, are the
original full resolved readings. -/
theorem physical_band_integrated_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r)
    (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
      ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀z∈closedBall c (r/2),
        let d₀:=Real.sqrt (h₀^x)
        Integrable (movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) z) ∧
        ‖(∫y:Model,movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) z y)-
          ∑j∈Finset.range (q+1),d₀^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖
            ≤ B*h₀^(x*(q+1:ℕ)/2) := by
  intro ν Q E'
  have posν:0<ν:=(physical_band_radius P band).1
  have hiν:ν<1:=(physical_band_radius P band).2.1
  obtain ⟨u,hu,_,buffer,priced⟩:=power_integrated_spatial_remainder Q ν posν hiν a E' c hr inside
  let η:=min u (Q.plan a).cap
  refine ⟨η,lt_min hu (Q.plan a).positive,min_le_right _ _,
    fun d hd z hz=>buffer d (hd.trans (min_le_left _ _)) z hz,?_⟩
  intro test slot q
  obtain ⟨B,hB,fee⟩:=priced test slot q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below z hz d₀
  have hd: d₀∈Ioc (0:ℝ) u:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),below.trans (min_le_left _ _)⟩
  obtain ⟨ic,_,bound⟩:=fee d₀ hd z hz
  have matches : d₀^ν=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  rw [matches] at ic bound
  have same (y:Model) : movingAngularSlot Q a E' slot z y=movingAngularSlot G a E₁ slot z y := by
    funext d
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν hiν E₁ slot θ d (z-d•y) y
  simp_rw [same] at bound
  have power : d₀^(q+1)=h₀^(x*(q+1:ℕ)/2) := by
    dsimp [d₀]
    rw [←Real.rpow_natCast _ (q+1),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  rw [power] at bound
  exact ⟨ic,bound⟩

end PhysicalBandGaussianPlans

section ReachedBandPositions

open Endpoint GaussianPrimary MeasureTheory Metric IsManifold CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- A physical band uses its prescribed cutoff h^β and the single
global target history with the previously fixed scalar C. The two
global positions and their Hermitian tensor are those of this band's
actual plan. Its cap and the positivity cap are intersected before
testing the already given physical scale. -/
theorem ReachedGaussianPartition.sharedTargets_band_positions
    (order p:ℕ) (C:ℝ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {s:ℝ}
    (band:s=blockExponent stage ∨ s=blockExponent stage+2*P.β) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    let ν:=2*P.β/s
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) ν (physical_band_radius P band).1
      (physical_band_radius P band).2.1
    (∀i a (z:(N i).domain),z.val∈K i →
      0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀i,((Q i).table (powerGaussianEnergy (G i) ν (physical_band_radius P band).1
      (physical_band_radius P band).2.1 (E₀.energy R order i))).operator=(E₀.table R order i).operator) ∧
    ∃η>0,η≤1 ∧ (∀ i a, η≤((Q i).plan a).cap) ∧
      ∀ h₀:ℝ,0<h₀→Real.sqrt (h₀^s)≤η →
      ∀ (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (x:(N i).domain),x.val∈K i →
      let d₀:=Real.sqrt (h₀^s)
      let μ₀:=∑k:Fin (p+1),d₀^k.val*(stages k.val).intensities R E₀ k.val C i x
        ((G i).labels x a).1 ((G i).labels x a).2
      let e:=site.chart (owner i.val)
      let plan:=(Q i).plan a
      let V:=plan.family d₀ x.val
      let α:=E₀.amplitude R i
      let pair:=(materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight (fun _=>μ₀)
      0<μ₀ ∧ (Q i).radius a d₀=h₀^P.β ∧ d₀/(Q i).radius a d₀=h₀^(s/2-P.β) ∧
      ∀θ y u v,let z:=x.val+d₀•y
        let m:=((G i).menu a).mark θ (d₀,x.val)
        let c:=m.chartAmplitude ((G i).menu a).cutoff ((G i).menu a).coordinate
          ((G i).menu a).grade ((G i).menu a).multi true
        z∈e.target →
        pair.realPosition θ (e.symm z)=Real.sqrt μ₀ • (α (e.symm z) • V.realPosition θ (e.symm z)) ∧
        pair.imagPosition θ (e.symm z)=Real.sqrt μ₀ • (α (e.symm z) • V.imagPosition θ (e.symm z)) ∧
        pair.chartMean e θ z u v=μ₀*spatialAmplitudeKernel m.frequency
          (c false (h₀^P.β)) (c true (h₀^P.β)) d₀ y (α (e.symm z)) (fderiv ℝ (α∘(e.symm:Model→M)) z) u v := by
  classical
  intro N G stages K ν Q leading
  refine ⟨fun i=>powerGaussian_table_operator (G i) ν (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (E₀.energy R order i),?_⟩
  obtain ⟨u,hu,one,_,density⟩:=E₀.sharedTargets_positive_of_initial R order C leading p
  have small : ∀ᶠ d in 𝓝[>] (0:ℝ),∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,d<((Q i).plan a).cap :=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>
      (eventually_lt_nhds ((Q i).plan a).positive).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ),0<d := self_mem_nhdsWithin
  obtain ⟨u',hu',prices⟩:=(pos.and small).exists
  let η:=min u u'
  have cap (i:↥E₀.labels) (a:Fin (R i.val).packet.count) : η≤((Q i).plan a).cap :=
    (min_le_right _ _).trans (prices i a).le
  refine ⟨η,lt_min hu hu',(min_le_left _ _).trans one,cap,?_⟩
  intro h₀ hh below i a x hx d₀ μ₀ e plan V α pair
  have dd : 0<d₀:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have paid : d₀∈Ioc (0:ℝ) plan.cap:=⟨dd,below.trans (cap i a)⟩
  have occupied : x.val∈plan.tube.centerWindow:=plan.tube.centers (subset_closure x.property)
  have positive : 0<μ₀:=density d₀ ⟨dd.le,below.trans (min_le_left _ _)⟩ i a x hx
  have matches:=(physical_band_radius P band).2.2 h₀ hh
  refine ⟨positive,matches.1,matches.2,?_⟩
  intro θ y u v z m c hit
  refine ⟨rfl,rfl,?_⟩
  let masked:=materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1
  have law₀:=masked.chartMean_reweight (fun _=>μ₀) (fun _=>positive.le) e θ z
  change pair.chartMean e θ z u v=μ₀*_
  rw [law₀]
  apply congrArg (μ₀*·)
  have native:=materialAmplitudePrimary_gaussian plan α ((E₀.amplitude_data R).1 i).1 paid occupied θ y u v hit
  change masked.chartMean e θ z u v=spatialAmplitudeKernel m.frequency
    (c false ((Q i).radius a d₀)) (c true ((Q i).radius a d₀)) d₀ y (α (e.symm z)) _ u v at native
  rw [show (Q i).radius a d₀=h₀^P.β from matches.1] at native
  exact native

end ReachedBandPositions

section MixedCutoffDerivativeBounds

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The whole ambient derivative is restricted to constant inverse
radius by one affine inclusion of norm at most one. -/
private theorem power_cut_gram_mixed (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1→menu.cutoff y=1) (u v:Model) (order q:ℕ) :
    ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (packetCutGram menu u v (d^ν)-menu.fullSlot u v) (p,y)‖
        ≤ d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  let H:=fun w:(ℝ×P)×Model=>(menu.mark w.1.2).windowDifference menu.cutoff menu.coordinate
    menu.grade menu.powers u v w.1.1 w.2
  let L:P×Model→L[ℝ](ℝ×P)×Model:=
    ((0:P×Model→L[ℝ]ℝ).prod (ContinuousLinearMap.fst ℝ P Model)).prod (ContinuousLinearMap.snd ℝ P Model)
  have nL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(((0:ℝ),x.1),x.2)‖≤1*‖x‖
    simp [Prod.norm_def]
  have eq (ρ:ℝ) (x:P×Model) : (((ρ,(0:P)),(0:Model))+L x)=((ρ,x.1),x.2) := by simp [L]
  have diff (ρ:ℝ) :
      (fun x:P×Model=>H (((ρ,(0:P)),(0:Model))+L x))=packetCutGram menu u v ρ-menu.fullSlot u v := by
    funext x
    rw [eq]
    simp [H,PolynomialMark.windowDifference,GrowingPrimaryMenu.fullSlot,packetCutGram,PolynomialMark.cutSlot,
      PolynomialMark.chartAmplitude,flat 0 (by simp),mul_sub]
  obtain ⟨B,hB,_,⟨f,sf,equal⟩,_,bound⟩ := finite_polynomial_growing_tail menu.mark menu.smoothMark menu.cutoff
    menu.compactCutoff menu.smoothCutoff flat menu.coordinate menu.grade menu.powers u v
    menu.parameters menu.compactParameters menu.positive menu.coercive order (gaussianEscapeOrder ν q)
  refine ⟨B,hB,?_⟩
  intro d hd p hp y j hj
  let ρ:=d^ν
  let base:=( (ρ,(0:P)),(0:Model))
  let hit:=((ρ,p),y)
  have loc : H=ᶠ[𝓝 hit] f:=equal ρ p hp y
  have atPoint : base+L (p,y)=hit:=eq _ _
  have near : (fun x:P×Model=>H (base+L x))=ᶠ[𝓝 (p,y)] (fun x=>f (base+L x)) := by
    have h: Tendsto (fun x:P×Model=>base+L x) (𝓝 (p,y)) (𝓝 hit):=
      atPoint ▸ (continuous_const.add L.continuous).continuousAt.tendsto
    exact loc.comp_tendsto h
  rw [←diff ρ,(near.iteratedFDeriv ℝ j).eq_of_nhds]
  apply (material_affine_slice_bound f sf base L nL _ j).trans
  rw [atPoint,←(loc.iteratedFDeriv ℝ j).eq_of_nhds]
  have b:=bound (h:=d) (ν:=ν) hd hν.le p hp y j hj
  exact b.trans (mul_le_mul_of_nonneg_right (radius_power_gain hν hd q) (by positivity))

/-- Full joint angle/width/center/offset derivatives of the cutoff
error have arbitrary gain. For the mixed position slot the proof
takes one more joint derivative of the actual synthetic mass row. -/
theorem power_cut_packet_mixed (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1→menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) :
    ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot) (p,y)‖
        ≤ d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  cases slot with
  | inl uv => exact power_cut_gram_mixed ν hν menu flat uv.1 uv.2 order q
  | inr dir =>
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    let M₀:=positionMassMenu menu ξ
    have one:ξ w=1:=by simp [w,ξ,Module.Basis.coord_apply]
    have full : M₀.fullSlot w w=positionMassDensity menu:=mass_slot menu ξ w one
    have cut (s:ℝ):packetCutGram M₀ w w s=packetCutMass menu s:=gram_cut_mass menu test s
    cases dir with
    | none =>
      change ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j (packetCutMass menu (d^ν)-positionMassDensity menu) (p,y)‖≤_
      simp_rw [←cut,←full]
      exact power_cut_gram_mixed ν hν M₀ flat w w order q
    | some u =>
      obtain ⟨B,hB,bd⟩:=power_cut_gram_mixed ν hν M₀ flat w w (order+1) q
      let V:P×Model:=(0,u)
      refine ⟨(1+‖V‖)*B,mul_pos (by positivity) hB,?_⟩
      intro d hd p hp y j hj
      let A₀:=packetCutGram M₀ w w (d^ν)
      let B₀:=M₀.fullSlot w w
      let H₀:=A₀-B₀
      have sa:ContDiff ℝ ∞ A₀:=packetCutGram_regular _ _ _ _
      have sb:ContDiff ℝ ∞ B₀:=M₀.fullSlot_smooth w w
      have sf:ContDiff ℝ ∞ H₀:=sa.sub sb
      have eq : cutTranslatedPacketSlot menu (.inr (some u)) (d^ν)-translatedPacketSlot menu (.inr (some u))=
          fun x=>(fderiv ℝ H₀ x) V := by
        funext x
        change (fderiv ℝ (packetCutMass menu (d^ν)) x) V-(fderiv ℝ (positionMassDensity menu) x) V=_
        rw [←cut,←full,show fderiv ℝ H₀ x=fderiv ℝ A₀ x-fderiv ℝ B₀ x from
          fderiv_sub (sa.differentiable (by simp) x) (sb.differentiable (by simp) x)]
        rfl
      have atp:ContDiffAt ℝ j (fderiv ℝ H₀) (p,y):=
        ((sf.fderiv_right (m:=∞) (by simp)).contDiffAt).of_le (by simp)
      rw [eq]
      apply (norm_iteratedFDeriv_clm_apply_const (c:=V) atp le_rfl).trans
      rw [norm_iteratedFDeriv_fderiv]
      have m:=mul_le_mul_of_nonneg_left (bd d hd p hp y (j+1) (by omega)) (norm_nonneg V)
      apply m.trans
      have pos : 0≤d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)):=by positivity
      change ‖V‖*(d^q*(B*_))≤d^q*((1+‖V‖)*B*_)
      nlinarith only [pos]

end MixedCutoffDerivativeBounds

section FixedGaussianPrice

open Endpoint GaussianPrimary CriticalEmbedding.Convergence Metric

/-- Width, scalar weight, frequency, the two Hessian forms, and the
two original ground positions on one physical sheet. -/
abbrev GroundParameterSpace (n:ℕ) :=
  (ℝ×ℝ) × (StrongDual ℝ (CriticalEmbedding.E n) ×
    (ChartForm (CriticalEmbedding.E n) × (ChartForm (CriticalEmbedding.E n) ×
      (CriticalEmbedding.E (criticalDim n) × CriticalEmbedding.E (criticalDim n)))))

private def parameterMark (p:GroundParameterSpace n) : PolynomialMark (Fin 1) n (criticalDim n) :=
  ⟨p.1.1,p.1.2,p.2.1,p.2.2.1,p.2.2.2.1,fun _=>p.2.2.2.2.1,fun _=>p.2.2.2.2.2⟩

def groundParameterBody (n:ℕ) (rate cap:ℝ) : Set (GroundParameterSpace n) :=
  closedBall 0 (max 1 cap) ∩ ⋂ y:CriticalEmbedding.E n,
    {p | rate*‖y‖^2≤(parameterMark p).damping y y}

private theorem groundParameterBody_compact (rate cap:ℝ) :
    IsCompact (groundParameterBody n rate cap) := by
  apply (isCompact_closedBall _ _).inter_right
  apply isClosed_iInter
  intro y
  apply isClosed_le continuous_const
  change Continuous (fun p:GroundParameterSpace n=>p.2.2.1 y y)
  fun_prop

/-- This fixed menu can be bought before selecting the material
parameters. Its subset is defined by the same least quadratic damping
and the same size bound for the two Hessians and ground vectors. -/
def physicalGroundCutoff (n:ℕ) : CriticalEmbedding.E n→ℝ :=
  (⟨1,2,one_pos,by norm_num⟩:ContDiffBump (0:CriticalEmbedding.E n))

def groundParameterMenu (n:ℕ) (rate cap:ℝ) (positive:0<rate) :
    GrowingPrimaryMenu (Fin 1) (GroundParameterSpace n) n where
  mark := parameterMark
  smoothMark := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [parameterMark] <;> first | fun_prop | intro j; fun_prop
  cutoff := physicalGroundCutoff n
  compactCutoff := (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:CriticalEmbedding.E n)).hasCompactSupport
  smoothCutoff := (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:CriticalEmbedding.E n)).contDiff
  coordinate k := (ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  grade := fun _=>0
  powers := fun _ _=>0
  parameters := groundParameterBody n rate cap
  compactParameters := groundParameterBody_compact rate cap
  dampingFloor := rate
  positive := positive
  coercive := fun p hp y=>(Set.mem_iInter.mp hp.2 y)

private theorem groundParameterMenu_plateau (rate cap:ℝ) (positive:0<rate) :
    ∀ y:Model,‖y‖<1→(groundParameterMenu n rate cap positive).cutoff y=1 := by
  let cut:ContDiffBump (0:Model):=⟨1,2,one_pos,by norm_num⟩
  intro y hy
  apply cut.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall,dist_zero_right] using hy.le

/-- All marks in the compact physical parameter set share one
prefactor for the uncut spatial reader and the full growing-cut error.
The offset and the positive width are quantified after that prefactor. -/
theorem ground_parameter_slot_prices (rate cap:ℝ) (positive:0<rate)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) :
    let menu:=groundParameterMenu n rate cap positive
    ∃B>0,∀ p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖≤B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,
        ‖iteratedFDeriv ℝ j (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot) (p,y)‖≤
          d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro menu
  have flat:=groundParameterMenu_plateau (n:=n) rate cap positive
  have unc:∃A>0,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖≤A*Real.exp (-(rate/2)*‖y‖^2):=by
    cases slot with
    | inl uv => exact menu.fullSlot_mixed_price flat uv.1 uv.2 order
    | inr dir => exact (positionMassRead_price menu flat test dir order).2
  obtain ⟨A,hA,full⟩:=unc
  obtain ⟨B,hB,cut⟩:=power_cut_packet_mixed ν posν menu flat test slot order q
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro p hp y j hj
  refine ⟨(full p hp y j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),?_⟩
  intro d hd
  exact (cut d hd p hp y j hj).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (pow_nonneg hd.1.le _))

/-- The constant depends only on the ambient dimensions, the common
quadratic floor and value bound, the band, and the requested orders. -/
def groundParameterPrice (rate cap:ℝ) (positive:0<rate) (ν:ℝ) (posν:0<ν)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) : ℝ :=
  (ground_parameter_slot_prices rate cap positive ν posν test slot order q).choose

private theorem ground_composite_jet_on {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:Y→Z) (g:X→Y) (x:X) (N k:ℕ) (hk:k≤N)
    {O:Set Y} {U:Set X} (openO:IsOpen O) (openU:IsOpen U) (hx:x∈U)
    (maps:MapsTo g U O) (sf:ContDiffOn ℝ ∞ f O) (sg:ContDiffOn ℝ ∞ g U) {v A L:ℝ} (hv:0<v) (hL:1≤L)
    (outer:∀j≤k,‖iteratedFDeriv ℝ j f (g x)‖≤A)
    (innerB:∀j,1≤j→j≤k→v^j*‖iteratedFDeriv ℝ j g x‖≤L) :
    v^k*‖iteratedFDeriv ℝ k (f∘g) x‖≤(N.factorial:ℝ)*A*L^N := by
  have hA:0≤A:=(norm_nonneg _).trans (outer 0 (Nat.zero_le _))
  have o (j:ℕ) (hj:j≤k):‖iteratedFDerivWithin ℝ j f O (g x)‖≤A:=by
    simpa only [iteratedFDerivWithin_of_isOpen j openO (maps hx)] using outer j hj
  have innerCost (j:ℕ) (first:1≤j) (hj:j≤k):
      ‖iteratedFDerivWithin ℝ j g U x‖≤(L/v)^j:=by
    rw [iteratedFDerivWithin_of_isOpen j openU hx,div_pow]
    apply (le_div_iff₀ (pow_pos hv _)).mpr
    rw [mul_comm]
    exact (innerB j first hj).trans (by simpa only [pow_one] using pow_le_pow_right₀ hL first)
  have chain:=norm_iteratedFDerivWithin_comp_le sf sg (n:=k) (by simp)
    openO.uniqueDiffOn openU.uniqueDiffOn maps hx o innerCost
  rw [iteratedFDerivWithin_of_isOpen k openU hx] at chain
  calc
    _ ≤ v^k*((k.factorial:ℝ)*A*(L/v)^k):=
      mul_le_mul_of_nonneg_left chain (pow_nonneg hv.le _)
    _ = (k.factorial:ℝ)*A*L^k:=by rw [div_pow]; field_simp [hv.ne'] <;> ring
    _ ≤ _:=mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hA)
      (pow_le_pow_right₀ hL hk) (pow_nonneg (zero_le_one.trans hL) _)
      (mul_nonneg (Nat.cast_nonneg _) hA)

private theorem ground_composite_jet {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:Y→Z) (g:X→Y) (x:X) (N k:ℕ) (hk:k≤N)
    (sf:ContDiff ℝ ∞ f) (sg:ContDiff ℝ ∞ g) {v A L:ℝ} (hv:0<v) (hL:1≤L)
    (outer:∀j≤k,‖iteratedFDeriv ℝ j f (g x)‖≤A)
    (innerB:∀j,1≤j→j≤k→v^j*‖iteratedFDeriv ℝ j g x‖≤L) :
    v^k*‖iteratedFDeriv ℝ k (f∘g) x‖≤(N.factorial:ℝ)*A*L^N :=
  ground_composite_jet_on f g x N k hk isOpen_univ isOpen_univ (mem_univ x)
    (fun _ _=>mem_univ _) sf.contDiffOn sg.contDiffOn hv hL outer innerB


section ScalarSheetPrices
open Endpoint Metric CriticalEmbedding.Convergence Convergence.Smoothing Correction.Phase1
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m₀:ℕ}

/-- Columns, coordinate read, partition mask, and guard of each elected label. -/
abbrev MaterialSelectorHost (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n m:ℕ) :=
  Fin m→(Fin m→V)×((V→L[ℝ]CriticalEmbedding.E n)×(ℝ×ℝ))

private def sheetVector (a:Fin m₀) (p:MaterialSelectorHost V n m₀) (j:Fin m₀) : Model :=
  (p a).2.1 ((p a).1 j)

private theorem sheetVector_smooth (a j:Fin m₀) :
    ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>sheetVector a p j) := by
  have read:ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>(p a).2.1):=by fun_prop
  have col:ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>(p a).1 j):=by fun_prop
  exact read.clm_apply col

private def sheetSigned (a:Fin m₀) : Set (MaterialSelectorHost V n m₀) :=
  {p | ∀u:Model,u≠0→∃j,0<inner ℝ (sheetVector a p j) u}

private theorem sheetSigned_open (a:Fin m₀) : IsOpen (sheetSigned (n:=n) (V:=V) a) := by
  letI : Nonempty (Fin m₀):=⟨a⟩
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨W,op,here,_,_,_,_,_,signed⟩:=exists_nativeMean_signed_window univ isOpen_univ
    (sheetVector (n:=n) (V:=V) a) (fun j=>(sheetVector_smooth a j).contDiffOn)
    p (mem_univ p) hp
  exact Filter.mem_of_superset (op.mem_nhds here) (fun z hz=>signed z hz)

def materialSelectorBody (a:Fin m₀) (M₀ γ:ℝ) : Set (MaterialSelectorHost V n m₀) :=
  {p | ‖p‖≤M₀ ∧ ∀u:Model,‖u‖=1→∃j,γ≤inner ℝ (sheetVector a p j) u}

private theorem materialSelectorBody_compact (a:Fin m₀) (M₀ γ:ℝ) :
    IsCompact (materialSelectorBody (n:=n) (V:=V) a M₀ γ) := by
  classical
  let margins:Set (MaterialSelectorHost V n m₀):=
    ⋂u:{w:Model//‖w‖=1},⋃j:Fin m₀,{p | γ≤inner ℝ (sheetVector a p j) u.val}
  have closed:IsClosed margins:=isClosed_iInter fun u=>isClosed_iUnion_of_finite fun j=>
    isClosed_le continuous_const ((sheetVector_smooth a j).continuous.inner continuous_const)
  have same:materialSelectorBody a M₀ γ=closedBall (0:MaterialSelectorHost V n m₀) M₀∩margins:=by
    ext p
    simp only [materialSelectorBody,margins,mem_setOf_eq,mem_inter_iff,mem_closedBall,
      dist_zero_right,mem_iInter,mem_iUnion,Subtype.forall]
  rw [same]
  exact (isCompact_closedBall _ _).inter_right closed

private theorem materialSelectorBody_signed (a:Fin m₀) (M₀ γ:ℝ) (pos:0<γ) :
    materialSelectorBody (n:=n) (V:=V) a M₀ γ⊆sheetSigned a := by
  intro p hp u hu
  have h:0<‖u‖:=norm_pos_iff.mpr hu
  have unit:‖‖u‖⁻¹ • u‖=1:=by
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),h.ne']
  obtain ⟨j,hj⟩:=hp.2 _ unit
  have hit:0<‖u‖⁻¹*inner ℝ (sheetVector a p j) u:=by
    simpa only [real_inner_smul_right] using pos.trans_le hj
  by_contra! no
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h).le (no j))) hit

/-- Linear evaluation on the leading scalar and the target covector
gives precisely the weight of this individual source in the mean equation. -/
def materialSheetReader (a:Fin m₀) (p:MaterialSelectorHost V n m₀) : ℝ×V→L[ℝ]ℝ :=
  (nativeMeanOffset (sheetVector a) (fun w=>(w a).2.2.2) a p) • ContinuousLinearMap.fst ℝ ℝ V +
  (nativeMeanResponse (sheetVector a) (fun w=>(w a).2.2.1) (fun w=>(w a).2.1) a p).comp
    (ContinuousLinearMap.snd ℝ ℝ V)

private theorem materialSheetReader_smooth (a:Fin m₀) :
    ContDiffOn ℝ ∞ (materialSheetReader (V:=V) (n:=n) a) (sheetSigned a) := by
  letI : Nonempty (Fin m₀):=⟨a⟩
  have op:=sheetSigned_open (V:=V) (n:=n) a
  have sign:∀ z∈sheetSigned (V:=V) (n:=n) a,∀u:Model,u≠0→∃j,0<inner ℝ (sheetVector a z j) u:=
    fun _ hz=>hz
  have reg:=fun j=>((sheetVector_smooth (V:=V) (n:=n) a j).contDiffOn : ContDiffOn ℝ ∞ _ (sheetSigned a))
  have off:=nativeMeanOffset_smoothOn _ op _ (fun w=>(w a).2.2.2) reg (by fun_prop) sign a
  have res:=nativeMeanResponse_smoothOn _ op _ (fun w=>(w a).2.2.1) (fun w=>(w a).2.1)
    reg (by fun_prop) (by fun_prop) sign a
  exact (off.smul contDiffOn_const).add (res.clm_comp contDiffOn_const)

private theorem exists_material_sheet_jet_fee (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n m:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) :
    ∃A>0,∀a:Fin m,∀k≤J,∀p∈materialSelectorBody (V:=V) (n:=n) a M₀ γ,
       ‖iteratedFDeriv ℝ k (materialSheetReader a) p‖≤A := by
  obtain ⟨A,non,price⟩:=exists_compact_coefficient_jet_price
    (fun a:Fin m=>materialSelectorBody (V:=V) (n:=n) a M₀ γ)
    (fun a=>materialSelectorBody_compact a M₀ γ) (fun a=>materialSheetReader a)
    (fun a p hp=>(materialSheetReader_smooth a).contDiffAt
      ((sheetSigned_open a).mem_nhds (materialSelectorBody_signed a M₀ γ positive hp))) 0 J
  refine ⟨A+1,by linarith,?_⟩
  intro a k hk p hp
  have bound:‖iteratedFDeriv ℝ k (materialSheetReader a) p‖≤A:=by
    simpa only [Nat.add_zero] using price a k hk p hp
  exact bound.trans (by linarith)

def materialSheetJetFee (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n m:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) : ℝ :=
  (exists_material_sheet_jet_fee V n m M₀ γ positive J).choose

/-- A single early compact configuration price pays each scalar source.
The later target enters linearly, including at positive grades where the
leading scalar is zero. -/
theorem material_sheet_weight_jets (a:Fin m₀) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ)
    {U Z:Set Model} (op:IsOpen U) (inside:Z⊆U) (raw:Model→MaterialSelectorHost V n m₀)
    (regular:ContDiffOn ℝ ∞ raw U) (body:MapsTo raw U (materialSelectorBody a M₀ γ))
    (v:{s:ℝ//0<s}) (slow targetFee base:ℝ) (one:1≤slow)
    (rawFee:WeightedJetBound J v Z raw slow)
    (target:Model→V) (smooth:ContDiffOn ℝ ∞ target U)
    (paid:WeightedJetBound J v Z target targetFee) :
    WeightedJetBound J v Z (fun z=>materialSheetReader a (raw z) (base,target z))
      (2^J*((J.factorial:ℝ)*materialSheetJetFee V n m₀ M₀ γ positive J*slow^J)*
       max ‖base‖ targetFee) := by
  let A:=materialSheetJetFee V n m₀ M₀ γ positive J
  have price:=(exists_material_sheet_jet_fee V n m₀ M₀ γ positive J).choose_spec
  have Apos:0<A:=price.1
  have slowNN:0≤slow:=zero_le_one.trans one
  have into:MapsTo raw U (sheetSigned a):=fun z hz=>materialSelectorBody_signed a M₀ γ positive (body hz)
  have rd:WeightedJetBound J v Z (materialSheetReader a ∘ raw) ((J.factorial:ℝ)*A*slow^J):=by
    refine ⟨by positivity,?_⟩
    intro k hk x hx
    exact ground_composite_jet_on _ _ x J k hk (sheetSigned_open a) op (inside hx) into
      (materialSheetReader_smooth a) regular v.property one
      (fun j hj=>price.2 a j (hj.trans hk) _ (body (inside hx)))
      (fun j _ hj=>rawFee.2 j (hj.trans hk) x hx)
  exact weighted_jet_apply (materialSheetReader a ∘ raw) (fun z=>(base,target z)) op
    ((materialSheetReader_smooth a).comp regular into) (contDiffOn_const.prodMk smooth) inside v J rd
    (weighted_jet_pair (fun _:Model=>base) target op contDiffOn_const smooth inside v J
      (weighted_jet_constant base Z v J) paid)


/-- The finite early label bound pays every active subset, even though
the chosen subset and its enumeration first appear in the reached room. -/
def materialSheetPrice (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n maxCount:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) : ℝ :=
  ∑m∈Finset.range (maxCount+1),materialSheetJetFee V n m M₀ γ positive J

theorem materialSheetJetFee_le (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n maxCount m:ℕ) (hm:m≤maxCount) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) :
    materialSheetJetFee V n m M₀ γ positive J≤materialSheetPrice V n maxCount M₀ γ positive J := by
  exact Finset.single_le_sum
    (f:=fun k=>materialSheetJetFee V n k M₀ γ positive J)
    (fun k _=>(exists_material_sheet_jet_fee V n k M₀ γ positive J).choose_spec.1.le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- Apply a common kernel-coordinate change to the reader of each
original sheet. The covectors, mask, guard and enumeration stay fixed. -/
def materialReaderCoordinates (A:Model≃L[ℝ]Model) (p:MaterialSelectorHost V n m₀) :
    MaterialSelectorHost V n m₀ :=
  fun a=>((p a).1,A.toContinuousLinearMap.comp (p a).2.1,(p a).2.2)

end ScalarSheetPrices

/-- Pull both the uncut tensor and its growing-cut remainder through
one joint parameter map at the original offset. Only positive-order
derivatives of the map enter the prefactor. Its output norm and
quadratic damping decide membership in the preselected compact set. -/
theorem ground_parameter_price_comp {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rate cap:ℝ) (positive:0<rate) (ν:ℝ) (posν:0<ν)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (pull:X→GroundParameterSpace n×Model) (smooth:ContDiff ℝ ∞ pull)
    (x:X) (v L:ℝ) (hv:0<v) (one:1≤L)
    (member:(pull x).1∈(groundParameterMenu n rate cap positive).parameters)
    (jets:∀j,1≤j→j≤N→v^j*‖iteratedFDeriv ℝ j pull x‖≤L) :
    let menu:=groundParameterMenu n rate cap positive
    let B:=(N.factorial:ℝ)*groundParameterPrice rate cap positive ν posν test slot N q*L^N
    ∀k≤N,v^k*‖iteratedFDeriv ℝ k ((translatedPacketSlot menu slot)∘pull) x‖≤
        B*Real.exp (-(rate/2)*‖(pull x).2‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,v^k*‖iteratedFDeriv ℝ k
        ((cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot)∘pull) x‖≤
        d^q*(B*Real.exp (-(rate/2)*‖(pull x).2‖^2)) := by
  intro menu B k hk
  have w:=(ground_parameter_slot_prices rate cap positive ν posν test slot N q).choose_spec.2
    (pull x).1 member (pull x).2
  have flat:=groundParameterMenu_plateau (n:=n) rate cap positive
  have full:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    cases slot with
    | inl uv=>exact menu.fullSlot_smooth uv.1 uv.2
    | inr dir=>exact (positionMassRead_price menu flat test dir N).1
  have innerB:=fun j h hj=>jets j h (le_trans hj hk)
  constructor
  · have est:=ground_composite_jet _ pull x N k hk full smooth hv one
      (fun j hj=>(w j (hj.trans hk)).1) innerB
    exact est.trans_eq (by dsimp [B,groundParameterPrice];ring)
  · intro d hd
    have cut:ContDiff ℝ ∞ (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot):=
      (cutTranslatedPacketSlot_regular menu test slot (d^ν)).sub full
    have est:=ground_composite_jet _ pull x N k hk cut smooth hv one
      (fun j hj=>(w j (hj.trans hk)).2 d hd) innerB
    exact est.trans_eq (by dsimp [B,groundParameterPrice];ring)

/-- Coordinates of an actual signed mark in the fixed parameter set.
The normalizing factor acts only on the scalar weight. -/
def normalizedGroundParameter (gain:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n)) : GroundParameterSpace n :=
  ((mark.width,mark.weight/gain),mark.frequency,mark.damping,mark.chirp,mark.realCoeff 0,mark.imagCoeff 0)

private theorem normalizedGroundParameter_mark (gain:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n)) :
    parameterMark (normalizedGroundParameter gain mark)={mark with weight:=mark.weight/gain} := by
  have re:(fun _:Fin 1=>mark.realCoeff 0)=mark.realCoeff:=by
    funext j
    rw [Subsingleton.elim j 0]
  have im:(fun _:Fin 1=>mark.imagCoeff 0)=mark.imagCoeff:=by
    funext j
    rw [Subsingleton.elim j 0]
  cases mark
  dsimp only [normalizedGroundParameter,parameterMark] at re im ⊢
  rw [re,im]

theorem normalizedGroundParameter_mem (gain rate cap:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n))
    (positive:0<gain) (w:|mark.width|≤1) (density:|mark.weight|≤gain)
    (value:‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤cap)
    (floor:∀y:Model,rate*‖y‖^2≤mark.damping y y) :
    normalizedGroundParameter gain mark∈groundParameterBody n rate cap := by
  refine ⟨?_,Set.mem_iInter.mpr floor⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have h:|mark.weight/gain|≤1:=by
    rw [abs_div,abs_of_pos positive,div_le_one positive]
    exact density
  change max (max ‖mark.width‖ ‖mark.weight/gain‖) _≤max 1 cap
  exact max_le (le_trans (max_le (by simpa only [Real.norm_eq_abs] using w)
    (by simpa only [Real.norm_eq_abs] using h)) (le_max_left _ _)) (value.trans (le_max_right _ _))

private theorem normalized_parameter_smooth {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m:X→PolynomialMark (Fin 1) n (criticalDim n)) (sm:PolynomialMarkSmooth m) (gain:ℝ) :
    ContDiff ℝ ∞ (fun p=>normalizedGroundParameter gain (m p)) :=
  (sm.width.prodMk (sm.weight.div_const gain)).prodMk
    (sm.frequency.prodMk (sm.damping.prodMk (sm.chirp.prodMk ((sm.realCoeff 0).prodMk (sm.imagCoeff 0)))))

/-- A true original slot, either uncut or growing, is linear in the
signed density. The mixed slot differentiates the offset at fixed
parameters, so the normalization contributes no extra offset derivative. -/
theorem ground_parameter_cut_slot {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate cap:ℝ) (pos:0<rate) (gain:ℝ) (hp:0<gain)
    (cut:A.cutoff=(groundParameterMenu n rate cap pos).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate cap pos).coordinate)
    (levels:A.grade=(groundParameterMenu n rate cap pos).grade)
    (powers:A.powers=(groundParameterMenu n rate cap pos).powers)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (b:ℝ) (x:X) (y:Model) :
    let menu:=groundParameterMenu n rate cap pos
    let h:=normalizedGroundParameter gain (A.mark x)
    cutTranslatedPacketSlot A slot b (x,y)=gain*cutTranslatedPacketSlot menu slot b (h,y) := by
  intro menu h
  have mark:menu.mark h={A.mark x with weight:=(A.mark x).weight/gain}:=
    normalizedGroundParameter_mark gain (A.mark x)
  have scalar (z:ℝ): (A.mark x).weight*z=gain*((A.mark x).weight/gain*z):=by
    field_simp [hp.ne'] <;> ring
  cases slot with
  | inl uv =>
    change (A.mark x).cutSlot A.cutoff A.coordinate A.grade A.powers b y uv.1 uv.2=
      gain*(menu.mark h).cutSlot menu.cutoff menu.coordinate menu.grade menu.powers b y uv.1 uv.2
    rw [cut,coords,levels,powers,mark]
    exact scalar _
  | inr dir =>
    cases dir with
    | none =>
      change packetCutMass A b (x,y)=gain*packetCutMass menu b (h,y)
      dsimp only [packetCutMass]
      rw [cut,coords,levels,powers,mark]
      simp only [mul_assoc]
      exact scalar _
    | some w =>
      rw [packetCutMass_mixed A test b x y w,packetCutMass_mixed menu test b h y w,
        cut,coords,levels,powers,mark]
      dsimp only
      simp only [mul_assoc]
      exact scalar _

private theorem cut_slot_at_zero {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (test:Fin n) (slot:(Model×Model)⊕Option Model) :
    cutTranslatedPacketSlot A slot 0=translatedPacketSlot A slot := by
  cases slot with
  | inl uv=>rfl
  | inr dir=>cases dir <;> rfl

/-- The offset projection is unbounded at order zero; its first
derivative has norm at most one and all higher derivatives vanish.
Thus appending the offset costs no power of its norm in the chain rule. -/
private theorem ground_augmented_derivatives {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f:X→Y) (regular:ContDiff ℝ ∞ f) (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1)
    (N:ℕ) {Z:Set X} {L:ℝ} (paid:WeightedJetBound N v Z f L) (x:X) (hx:x∈Z) (y:Model) :
    ∀j,1≤j→j≤N→(v:ℝ)^j*‖iteratedFDeriv ℝ j (fun p:X×Model=>(f p.1,p.2)) (x,y)‖≤max L 1 := by
  let fst:=ContinuousLinearMap.fst ℝ X Model
  let snd:=ContinuousLinearMap.snd ℝ X Model
  have fstNorm:‖fst‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    simpa only [one_mul] using (le_max_left ‖p.1‖ ‖p.2‖))
  have sndNorm:‖snd‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    simpa only [one_mul] using (le_max_right ‖p.1‖ ‖p.2‖))
  have left:=weighted_jet_precompose_contraction fst fstNorm f (B:=Z) (K:=fst ⁻¹' Z)
    isOpen_univ regular.contDiffOn (subset_univ _) (fun _ h=>h) v N paid
  intro j hj jN
  have right:(v:ℝ)^j*‖iteratedFDeriv ℝ j (snd:X×Model→Model) (x,y)‖≤1:=by
    cases j with
    | zero=>omega
    | succ k=>cases k with
      | zero=>
        rw [norm_iteratedFDeriv_one,snd.fderiv,pow_one]
        exact (mul_le_of_le_one_left (norm_nonneg snd) small).trans sndNorm
      | succ k=>
        have eqn:fderiv ℝ (snd:X×Model→Model)=(fun _=>snd):=funext fun z=>snd.fderiv
        rw [←norm_iteratedFDeriv_fderiv,eqn,iteratedFDeriv_succ_const,norm_zero,mul_zero]
        exact zero_le_one
  change (v:ℝ)^j*‖iteratedFDeriv ℝ j (fun p=>((f∘fst) p,snd p)) (x,y)‖≤_
  rw [iteratedFDeriv_prodMk (regular.comp fst.contDiff).contDiffAt snd.contDiff.contDiffAt
    (by simp : (j:ℕ∞ω)≤∞),ContinuousMultilinearMap.opNorm_prod,
    mul_max_of_nonneg _ _ (pow_nonneg v.property.le _)]
  exact max_le_max (left.2 j jN (x,y) hx) right

/-- The prefactor for a late signed material menu uses the earlier
compact Gaussian price. Its only additional factors are the explicitly
normalized intensity and the paid jets of the normalized parameters. -/
theorem physical_ground_slot_price {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate cap:ℝ) (positive:0<rate)
    (cut:A.cutoff=(groundParameterMenu n rate cap positive).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate cap positive).coordinate)
    (levels:A.grade=(groundParameterMenu n rate cap positive).grade)
    (powers:A.powers=(groundParameterMenu n rate cap positive).powers)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1) (gain L:ℝ) (gainPos:0<gain) {Z:Set X}
    (hostCost:WeightedJetBound N v Z (fun p=>normalizedGroundParameter gain (A.mark p)) L)
    (point:∀p∈Z,| (A.mark p).width |≤1 ∧ | (A.mark p).weight |≤gain ∧
      ‖((A.mark p).frequency,((A.mark p).damping,((A.mark p).chirp,
        ((A.mark p).realCoeff 0,(A.mark p).imagCoeff 0))))‖≤cap ∧
      ∀y:Model,rate*‖y‖^2≤(A.mark p).damping y y) :
    let B:=gain*((N.factorial:ℝ)*groundParameterPrice rate cap positive ν posν test slot N q*(max L 1)^N)
    ∀p∈Z,∀y:Model,∀k≤N,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot A slot) (p,y)‖≤
        B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^k*‖iteratedFDeriv ℝ k
        (cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot) (p,y)‖≤
        d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro B p hp y k hk
  let menu:=groundParameterMenu n rate cap positive
  let param:=fun z:X=>normalizedGroundParameter gain (A.mark z)
  let pull:=fun z:X×Model=>(param z.1,z.2)
  have sm:=normalized_parameter_smooth A.mark A.smoothMark gain
  have sp:ContDiff ℝ ∞ pull:=(sm.comp contDiff_fst).prodMk contDiff_snd
  have member:=point p hp
  have bound:=ground_parameter_price_comp rate cap positive ν posν test slot N q pull sp (p,y) v
    (max L 1) v.property (le_max_right _ _) (normalizedGroundParameter_mem gain rate cap (A.mark p)
      gainPos member.1 member.2.1 member.2.2.1 member.2.2.2)
    (ground_augmented_derivatives param sm v small N hostCost p hp y) k hk
  have read (b:ℝ):cutTranslatedPacketSlot A slot b=
      gain • ((cutTranslatedPacketSlot menu slot b)∘pull):=by
    funext z
    exact ground_parameter_cut_slot A rate cap positive gain gainPos cut coords levels powers
      test slot b z.1 z.2
  have full:translatedPacketSlot A slot=gain • ((translatedPacketSlot menu slot)∘pull):=by
    simpa only [cut_slot_at_zero A test slot,cut_slot_at_zero menu test slot] using read 0
  have sf:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    rw [←cut_slot_at_zero menu test slot]
    exact cutTranslatedPacketSlot_regular menu test slot 0
  have normalize (f g:X×Model→ℝ) (reg:ContDiff ℝ ∞ g) (h:f=gain • g) :
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f (p,y)‖=gain*((v:ℝ)^k*‖iteratedFDeriv ℝ k g (p,y)‖):=by
    rw [h,iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_pos gainPos]
    ring
  constructor
  · rw [normalize _ _ (sf.comp sp) full]
    exact (mul_le_mul_of_nonneg_left bound.1 gainPos.le).trans_eq (by dsimp [B,pull];ring)
  · intro d hd
    have co:cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot=
        gain • ((cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot)∘pull):=by
      rw [read,full]
      funext z
      exact (mul_sub gain _ _).symm
    rw [normalize _ _ (((cutTranslatedPacketSlot_regular menu test slot (d^ν)).sub sf).comp sp) co]
    exact (mul_le_mul_of_nonneg_left (bound.2 d hd) gainPos.le).trans_eq (by dsimp [B,pull];ring)

private theorem normalized_density_jets {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f:X→ℝ) (reg:ContDiff ℝ ∞ f) (Z:Set X) (v:{s:ℝ//0<s}) (N:ℕ) (fee:ℝ)
    (paid:WeightedJetBound N v Z f fee) :
    WeightedJetBound N v Z (fun x=>f x/max 1 fee) 1 := by
  let gain:=max 1 fee
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have eqn:(fun x=>f x/gain)=gain⁻¹ • f:=by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  refine ⟨zero_le_one,?_⟩
  intro k hk x hx
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>f z/gain) x‖≤1
  rw [eqn,iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gp)]
  calc
    _ = ((v:ℝ)^k*‖iteratedFDeriv ℝ k f x‖)/gain:=by ring
    _ ≤ 1:=(div_le_one gp).mpr ((paid.2 k hk x hx).trans (le_max_right _ _))

end FixedGaussianPrice

section SpatialJetReading

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Currying a derivative preserves the operator norm also when
higher derivatives are subsequently taken. -/
private theorem spatial_nested_derivative_norm (f:X→Y) (x:X) (k r:ℕ) :
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ r f) x‖=‖iteratedFDeriv ℝ (r+k) f x‖ := by
  induction k generalizing r with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k ih =>
    rw [←norm_iteratedFDeriv_fderiv,fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,ih]
    rw [show r+1+k=r+(k+1) by omega]

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
local notation "PacketSpace" => ((Ω×(ℝ×Model))×Model)

private def spatialJetInclusion : Model→L[ℝ]PacketSpace :=
  ((0:Model→L[ℝ]Ω).prod ((0:Model→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Model))).prod 0

private def spatialJetProjection (r:ℕ) :
    (PacketSpace [×r]→L[ℝ] ℝ) →L[ℝ] (Model [×r]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin r=>spatialJetInclusion (n:=n) (Ω:=Ω))

private theorem spatialJetProjection_norm (r:ℕ) : ‖spatialJetProjection (n:=n) (Ω:=Ω) r‖≤1 := by
  let L:=spatialJetInclusion (n:=n) (Ω:=Ω)
  have nL:‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(((0:Ω),((0:ℝ),x)),(0:Model))‖≤1*‖x‖
    simp [Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro jet
  apply (jet.norm_compContinuousLinearMap_le (fun _:Fin r=>L)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)

private def packetCenterJet (r:ℕ) (F:PacketSpace→ℝ) : PacketSpace→Model [×r]→L[ℝ] ℝ :=
  (spatialJetProjection r) ∘ iteratedFDeriv ℝ r F

private theorem packetCenterJet_smooth (r:ℕ) {F:PacketSpace→ℝ} (smooth:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (packetCenterJet r F) :=
  (spatialJetProjection r).contDiff.comp (smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp))

private theorem packetCenterJet_mixed_bound (r k:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F) (x:PacketSpace) :
    ‖iteratedFDeriv ℝ k (packetCenterJet r F) x‖ ≤ ‖iteratedFDeriv ℝ (r+k) F x‖ := by
  let P:=spatialJetProjection (n:=n) (Ω:=Ω) r
  have sf:=smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp)
  change ‖iteratedFDeriv ℝ k (P ∘ iteratedFDeriv ℝ r F) x‖≤_
  rw [P.iteratedFDeriv_comp_left sf.contDiffAt (by simp : (k:ℕ∞ω)≤∞)]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  rw [spatial_nested_derivative_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (spatialJetProjection_norm _)

private theorem packetCenterJet_read (r:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F)
    (θ:Ω) (s:ℝ) (z y:Model) :
    iteratedFDeriv ℝ r (fun u:Model=>F ((θ,(s,u-s•y)),y)) z=
      packetCenterJet r F ((θ,(s,z-s•y)),y) := by
  let L:=spatialJetInclusion (n:=n) (Ω:=Ω)
  let base:PacketSpace:=((θ,(s,-(s•y))),y)
  have shift (u:Model) : base+L u=((θ,(s,u-s•y)),y) := by
    change ((θ+0,(s+0,-(s•y)+u)),y+0)=_
    rw [add_zero,add_zero,add_zero,show -(s•y)+u=u-s•y by abel]
  simpa only [shift] using material_affine_slice_jet F smooth base L z r

/-- Reading the spatial derivative of the angular integral keeps the
original law and every tangent direction of the native coordinate. -/
private theorem angular_packetCenterJet (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (r:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F) (s:ℝ) (y z:Model) :
    iteratedFDeriv ℝ r (fun x:Model=>∫θ:Kθ,F ((θ.val,(s,x-s•y)),y) ∂μ) z=
      ∫θ:Kθ,packetCenterJet r F ((θ.val,(s,z-s•y)),y) ∂μ := by
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  let obs : NativeMeanObservation ↥Kθ Model ℝ r :=
    { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
      field:=fun θ x=>F ((θ.val,(s,x-s•y)),y)
      regular:=fun θ=>(smooth.comp (show ContDiff ℝ ∞ (fun x:Model=>((θ.val,(s,x-s•y)),y)) by fun_prop)).contDiffOn
      joint:=by
        intro k _
        let get:=fun x:Model×↥Kθ=>((x.2.val,(s,x.1-s•y)),y)
        have cg : Continuous get:=by dsimp [get]; fun_prop
        apply (((packetCenterJet_smooth k smooth).continuous.comp cg).continuousOn).congr
        intro x _
        exact packetCenterJet_read k F smooth x.2.val s x.1 y }
  simpa only [NativeMeanObservation.mean,NativeMeanObservation.jet,obs,packetCenterJet_read _ _ smooth] using
    obs.mean_jet μ r le_rfl (mem_univ z)


variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- All native spatial directions of the angular integral, using the
material center translated by the same offset at each width. -/
def movingSlotSpatialJet (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (k:ℕ) (z y:Model) (d:ℝ) : Model [×k]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ k (fun x=>movingAngularSlot G a E₁ slot x y d) z

def movingCutSlotSpatialJet (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (k:ℕ) (d ρ:ℝ) (z y:Model) : Model [×k]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ k (fun x=>movingCutAngularSlot G a E₁ slot d ρ x y) z

private theorem spatialJet_cut_difference (k:ℕ) (F H:PacketSpace→ℝ) (sf:ContDiff ℝ ∞ F)
    (sh:ContDiff ℝ ∞ H) (x:PacketSpace) :
    ‖packetCenterJet k F x-packetCenterJet k H x‖≤‖iteratedFDeriv ℝ k (F-H) x‖ := by
  rw [iteratedFDeriv_sub_apply (sf.contDiffAt.of_le (by simp)) (sh.contDiffAt.of_le (by simp))]
  change ‖(spatialJetProjection k) _-(spatialJetProjection k) _‖≤_
  rw [←map_sub]
  exact ((spatialJetProjection k).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (spatialJetProjection_norm _))


/-- The physical cutoff support fixes a single offset bound for all derivative
orders and all intensities attached to this label. -/
private def materialCutoffNorms (a:I) : Set ℝ :=
  insert 1 ((fun y:Model=>‖y‖) '' tsupport (G.menu a).cutoff)

private theorem materialCutoffNorms_bounded (a:I) : BddAbove (materialCutoffNorms G a) := by
  obtain ⟨b,hb⟩:=(G.menu a).compactCutoff.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  refine ⟨max 1 b,?_⟩
  rintro v (hv|⟨y,hy,rfl⟩)
  · rw [hv]
    exact le_max_left _ _
  · exact (hb y hy).trans (le_max_right _ _)

noncomputable def materialCutoffBound (a:I) : ℝ := sSup (materialCutoffNorms G a)

theorem materialCutoffBound_one (a:I) : 1 ≤ materialCutoffBound G a :=
  le_csSup (materialCutoffNorms_bounded G a) ((Or.inl rfl))

theorem materialCutoffBound_support (a:I) (y:Model) (hy:y∈tsupport (G.menu a).cutoff) :
    ‖y‖≤materialCutoffBound G a :=
  le_csSup (materialCutoffNorms_bounded G a) (Or.inr ⟨y,hy,rfl⟩)

theorem materialCutoffBound_le (a:I) {b:ℝ} (one:1≤b)
    (upper:∀y∈tsupport (G.menu a).cutoff,‖y‖≤b) : materialCutoffBound G a≤b := by
  apply csSup_le (show (materialCutoffNorms G a).Nonempty from ⟨1,(Or.inl rfl)⟩)
  rintro v (hv|⟨y,hy,rfl⟩)
  · rcases hv with rfl
    exact one
  · exact upper y hy

/-- A width interval on which the original signed mark is paid. The
last condition uses the actual radius and the occupied cutoff. -/
structure MaterialWidthSlab (a:I) (row:G.Coefficients a t) (c:Model) (r ν cap:ℝ) : Prop where
  positive : 0<cap
  one : cap≤1
  buffer : ∀d, |d|≤cap→∀z∈closedBall c r,(d,z)∈row.buffer
  damping : ∀θ∈Kθ,∀d,|d|≤cap→∀z∈closedBall c r,∀y:Model,
    (row.floor.choose/2)*‖y‖^2≤(row.raw (θ,(d,z))).damping y y
  track : ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤materialCutoffBound G a→
    ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r

private theorem exists_material_width_slab (ν:ℝ) (small:ν<1) (a:I) (row:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃cap,MaterialWidthSlab G a row c r ν cap := by
  obtain ⟨base,hb,one,buffer,damping⟩:=positive_original_material_tube G a row _ (isCompact_closedBall _ _) inside
  obtain ⟨v,hv,_,track⟩:=positive_power_offset_collar c hr
    (zero_lt_one.trans_le (materialCutoffBound_one G a)) ν small
  exact ⟨min base v,lt_min hb hv,(min_le_left _ _).trans one,
    fun d hd=>buffer d (hd.trans (min_le_left _ _)),
    fun θ hθ d hd=>damping θ hθ d (hd.trans (min_le_left _ _)),
    fun d hd=>track d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩⟩

private theorem spatial_jet_taylor_inside_fixed (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r cap:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν cap)
    (rate:ℝ) (ratePos:0<rate) (slot:(Model×Model)⊕Option Model) (k q:ℕ) (B:ℝ) (hB:0<B)
    (smooth:ContDiff ℝ ∞ (translatedPacketSlot (originalPositionMenu G a E₁) slot))
    (price:∀θ∈Kθ,∀s,|s|≤cap→∀x∈closedBall c r,∀y:Model,∀l≤k+(q+1),
      ‖iteratedFDeriv ℝ l (translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
        B*Real.exp (-(rate/4)*‖y‖^2)) :
    let P:=(1+G.law₀.real univ)*(B*(((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))))
    0<P ∧ Integrable (fun y:Model=>P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖ ≤ P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤materialCutoffBound G a →
        ‖movingSlotSpatialJet G a E₁ slot k z y d -
          materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖
          ≤ (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  intro P
  let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
  let jet:=packetCenterJet k read
  have sj : ContDiff ℝ ∞ jet:=packetCenterJet_smooth k smooth
  have read_eq (z y:Model) : movingSlotSpatialJet G a E₁ slot k z y =
      (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀) := by
    funext s
    exact angular_packetCenterJet G.law₀ G.compactAngle k read smooth s y z
  have hλ : 0<rate/4 := div_pos ratePos (by norm_num)
  obtain ⟨hP,hi,paid⟩ := angular_translated_line_price_fixed G.law₀ G.compactAngle jet sj
    (closedBall c r) hλ hB (q+1) (fun θ hθ s hs x hx y j hj=>
      (packetCenterJet_mixed_bound k j read smooth _).trans (price θ hθ s hs x hx y (k+j) (by omega)))
  rw [show rate/4/2=rate/8 by ring] at hi paid
  refine ⟨hP,hi,?_,?_⟩
  · intro z hz y j hj
    rw [read_eq]
    apply paid z y 0 (by simpa using W.positive.le) _ j hj
    simpa using (closedBall_subset_closedBall (show r/2≤r by linarith) hz)
  intro d hd z hz y hy
  rw [read_eq]
  have cts : ContDiff ℝ ∞ (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀) :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val jet sj).comp
      (show ContDiff ℝ ∞ (fun s:ℝ=>((s,z-s•y),y)) by fun_prop)
  apply materialTaylor_remainder _ hd.1 (fun s _=>cts.contDiffAt.of_le (by simp)) _ ⟨hd.1.le,le_rfl⟩
  intro s hs
  exact paid z y s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hd.2)
    (W.track d hd z hz y hy s hs) (q+1) le_rfl

private theorem spatial_jet_taylor_inside (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r cap:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν cap)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤cap→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖ ≤ P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤materialCutoffBound G a →
        ‖movingSlotSpatialJet G a E₁ slot k z y d -
          materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖
          ≤ (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  intro test slot k q
  obtain ⟨smooth,B,hB,price⟩:=original_slot_price_at_width_of_floor G a E₁ (closedBall c r)
    (isCompact_closedBall _ _) cap rate ratePos damping test slot (k+(q+1))
  exact ⟨_,spatial_jet_taylor_inside_fixed G ν small a E₁ c hr W rate ratePos slot k q B hB smooth price⟩

private theorem angular_power_cut_jet_fixed (ν:ℝ) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (u rate:ℝ) (slot:(Model×Model)⊕Option Model) (test:Fin n) (k q:ℕ) (B:ℝ) (hn:0≤B)
    (bd:∀d∈Ioc (0:ℝ) u,∀θ∈Kθ,∀x∈K,∀y:Model,
      ‖iteratedFDeriv ℝ k (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
        translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(d,x)),y)‖≤
          d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2))) :
    ∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖ ≤
        d^(q+1)*(((1+G.law₀.real univ)*B)*Real.exp (-(rate/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  let mass:=G.law₀.real univ
  have hm : 0≤mass := ENNReal.toReal_nonneg
  intro d hd z y hx
  let x:=z-d•y
  let get:=fun θ:Kθ=>((θ.val,(d,x)),y)
  have getCont : Continuous get := (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
  have reg : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price menu (G.menu a).plateau test dir 0).1
  let full:=translatedPacketSlot menu slot
  let realCut:=cutTranslatedPacketSlot menu slot (d^ν)
  have sc : ContDiff ℝ ∞ realCut:=cutTranslatedPacketSlot_regular menu test slot (d^ν)
  have h1 := (((packetCenterJet_smooth k sc).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  have h2 := (((packetCenterJet_smooth k reg).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  unfold movingCutSlotSpatialJet movingSlotSpatialJet movingCutAngularSlot movingAngularSlot
  rw [angular_packetCenterJet G.law₀ G.compactAngle k realCut sc,
    angular_packetCenterJet G.law₀ G.compactAngle k full reg,←integral_sub h1 h2]
  have point (θ:Kθ) := (spatialJet_cut_difference k realCut full sc reg (get θ)).trans
    (bd d hd θ.val θ.property x hx y)
  have b:=norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ point)
  apply b.trans
  change _*mass≤_
  have nonneg : 0≤d^(q+1)*B*Real.exp (-(rate/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

private theorem angular_power_cut_jet_difference (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (compact:IsCompact K) (u:ℝ) (one:u≤1) (rate:ℝ) (ratePos:0<rate)
    (floor:∀θ∈Kθ,∀d,|d|≤u→∀z∈K,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) : ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
    ∃B>0,∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖ ≤
      d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity
    (Kθ ×ˢ (Icc (-u) u ×ˢ K)) (G.compactAngle.prod (isCompact_Icc.prod compact))
    (rate/2) (half_pos ratePos) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact floor θ hθ d (abs_le.mpr hd) x hx y)
  intro test slot k q
  have old : translatedPacketSlot (originalPositionMenu G a E₁) slot=translatedPacketSlot menu slot := by
    cases slot <;> rfl
  have cut (ρ:ℝ) : cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ=cutTranslatedPacketSlot menu slot ρ := by
    cases slot <;> rfl
  obtain ⟨B,positive,bd⟩ := power_cut_packet_mixed ν hν menu (G.menu a).plateau test slot k (q+1)
  let mass:=G.law₀.real univ
  have hm : 0≤mass := ENNReal.toReal_nonneg
  refine ⟨(1+mass)*B,mul_pos (by linarith) positive,?_⟩
  intro d hd z y hx
  let x:=z-d•y
  let get:=fun θ:Kθ=>((θ.val,(d,x)),y)
  have getCont : Continuous get := (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
  have reg : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price menu (G.menu a).plateau test dir 0).1
  let full:=translatedPacketSlot menu slot
  let realCut:=cutTranslatedPacketSlot menu slot (d^ν)
  have sc : ContDiff ℝ ∞ realCut:=cutTranslatedPacketSlot_regular menu test slot (d^ν)
  have h1 := (((packetCenterJet_smooth k sc).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  have h2 := (((packetCenterJet_smooth k reg).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  unfold movingCutSlotSpatialJet movingSlotSpatialJet movingCutAngularSlot movingAngularSlot
  rw [cut,old,angular_packetCenterJet G.law₀ G.compactAngle k realCut sc,
    angular_packetCenterJet G.law₀ G.compactAngle k full reg,←integral_sub h1 h2]
  have point (θ:Kθ) := (spatialJet_cut_difference k realCut full sc reg (get θ)).trans
    (bd d ⟨hd.1,hd.2.trans one⟩ (θ.val,(d,x))
      ⟨θ.property,⟨by linarith [hd.1],hd.2⟩,hx⟩ y k le_rfl)
  have e : menu.dampingFloor/2=rate/4 := by change rate/2/2=_; ring
  have b:=norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ point)
  rw [e] at b
  apply b.trans
  change _*mass≤_
  have nonneg : 0≤d^(q+1)*B*Real.exp (-(rate/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

/-- The complete spatial multilinear derivative of the finite-radius physical slot has an integrable Taylor error on every offset, at every order. -/
private theorem power_spatial_jet_slab_join (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (W:MaterialWidthSlab G a E₁ c r ν η) (rate:ℝ) (ratePos:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ) (P B:ℝ) (hP:0<P) (hB:0<B)
    (coeff:∀z∈closedBall c (r/2),∀y:Model,∀j≤q+1,
      ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖≤P*Real.exp (-(rate/8)*‖y‖^2))
    (inner:∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤materialCutoffBound G a →
      ‖movingSlotSpatialJet G a E₁ slot k z y d-materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤
        (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ))
    (cutPrice:∀d∈Ioc (0:ℝ) η,∀z y:Model,z-d•y∈closedBall c r →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖≤
        d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2))) :
    let C:=B+P+((q+1:ℕ):ℝ)*P*(((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/8))))
    0<C ∧ Integrable (fun y:Model=>C*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(rate/16)*‖y‖^2)) := by
  let L₀:=materialCutoffBound G a
  have hL:1≤L₀:=materialCutoffBound_one G a
  have ηone:=W.one
  let λ₀:=rate/8
  have hλ : 0<λ₀:=div_pos ratePos (by norm_num)
  let H:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*λ₀))
  have hH : 0<H:= by dsimp [H]; positivity
  let outsideFee:=((q+1:ℕ):ℝ)*P*H
  have hW : 0≤outsideFee:= by dsimp [outsideFee]; positivity
  intro C
  have hC : 0<C:=by change 0<B+P+outsideFee; linarith
  have half : rate/16=λ₀/2 := by dsimp [λ₀]; ring
  refine ⟨hC,(integrable_floor_gaussian n (div_pos ratePos (by norm_num : 0<(16:ℝ)))).const_mul C,?_⟩
  intro d hd z hz y
  let g:=Real.exp (-(λ₀/2)*‖y‖^2)
  have leG (b:ℝ) (hb:λ₀/2≤b) : Real.exp (-b*‖y‖^2)≤g := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)
  have gpos : 0≤g := (Real.exp_pos _).le
  rw [half]
  by_cases hit : ‖(d^ν) • y‖≤L₀
  · have hx:=W.track d hd z hz y hit d ⟨hd.1.le,le_rfl⟩
    have hcut:=cutPrice d hd z y hx
    have hrec:=inner d hd z hz y hit
    let pow:=d^(q+1)
    have hp : 0≤pow:=pow_nonneg hd.1.le _
    have cutFee : ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖≤pow*(B*g) :=
      hcut.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (leG _ (by dsimp [λ₀]; linarith [ratePos])) hB.le) hp)
    have fpos : (1:ℝ)≤(q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
    have innerFee : ‖movingSlotSpatialJet G a E₁ slot k z y d-materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤pow*(P*g) := by
      apply hrec.trans
      calc
        _ ≤ (P*Real.exp (-λ₀*‖y‖^2))*pow := div_le_self (by positivity) fpos
        _ ≤ (P*g)*pow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (leG λ₀ (by linarith)) hP.le) hp
        _ = _ := mul_comm _ _
    have triangle := dist_triangle (movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y)
      (movingSlotSpatialJet G a E₁ slot k z y d) (materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d)
    simp only [dist_eq_norm] at triangle
    apply triangle.trans
    apply (add_le_add cutFee innerFee).trans
    change pow*(B*g)+pow*(P*g)≤pow*(C*g)
    have fee : B+P≤C := by change B+P≤B+P+outsideFee; linarith
    calc
      _ = pow*((B+P)*g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee gpos) hp
  · have esc : L₀<‖(d^ν) • y‖:=lt_of_not_ge hit
    have off : (d^ν) • y∉tsupport (G.menu a).cutoff := by
      intro h
      exact (not_le_of_gt esc) (materialCutoffBound_support G a _ h)
    have zero : movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y=0 := by
      have vanished : (fun x=>movingCutAngularSlot G a E₁ slot d (d^ν) x y)=0 := by
        funext x
        unfold movingCutAngularSlot
        rw [show (fun θ:Kθ=>cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)
          ((θ.val,(d,x-d•y)),y))=0 by funext θ; exact cutTranslatedPacketSlot_off _ test slot off]
        simp
      unfold movingCutSlotSpatialJet
      rw [vanished]
      simp
    rw [zero,zero_sub,norm_neg]
    have poly:=original_taylor_polynomial_bound (movingSlotSpatialJet G a E₁ slot k z y) q
      ⟨hd.1.le,hd.2.trans ηone⟩ (mul_nonneg hP.le (Real.exp_pos _).le)
      (fun j hj=>coeff z hz y j (by omega))
    apply poly.trans
    have tail:=escaping_power_gaussian ν hν (q+1) hλ ⟨hd.1,hd.2.trans ηone⟩ y (hL.trans esc.le)
    have e:=mul_le_mul_of_nonneg_left tail (show 0≤((q+1:ℕ):ℝ)*P by positivity)
    change _ ≤ d^(q+1)*(C*g)
    calc
      _ ≤ d^(q+1)*(outsideFee*g) := by dsimp [outsideFee,H,g]; convert e using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show outsideFee≤C by change outsideFee≤B+P+outsideFee; linarith) gpos) (pow_nonneg hd.1.le _)

theorem power_spatial_jet_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(rate/16)*‖y‖^2)) := by
  let L₀:=materialCutoffBound G a
  have hL:1≤L₀:=materialCutoffBound_one G a
  have priced:=spatial_jet_taylor_inside G ν small a E₁ c hr W rate ratePos damping
  have cut:=angular_power_cut_jet_difference G ν hν a E₁ (closedBall c r) (isCompact_closedBall _ _) η W.one rate ratePos damping
  have ηone:=W.one
  intro test slot k q
  obtain ⟨P,hP,_,coeff,inner⟩:=priced test slot k q
  obtain ⟨B,hB,cutPrice⟩:=cut test slot k q
  exact ⟨_,power_spatial_jet_slab_join G ν hν a E₁ c W rate ratePos test slot k q P B hP hB coeff inner cutPrice⟩

/-- The constants from following a moving center through the angular integral
and crossing the finite-radius Gaussian cutoff. They depend only on the
prescribed band exponent, the common quadratic damping and the Taylor order. -/
def materialTaylorOffsetFactor (ν rate:ℝ) (q:ℕ) : ℝ :=
  let along:=((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let tail:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/8)))
  1+along+((q+1:ℕ):ℝ)*along*tail

/-- A weighted bound for the two physical slots pays the whole moving-center
remainder. The angular law enters only by its total mass. Each missing
Taylor order costs one ratio between the physical width and the length at
which the joint mark was differentiated. -/
theorem power_spatial_jet_from_slot_prices (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r)
    (W:MaterialWidthSlab G a E₁ c r ν η) (rate:ℝ) (ratePos:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (B:ℝ) (bpos:0<B)
    (paid:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤k+(q+1),
      (v:ℝ)^j*‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot)
        ((θ,(s,x)),y)‖≤B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^j*‖iteratedFDeriv ℝ j
        (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
         translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
          d^(q+1)*(B*Real.exp (-(rate/2)*‖y‖^2))) :
    ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤
        (d/(v:ℝ))^(q+1)*((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q*
          Real.exp (-(rate/16)*‖y‖^2)) := by
  let m:=k+(q+1)
  let unit:=B/(v:ℝ)^m
  have vp:0<(v:ℝ)^m:=pow_pos v.property _
  have up:0<unit:=div_pos bpos vp
  have weaken (y:Model) : Real.exp (-(rate/2)*‖y‖^2)≤Real.exp (-(rate/4)*‖y‖^2):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ratePos]) (sq_nonneg _))
  have full:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤m,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
        unit*Real.exp (-(rate/4)*‖y‖^2):=by
    intro θ hθ s hs x hx y j hj
    calc
      _ ≤ (B*Real.exp (-(rate/4)*‖y‖^2))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hj) (norm_nonneg _)).trans
          ((paid θ hθ s hs x hx y j hj).1)).trans (mul_le_mul_of_nonneg_left (weaken y) bpos.le)
      _ = _ := by dsimp [unit]; ring
  have cut:∀d∈Ioc (0:ℝ) η,∀θ∈Kθ,∀x∈closedBall c r,∀y:Model,
      ‖iteratedFDeriv ℝ k (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
        translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(d,x)),y)‖≤
        d^(q+1)*(unit*Real.exp (-(rate/4)*‖y‖^2)):=by
    intro d hd θ hθ x hx y
    have hk:k≤m:=by dsimp only [m]; omega
    have h:|d|≤η:=by simpa only [abs_of_pos hd.1] using hd.2
    have bd:=(paid θ hθ d h x hx y k hk).2 d ⟨hd.1,hd.2.trans W.one⟩
    calc
      _ ≤ (d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2)))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hk) (norm_nonneg _)).trans bd).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weaken y) bpos.le) (pow_nonneg hd.1.le _))
      _ = _ := by dsimp [unit]; ring
  have regular:ContDiff ℝ ∞ (translatedPacketSlot (originalPositionMenu G a E₁) slot):=by
    cases slot with
    | inl uv => exact (originalPositionMenu G a E₁).fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price _ (G.menu a).plateau test dir 0).1
  have ⟨hp,_,coeff,inside⟩:=spatial_jet_taylor_inside_fixed G ν small a E₁ c hr W rate ratePos slot k q unit up regular full
  have cprice:=angular_power_cut_jet_fixed G ν a E₁ (closedBall c r) η rate slot test k q unit up.le cut
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have cb:0<(1+G.law₀.real univ)*unit:=mul_pos (by linarith) up
  have ⟨_,_,remainder⟩:=power_spatial_jet_slab_join G ν hν a E₁ c W rate ratePos test slot k q
    _ _ hp cb coeff inside cprice
  intro d hd z hz y
  apply (mul_le_mul_of_nonneg_left (remainder d hd z hz y) (pow_nonneg v.property.le _)).trans_eq
  dsimp only [unit,m,materialTaylorOffsetFactor]
  simp only [div_pow,pow_add]
  field_simp [v.property.ne'] <;> ring

theorem power_spatial_jet_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) :=
  power_spatial_jet_on_slab_at_floor G ν hν small a E₁ c hr W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_spatial_jet_full_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_spatial_jet_on_slab G ν hν small a E₁ c hr W⟩

end SpatialJetReading


section SmoothWidthExchange

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

/-- Spatial and width derivatives commute as complete multilinear maps on
the actual smooth material extension. Directional words are interchanged
using symmetry of the second derivative. -/
private theorem material_mixed_slices {Z B:Type*} {U W:Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O:Set Z} (op:IsOpen O) (f:Z→B) (sf:ContDiffOn ℝ ∞ f O) {p:Z} (hp:p∈O)
    (u:U→L[ℝ] Z) (v:W→L[ℝ] Z) (j k:ℕ) (w:Fin j→U) :
    iteratedFDeriv ℝ j (fun a:U=>iteratedFDeriv ℝ k (fun b:W=>f (p+u a+v b)) 0) 0 w =
      iteratedFDeriv ℝ k (fun b:W=>iteratedFDeriv ℝ j (fun a:U=>f (p+v b+u a)) 0 w) 0 := by
  let Dv (v : Z) (g : Z → B) (p : Z) : B := fderiv ℝ g p v
  have swapD {g : Z → B} (sg : ContDiffOn ℝ ∞ g O) (v w : Z) :
      Set.EqOn (Dv v (Dv w g)) (Dv w (Dv v g)) O := by
    intro p hp
    have hg : ContDiffAt ℝ ∞ g p := sg.contDiffAt (op.mem_nhds hp)
    have dg : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have read (a b : Z) : Dv a (Dv b g) p = fderiv ℝ (fderiv ℝ g) p a b := by
      let ev := ContinuousLinearMap.apply ℝ B b
      change fderiv ℝ (ev ∘ fderiv ℝ g) p a = _
      rw [fderiv_comp p ev.differentiableAt dg, ev.fderiv] <;> rfl
    rw [read v w, read w v]
    exact (hg.isSymmSndFDerivAt (by simp)) v w
  have sD {g : Z → B} (sg : ContDiffOn ℝ ∞ g O) (v : Z) :
      ContDiffOn ℝ ∞ (Dv v g) O :=
    (sg.fderiv_of_isOpen op (m := ∞) (by simp)).clm_apply contDiffOn_const
  have sameD {g h : Z → B} (eq : Set.EqOn g h O) (v : Z) :
      Set.EqOn (Dv v g) (Dv v h) O := by
    intro p hp
    have near : g =ᶠ[𝓝 p] h := (op.mem_nhds hp).mono fun _ hu ↦ eq hu
    exact congrArg (fun A : Z →L[ℝ] B ↦ A v) (near.fderiv_eq (𝕜 := ℝ))
  have smoothWord (g : Z → B) (sg : ContDiffOn ℝ ∞ g O) (l : List Z) :
      ContDiffOn ℝ ∞ (l.foldr Dv g) O := by
    induction l with
    | nil => exact sg
    | cons v l ih => exact sD ih v
  have reorder {l m : List Z} (h : l.Perm m) :
      Set.EqOn (l.foldr Dv f) (m.foldr Dv f) O := by
    induction h with
    | nil => intro p hp; rfl
    | cons v _ ih => exact sameD ih v
    | swap a b l => exact swapD (smoothWord f sf l) b a
    | trans _ _ ih₁ ih₂ => intro p hp; exact (ih₁ hp).trans (ih₂ hp)
  have swapBlocks (ws vs : List Z) : Set.EqOn
      (ws.foldr Dv (vs.foldr Dv f)) (vs.foldr Dv (ws.foldr Dv f)) O := by
    simpa only [List.foldr_append] using
      (reorder (List.perm_append_comm : (ws ++ vs).Perm (vs ++ ws)))
  have unpack (g : Z → B) (sg : ContDiffOn ℝ ∞ g O) :
      ∀ (l : ℕ) (w : Fin l → Z), Set.EqOn
      (fun p ↦ iteratedFDeriv ℝ l g p w) ((List.ofFn w).foldr Dv g) O := by
    intro l
    induction l with
    | zero => intro w p hp; simp only [List.ofFn_zero, List.foldr_nil, iteratedFDeriv_zero_apply]
    | succ l ih =>
      intro w p hp
      have h : DifferentiableAt ℝ (iteratedFDeriv ℝ l g) p :=
        (sg.contDiffAt (op.mem_nhds hp)).differentiableAt_iteratedFDeriv (by simp)
      simpa only [List.ofFn_succ, List.foldr_cons] using
        (h.iteratedFDeriv_succ_apply_left' (m := w)).trans (sameD (ih (Fin.tail w)) (w 0) hp)

  have readSlice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : V →L[ℝ] Z) (b : Z) (g : Z → B) (sg : ContDiffOn ℝ ∞ g O)
      (x : V) (hx : b + L x ∈ O) (l : ℕ) (w : Fin l → V) :
      iteratedFDeriv ℝ l (fun y ↦ g (b + L y)) x w =
        iteratedFDeriv ℝ l g (b + L x) (fun a ↦ L (w a)) := by
    let shift : Z → Z := fun z ↦ b + z
    let S₁ := shift ⁻¹' O
    let S₂ := L ⁻¹' S₁
    have reg : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
    have h₁ : IsOpen S₁ := op.preimage reg.continuous
    have h₂ : IsOpen S₂ := h₁.preimage L.continuous
    have in₁ : L x ∈ S₁ := hx
    have in₂ : x ∈ S₂ := hx
    have gs : ContDiffOn ℝ ∞ (g ∘ shift) S₁ := sg.comp reg.contDiffOn (fun _ hy ↦ hy)
    have jet := L.iteratedFDerivWithin_comp_right gs h₁.uniqueDiffOn h₂.uniqueDiffOn in₁ (i := l) (by simp)
    rw [iteratedFDerivWithin_of_isOpen l h₂ in₂, iteratedFDerivWithin_of_isOpen l h₁ in₁] at jet
    calc
      _ = iteratedFDeriv ℝ l (fun z ↦ g (b + z)) (L x) (fun a ↦ L (w a)) :=
        congrArg (fun T : V [×l]→L[ℝ] B ↦ T w) jet
      _ = _ := congrArg (fun T : Z [×l]→L[ℝ] B ↦ T (fun a ↦ L (w a)))
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) l b (L x))
  have wordSlice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : V →L[ℝ] Z) (b : Z) (g : Z → B) (sg : ContDiffOn ℝ ∞ g O)
      (x : V) (hx : b + L x ∈ O) (l : ℕ) (w : Fin l → V) :
      iteratedFDeriv ℝ l (fun y ↦ g (b + L y)) x w =
        (List.ofFn (fun a ↦ L (w a))).foldr Dv g (b + L x) :=
    (readSlice L b g sg x hx l w).trans (unpack g sg l (fun a ↦ L (w a)) hx)

  have nested {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) (v : Fin k → V) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k
        (fun b : V ↦ f (p + I a + J b)) 0 v) 0 w =
        (List.ofFn (fun j ↦ I (w j))).foldr Dv
          ((List.ofFn (fun j ↦ J (v j))).foldr Dv f) p := by
    let tail := (List.ofFn (fun j ↦ J (v j))).foldr Dv f
    have st : ContDiffOn ℝ ∞ tail O := smoothWord f sf _
    have cp : Continuous (fun a : A ↦ p + I a) := continuous_const.add I.continuous
    have good : ∀ᶠ a : A in 𝓝 0, p + I a ∈ O :=
      cp.continuousAt.preimage_mem_nhds (op.mem_nhds (by simpa only [map_zero, add_zero] using hp))
    have near : (fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0 v) =ᶠ[𝓝 0]
        (fun a : A ↦ tail (p + I a)) := by
      filter_upwards [good] with a ha
      simpa only [map_zero, add_zero] using
        wordSlice J (p + I a) f sf 0 (by simpa only [map_zero, add_zero] using ha) k v
    calc
      _ = iteratedFDeriv ℝ h (fun a : A ↦ tail (p + I a)) 0 w :=
        congrArg (fun T : A [×h]→L[ℝ] B ↦ T w) ((near.iteratedFDeriv ℝ h).eq_of_nhds)
      _ = _ := by simpa only [map_zero, add_zero] using
                    wordSlice I p tail st 0 (by simpa only [map_zero, add_zero] using hp) h w
  have mixedRead {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) (v : Fin k → V) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0 v) 0 w =
      iteratedFDeriv ℝ k (fun b : V ↦ iteratedFDeriv ℝ h (fun a : A ↦ f (p + J b + I a)) 0 w) 0 v :=
    (nested I J h k w v).trans ((swapBlocks _ _ hp).trans (nested J I k h v w).symm)
  have mixedJet {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k
        (fun b : V ↦ f (p + I a + J b)) 0) 0 w =
      iteratedFDeriv ℝ k (fun b : V ↦ iteratedFDeriv ℝ h
        (fun a : A ↦ f (p + J b + I a)) 0 w) 0 := by
    let M := fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0
    let P := fun a : A ↦ p + I a
    let cut : (Z [×k]→L[ℝ] B) →L[ℝ] (V [×k]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (F := B) (fun _ : Fin k ↦ J)
    have sP : ContDiff ℝ ∞ P := contDiff_const.add I.contDiff
    have hp₀ : P 0 ∈ O := by simpa only [P, map_zero, add_zero] using hp
    have good : ∀ᶠ a in 𝓝 (0 : A), P a ∈ O :=
      sP.continuous.continuousAt.preimage_mem_nhds (op.mem_nhds hp₀)
    have germ : M =ᶠ[𝓝 (0 : A)] cut ∘ iteratedFDeriv ℝ k f ∘ P := by
      filter_upwards [good] with a ha
      apply ContinuousMultilinearMap.ext
      intro v
      simpa only [map_zero, add_zero] using
        readSlice J (P a) f sf 0 (by simpa only [map_zero, add_zero] using ha) k v
    have reg : ContDiffAt ℝ ∞ M 0 :=
      (cut.contDiff.contDiffAt.comp 0 (((sf.contDiffAt (op.mem_nhds hp₀)).iteratedFDeriv_right
        (m := ∞) (i := k) (by simp)).comp 0 sP.contDiffAt)).congr_of_eventuallyEq germ
    apply ContinuousMultilinearMap.ext
    intro v
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ V) B v
    have read := ev.iteratedFDeriv_comp_left reg (i := h) (by simp)
    exact (congrArg (fun Q : A [×h]→L[ℝ] B ↦ Q w) read).symm.trans
      (mixedRead I J h k w v)

  exact mixedJet u v j k w

private theorem smooth_width_spatial_exchange {X:Type} {B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g:ℝ×X→B) (sg:ContDiff ℝ ∞ g) (j k:ℕ) (z:X) :
    iteratedDeriv j (fun a:ℝ=>iteratedFDeriv ℝ k (fun x:X=>g (a,x)) z) 0 =
      iteratedFDeriv ℝ k (fun x:X=>iteratedDeriv j (fun a:ℝ=>g (a,x)) 0) z := by
  let p₀:ℝ×X:=(0,z)
  let I:=ContinuousLinearMap.inl ℝ ℝ X
  let J:=ContinuousLinearMap.inr ℝ ℝ X
  let Q:=fun (a:ℝ) (x:X)=>g (a,x)
  let H:=fun x:X=>iteratedDeriv j (fun a=>Q a x) 0
  have hMx:=material_mixed_slices isOpen_univ g sg.contDiffOn (p:=p₀) (mem_univ _) I J j k (fun _=>1)
  have inWX (a : ℝ) (b : X) : p₀ + I a + J b = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have inXW (b : X) (a : ℝ) : p₀ + J b + I a = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have lf : (fun a : ℝ ↦ iteratedFDeriv ℝ k (fun b : X ↦ g (p₀+I a+J b)) 0) =
      (fun a ↦ iteratedFDeriv ℝ k (Q a) z) := by
    funext a
    simp only [inWX]
    exact (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := Q a) k z 0).trans
      (congrArg (iteratedFDeriv ℝ k (Q a)) (add_zero z))
  have rf : (fun b : X ↦ iteratedFDeriv ℝ j (fun a : ℝ ↦ g (p₀+J b+I a)) 0 (fun _ ↦ 1)) =
      (fun b : X ↦ H (z+b)) := by
    funext b
    simp only [inXW,H,Q,iteratedDeriv_eq_iteratedFDeriv]
  rw [lf,rf,iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := H) k z 0,add_zero] at hMx

  simpa only [H,Q,iteratedDeriv_eq_iteratedFDeriv] using hMx

/-- Keep width directions and offset parameters jointly smooth, including
after specialization to width zero. -/
private theorem zero_width_derivative_smooth {X B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (j:ℕ) :
    ContDiff ℝ ∞ (fun x:X=>iteratedDeriv j (fun a=>f (a,x)) 0) := by
  let v:ℝ×X:=(1,0)
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>ℝ×X) B (fun _=>v)
  have eq (x:X) : iteratedDeriv j (fun a:ℝ=>f (a,x)) 0=ev (iteratedFDeriv ℝ j f (0,x)) := by
    have path : (fun a:ℝ=>f (a,x))=GlobalEmbedding.Offline.lineProfile f (0,x) v := by
      funext a
      change _=f ((0,x)+a•v)
      simp [v,Prod.smul_mk]
    rw [path,GlobalEmbedding.Offline.lineProfile_iteratedDeriv hf _ _ _ (by simp) 0]
    simp [ev]
  simp_rw [eq]
  exact ev.contDiff.comp ((hf.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).comp
    (contDiff_const.prodMk contDiff_id))

/-- A genuine smooth width polynomial has spatial derivative equal to
the width polynomial of the complete spatial derivative. -/
private theorem spatial_jet_width_polynomial {X:Type} {B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (q k:ℕ) (d:ℝ) (z:X) :
    iteratedFDeriv ℝ k (fun x:X=>materialTaylorPolynomial q (fun s:ℝ=>f (s,x)) d) z =
      materialTaylorPolynomial q (fun s:ℝ=>iteratedFDeriv ℝ k (fun x:X=>f (s,x)) z) d := by
  let term (j:ℕ) (x:X):=(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (fun s:ℝ=>f (s,x)) 0
  have eq : (fun x:X=>materialTaylorPolynomial q (fun s:ℝ=>f (s,x)) d)=
      ∑j∈Finset.range (q+1),term j := by funext x; simp [materialTaylorPolynomial,term,Finset.sum_apply]
  have reg (j:ℕ) : ContDiff ℝ ∞ (term j):=(zero_width_derivative_smooth f hf j).const_smul _
  rw [eq,iteratedFDeriv_sum_apply (fun j _=>(reg j).contDiffAt.of_le (by simp))]
  unfold materialTaylorPolynomial
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  rw [iteratedFDeriv_const_smul_apply' ((zero_width_derivative_smooth f hf j).contDiffAt.of_le (by simp)),
    ←smooth_width_spatial_exchange f hf j k z]

end SmoothWidthExchange


section IntegratedObservationRemainder

open CriticalEmbedding.Convergence.Smoothing
open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

private theorem moving_joint_smooth (a:I) (E₁:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) :
    ContDiff ℝ ∞ (fun w:ℝ×(Model×Model)=>movingAngularSlot G a E₁ slot w.2.1 w.2.2 w.1) := by
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  have reg:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr v => exact (positionMassRead_price menu (G.menu a).plateau test v 0).1
  exact (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ reg).comp
    (show ContDiff ℝ ∞ (fun w:ℝ×(Model×Model)=>((w.1,w.2.1-w.1•w.2.2),w.2.2)) by fun_prop)

private theorem moving_cut_joint_smooth (a:I) (E₁:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (d ρ:ℝ) :
    ContDiff ℝ ∞ (fun w:Model×Model=>movingCutAngularSlot G a E₁ slot d ρ w.1 w.2) := by
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  exact (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _
    (cutTranslatedPacketSlot_regular (originalPositionMenu G a E₁) test slot ρ)).comp
    (show ContDiff ℝ ∞ (fun w:Model×Model=>((d,w.1-d•w.2),w.2)) by fun_prop)

private theorem joint_width_polynomial_smooth {X B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (q:ℕ) (d:ℝ) :
    ContDiff ℝ ∞ (fun x:X=>materialTaylorPolynomial q (fun a:ℝ=>f (a,x)) d) :=
  ContDiff.sum (s:=Finset.range (q+1)) fun j _=>(zero_width_derivative_smooth f hf j).const_smul _

private theorem offset_partial_measurable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f:X×Model→ℝ) (sf:ContDiff ℝ ∞ f) (k:ℕ) (x:X) :
    AEStronglyMeasurable (fun y:Model=>iteratedFDeriv ℝ k (fun z:X=>f (z,y)) x) volume := by
  let L:=ContinuousLinearMap.inl ℝ X Model
  let pull : ((X×Model) [×k]→L[ℝ] ℝ)→L[ℝ](X [×k]→L[ℝ] ℝ):=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin k=>L)
  have eq (y:Model) : iteratedFDeriv ℝ k (fun z:X=>f (z,y)) x=pull (iteratedFDeriv ℝ k f (x,y)) := by
    have pair (z:X) : ((0:X),y)+L z=(z,y):=by simp [L]
    simpa only [pair] using material_affine_slice_jet f sf ((0:X),y) L x k
  simp_rw [eq]
  exact (pull.continuous.comp ((sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).continuous.comp
    (continuous_const.prodMk continuous_id))).aestronglyMeasurable

/-- All observed jets of the positive-width continuum Gaussian minus
its signed Taylor table. The finite sum contains the actual width
derivatives at zero of the original moving angle integral. The price
is bought before the width and applies to every point of the same
open half-ball. -/
private theorem offset_integral_finite_regular {O:Set Model} {f:Model→Model→ℝ} {l:ℕ}
    (R:MaterialIntegralRows l ⟨1,one_pos⟩ O volume f) :
    ContDiffOn ℝ l (fun x:Model=>∫y:Model,f y x) O := by
  let op:=R.openDomain
  let mean:=fun x:Model=>∫y:Model,f y x
  let g:=fun (j:ℕ) (x:Model)=>∫y:Model,iteratedFDeriv ℝ j (f y) x
  have germ (j : ℕ) (hj : j ≤ l) (x : Model) (hx : x ∈ O) :
      iteratedFDerivWithin ℝ j mean O =ᶠ[𝓝 x] g j :=
    (op.mem_nhds hx).mono fun w hw ↦ ((iteratedFDerivWithin_of_isOpen j op) hw).trans (R.integral_jet hj hw)
  have finiteReg : ContDiffOn ℝ l mean O := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn op.uniqueDiffOn).2
    constructor
    · intro j hj x hx
      have cont : ContinuousAt (g j) x :=
        tendsto_integral_filter_of_dominated_convergence (R.envelope j)
          ((op.mem_nhds hx).mono fun w hw ↦ R.measurable j hj w hw)
          ((op.mem_nhds hx).mono fun w hw ↦ (R.bound j hj).mono fun y hy ↦ by
            simpa only [one_pow,one_mul] using hy w hw)
          (R.integrable j hj) (R.regular.mono fun y hy ↦
            ((hy.contDiffAt (op.mem_nhds hx)).continuousAt_iteratedFDeriv (k:=j) (by simp)))
      exact (cont.congr_of_eventuallyEq (germ j hj x hx)).continuousWithinAt
    · intro j hj x hx
      have next : j+1 ≤ l := hj
      let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ Model) ℝ
      have diff : HasFDerivAt (g j) (∫ y, fderiv ℝ (iteratedFDeriv ℝ j (f y)) x ∂volume) x := by
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume) (s:=O) (bound:=R.envelope (j+1)) (op.mem_nhds hx)
        · exact (op.mem_nhds hx).mono fun w hw ↦ R.measurable j hj.le w hw
        · exact R.jet_integrable hj.le hx
        · exact c.continuous.comp_aestronglyMeasurable (R.measurable (j+1) next x hx)
        · filter_upwards [R.bound (j+1) next] with y hy
          intro w hw
          simpa only [norm_fderiv_iteratedFDeriv,one_pow,one_mul] using hy w hw
        · exact R.integrable _ next
        · filter_upwards [R.regular] with y hy
          intro w hw
          exact ((hy.contDiffAt (op.mem_nhds hw)).differentiableAt_iteratedFDeriv (by simp)).hasFDerivAt
      exact (diff.congr_of_eventuallyEq (germ j hj.le x hx)).differentiableAt.differentiableWithinAt

  exact finiteReg

/-- At a nonzero physical radius the outer integral has compact support.
The angular integration uses the same mark at every translated center. -/
private theorem moving_cut_integrable_at_radius (a:I) (row:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (z:Model) (d ρ:ℝ) (positive:0<ρ) :
    Integrable (movingCutAngularSlot G a row slot d ρ z) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a row
  let read:=movingCutAngularSlot G a row slot d ρ z
  have smooth:=cutTranslatedPacketSlot_regular menu test slot ρ
  have continuousRead:Continuous read :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ smooth).continuous.comp
      (show Continuous (fun y:Model=>((d,z-d•y),y)) by fun_prop)
  let K:=(fun y:Model=>ρ⁻¹•y) '' tsupport (G.menu a).cutoff
  have compactK:IsCompact K:=(G.menu a).compactCutoff.image (continuous_const.smul continuous_id)
  have included:Function.support read⊆K:=by
    intro y hy
    have hit:ρ•y∈tsupport (G.menu a).cutoff:=by
      by_contra off
      apply hy
      change (∫θ:Kθ,cutTranslatedPacketSlot menu slot ρ ((θ.val,(d,z-d•y)),y) ∂G.law₀)=0
      have zero (θ:Kθ):cutTranslatedPacketSlot menu slot ρ ((θ.val,(d,z-d•y)),y)=0:=
        cutTranslatedPacketSlot_off menu test slot off
      simp only [zero,integral_zero]
    exact ⟨ρ•y,hit,by simp [smul_smul,positive.ne']⟩
  exact continuousRead.integrable_of_hasCompactSupport
    (compactK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal included compactK.isClosed))


/-- Positive Taylor coefficients require exactly their own number of
width derivatives, also after the outer spatial integral. Both
derivative directions retain the original observation length. -/
theorem integrated_width_coefficient_price (a:I) (E₁:G.Coefficients a t)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1)
    (O:Set Model) (openO:IsOpen O) (rate B:ℝ) (positive:0<rate) (posB:0<B)
    (paid:∀θ∈Kθ,∀z∈O,∀y:Model,∀k≤J+l,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot (originalPositionMenu G a E₁) slot)
        ((θ,((0:ℝ),z)),y)‖≤B*Real.exp (-(rate/2)*‖y‖^2)) :
    let field:=fun z:Model=>((l.factorial:ℝ)⁻¹*(∫y:Model,iteratedDeriv l (movingAngularSlot G a E₁ slot z y) 0))
    let fee:=(1+G.law₀.real univ)*B*Real.exp (1+1/rate)*
      ∫y:Model,Real.exp (-(rate/4)*‖y‖^2)
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field (fee/(v:ℝ)^l) := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro field fee
  let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
  have sr:ContDiff ℝ ∞ read:=by cases slot with
    | inl uv=>exact (originalPositionMenu G a E₁).fullSlot_smooth _ _
    | inr dir=>exact (positionMassRead_price _ (G.menu a).plateau test dir 0).1
  let moving:=fun p:ℝ×(Model×Model)=>movingAngularSlot G a E₁ slot p.2.1 p.2.2 p.1
  let coeff:=fun p:Model×Model=>iteratedDeriv l (fun s:ℝ=>moving (s,p)) 0
  have sm:ContDiff ℝ ∞ moving:=moving_joint_smooth G a E₁ test slot
  have reg:ContDiff ℝ ∞ coeff:=zero_width_derivative_smooth moving sm l
  let env:=fun y:Model=>(1+G.law₀.real univ)*B*((l.factorial:ℝ)*Real.exp (1+1/rate))*
    Real.exp (-(rate/4)*‖y‖^2)
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have envPos (y:Model):0≤env y:=by dsimp [env]; positivity
  have intEnv:Integrable env:=(integrable_floor_gaussian n (by linarith:0<rate/4)).const_mul _
  have point (k:ℕ) (hk:k≤J) (y z:Model) (hz:z∈O):
      ‖iteratedFDeriv ℝ k (fun x=>coeff (x,y)) z‖≤((v:ℝ)^(k+l))⁻¹*env y:=by
    let fy:=fun p:ℝ×Model=>moving (p.1,(p.2,y))
    have sf:ContDiff ℝ ∞ fy:=sm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have exchange:=smooth_width_spatial_exchange fy sf l k z
    change iteratedDeriv l (movingSlotSpatialJet G a E₁ slot k z y) 0=
      iteratedFDeriv ℝ k (fun x=>coeff (x,y)) z at exchange
    rw [←exchange]
    let jet:=packetCenterJet k read
    have sj:ContDiff ℝ ∞ jet:=packetCenterJet_smooth k sr
    have equal:movingSlotSpatialJet G a E₁ slot k z y=
        (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀):=
      funext fun s=>angular_packetCenterJet G.law₀ G.compactAngle k read sr s y z
    rw [equal]
    let amount:=B/(v:ℝ)^(k+l)
    have amountPos:0<amount:=div_pos posB (pow_pos v.property _)
    have input:∀θ∈Kθ,∀s:ℝ,|s|≤0→∀x∈O,∀y:Model,∀b≤l,
        ‖iteratedFDeriv ℝ b jet ((θ,(s,x)),y)‖≤amount*Real.exp (-(rate/2)*‖y‖^2):=by
      intro θ hθ s hs x hx y b hb
      have eqs:s=0:=abs_eq_zero.mp (le_antisymm hs (abs_nonneg _))
      subst s
      apply (packetCenterJet_mixed_bound k b read sr _).trans
      have down: (v:ℝ)^(k+l)≤(v:ℝ)^(k+b):=
        pow_le_pow_of_le_one v.property.le small (Nat.add_le_add_left hb k)
      have enough: k+b≤J+l:=Nat.add_le_add hk hb
      have bound:=(mul_le_mul_of_nonneg_right down (norm_nonneg
        (iteratedFDeriv ℝ (k+b) read ((θ,((0:ℝ),x)),y)))).trans (paid θ hθ x hx y _ enough)
      have div:‖iteratedFDeriv ℝ (k+b) read ((θ,((0:ℝ),x)),y)‖≤
          (B*Real.exp (-(rate/2)*‖y‖^2))/(v:ℝ)^(k+l):=
        (le_div_iff₀ (pow_pos v.property (k+l))).2 (by simpa only [mul_comm] using bound)
      exact div.trans_eq (by dsimp [amount]; ring)
    let hλ:0<rate/2:=half_pos positive
    have result:=(angular_translated_line_price_fixed G.law₀ G.compactAngle jet sj O hλ amountPos l input).2.2
      z y 0 (by simp) (by simpa using hz) l le_rfl
    calc
      _ ≤ _ :=result
      _ = _ :=by
        dsimp only [amount,env]
        rw [show 2*(rate/2)=rate by ring,show rate/2/2=rate/4 by ring]
        ring
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y z:Model=>coeff (z,y)) :=
    { openDomain:=openO
      regular:=ae_of_all _ (fun y=>(reg.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun k _ z _=>offset_partial_measurable coeff reg k z
      envelope:=fun k y=>((v:ℝ)^(k+l))⁻¹*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (inv_nonneg.mpr (pow_nonneg v.property.le _)) (envPos y))
      integrable:=fun k _=>intEnv.const_mul _
      bound:=fun k hk=>ae_of_all _ (fun y z hz=>by simpa using point k hk y z hz) }
  let mean:=fun z:Model=>∫y:Model,coeff (z,y)
  have rm:ContDiffOn ℝ J mean O:=offset_integral_finite_regular rows
  have it:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg (fun y=>(Real.exp_pos _).le)
  have fn:0≤fee:=by dsimp [fee]; positivity
  refine ⟨contDiffOn_const.mul rm,div_nonneg fn (pow_nonneg v.property.le _),?_⟩
  intro k hk z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k ((l.factorial:ℝ)⁻¹ • mean) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((rm.contDiffAt (openO.mem_nhds hz)).of_le (by exact_mod_cast hk)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),rows.integral_jet hk hz]
  have bound:=norm_integral_le_of_norm_le (intEnv.const_mul (((v:ℝ)^(k+l))⁻¹))
    (ae_of_all _ (fun y=>point k hk y z hz))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (inv_nonneg.mpr (Nat.cast_nonneg _))) (pow_nonneg v.property.le _)).trans_eq
  dsimp only [env,fee]
  simp only [integral_const_mul,pow_add]
  field_simp [v.property.ne',show (l.factorial:ℝ)≠0 by positivity] <;> ring

/-- Differentiation and integration at the prescribed width keep the same
weighted multilinear estimate and the full Gaussian mass on the offset space. -/
private theorem material_integrated_error_from_envelope (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ)
    (v:{s:ℝ//0<s}) (d:ℝ) (positive:0<d) (env:Model→ℝ) (env_pos:∀y,0≤env y) (env_int:Integrable env)
    (bound:∀k≤J,∀z∈closedBall c (r/2),∀y:Model,
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤env y) :
    let f:=fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
      ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)
    ContDiffOn ℝ J f (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,(v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤∫y:Model,env y := by
  classical
  intro f
  obtain ⟨η₀,h₀,_,_,scalar⟩:=power_integrated_spatial_remainder G ν hν small a E₁ c hr inside
  let read:=movingAngularSlot G a E₁ slot
  let cut:=movingCutAngularSlot G a E₁ slot d (d^ν)
  let joint:=fun p:ℝ×(Model×Model)=>read p.2.1 p.2.2 p.1
  let poly:=fun x y:Model=>materialTaylorPolynomial q (read x y) d
  let err:=fun p:Model×Model=>cut p.1 p.2-poly p.1 p.2
  let O:=ball c (r/2)
  have hcut:=moving_cut_joint_smooth G a E₁ test slot d (d^ν)
  have hjoint : ContDiff ℝ ∞ joint:=moving_joint_smooth G a E₁ test slot
  have hpoly : ContDiff ℝ ∞ (fun p:Model×Model=>poly p.1 p.2):=joint_width_polynomial_smooth joint hjoint q d
  have herr : ContDiff ℝ ∞ err:=hcut.sub hpoly
  have point (i:ℕ) (hi:i≤J) (y x:Model) (hx:x∈O) :
      ‖iteratedFDeriv ℝ i (fun u:Model=>err (u,y)) x‖≤((v:ℝ)^i)⁻¹*env y := by
    let fy:=fun w:ℝ×Model=>joint (w.1,(w.2,y))
    have sf : ContDiff ℝ ∞ fy:=hjoint.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have regC : ContDiff ℝ ∞ (fun u:Model=>cut u y):=hcut.comp (contDiff_id.prodMk contDiff_const)
    have regP : ContDiff ℝ ∞ (fun u:Model=>poly u y):=hpoly.comp (contDiff_id.prodMk contDiff_const)
    change ‖iteratedFDeriv ℝ i ((fun u:Model=>cut u y)-(fun u:Model=>poly u y)) x‖≤_
    rw [iteratedFDeriv_sub_apply (regC.contDiffAt.of_le (by simp)) (regP.contDiffAt.of_le (by simp))]
    rw [show iteratedFDeriv ℝ i (fun u:Model=>poly u y) x =
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot i x y) d from
      spatial_jet_width_polynomial fy sf q i d x]
    rw [mul_comm (((v:ℝ)^i)⁻¹) (env y),←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos v.property i)).mpr
    rw [mul_comm]
    exact bound i hi x (ball_subset_closedBall hx) y
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y x:Model=>err (x,y)) :=
    { openDomain:=isOpen_ball
      regular:=ae_of_all _ (fun y=>(herr.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun i _ x _=>offset_partial_measurable err herr i x
      envelope:=fun i y=>((v:ℝ)^i)⁻¹*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (inv_nonneg.mpr (pow_nonneg v.property.le _)) (env_pos y))
      integrable:=fun i _=>env_int.const_mul _
      bound:=fun i hi=>ae_of_all _ (fun y x hx=>by simpa using point i hi y x hx) }
  obtain ⟨_,_,realTable⟩:=scalar test slot q
  have onO (x:Model) (hx:x∈O) :
      (∫y:Model,cut x y)-∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)=
        ∫y:Model,err (x,y) := by
    obtain ⟨_,ij,_⟩:=realTable η₀ ⟨h₀,le_rfl⟩ x (ball_subset_closedBall hx)
    have ic:=moving_cut_integrable_at_radius G a E₁ test slot x d (d^ν) (Real.rpow_pos_of_pos positive _)
    have it (j:ℕ) (h:j∈Finset.range (q+1)) :
        Integrable (fun y:Model=>(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0):=
      (ij j (by have := Finset.mem_range.mp h; omega)).smul _
    change _=∫y:Model,cut x y-∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0
    rw [integral_sub ic (integrable_finsetSum _ it),integral_finsetSum _ it]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [integral_smul,mul_assoc]
  refine ⟨(offset_integral_finite_regular rows).congr (fun x hx=>onO x hx),?_⟩
  intro z hz k hk
  have near : (fun x:Model=>(∫y:Model,cut x y)-∑j∈Finset.range (q+1),
      d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0))=ᶠ[𝓝 z]
      (fun x:Model=>∫y:Model,err (x,y)) := (isOpen_ball.mem_nhds hz).mono onO
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,cut x y)-
    ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)) z‖≤_
  rw [(near.iteratedFDeriv ℝ k).eq_of_nhds,rows.integral_jet hk hz]
  calc
    _ ≤ (v:ℝ)^k * ∫y:Model,((v:ℝ)^k)⁻¹*env y :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (env_int.const_mul _)
        (ae_of_all _ fun y=>point k hk y z hz)) (pow_nonneg v.property.le _)
    _ = ∫y:Model,env y := by
      rw [integral_const_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ v.property.ne'),one_mul]

theorem power_integrated_observation_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  classical
  have program:=power_spatial_jet_on_slab_at_floor G ν hν small a E₁ c hr W rate ratePos damping
  obtain ⟨η₀,h₀,_,_,scalar⟩:=power_integrated_spatial_remainder G ν hν small a E₁ c hr inside
  intro test slot J q
  choose C posC intC bound using fun k:ℕ=>program test slot k q
  let big:=1+∑i∈Finset.range (J+1),C i
  have sum_nonneg : 0≤∑i∈Finset.range (J+1),C i:=Finset.sum_nonneg fun i _=>(posC i).le
  have positive : 0<big:=by dsimp [big]; linarith
  have paid (i:ℕ) (hi:i≤J) : C i≤big:=by
    have sub:=Finset.single_le_sum (f:=C) (fun j _=>(posC j).le)
      (Finset.mem_range.mpr (show i<J+1 by omega))
    dsimp [big]
    linarith
  let env:=fun y:Model=>big*Real.exp (-(rate/16)*‖y‖^2)
  have env_pos (y:Model) : 0≤env y:=mul_nonneg positive.le (Real.exp_pos _).le
  have env_int : Integrable env:=
    (integrable_floor_gaussian n (div_pos ratePos (by norm_num : 0<(16:ℝ)))).const_mul big
  let fee:=∫y,env y
  have fee_nn : 0≤fee:=integral_nonneg env_pos
  refine ⟨1+fee,by linarith,?_⟩
  intro d hd
  let read:=movingAngularSlot G a E₁ slot
  let cut:=movingCutAngularSlot G a E₁ slot d (d^ν)
  let joint:=fun p:ℝ×(Model×Model)=>read p.2.1 p.2.2 p.1
  let poly:=fun x y:Model=>materialTaylorPolynomial q (read x y) d
  let err:=fun p:Model×Model=>cut p.1 p.2-poly p.1 p.2
  let O:=ball c (r/2)
  have hcut:=moving_cut_joint_smooth G a E₁ test slot d (d^ν)
  have hjoint : ContDiff ℝ ∞ joint:=moving_joint_smooth G a E₁ test slot
  have hpoly : ContDiff ℝ ∞ (fun p:Model×Model=>poly p.1 p.2):=joint_width_polynomial_smooth joint hjoint q d
  have herr : ContDiff ℝ ∞ err:=hcut.sub hpoly
  have point (i:ℕ) (hi:i≤J) (y x:Model) (hx:x∈O) :
      ‖iteratedFDeriv ℝ i (fun u:Model=>err (u,y)) x‖≤d^(q+1)*env y := by
    let fy:=fun w:ℝ×Model=>joint (w.1,(w.2,y))
    have sf : ContDiff ℝ ∞ fy:=hjoint.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have regC : ContDiff ℝ ∞ (fun u:Model=>cut u y):=hcut.comp (contDiff_id.prodMk contDiff_const)
    have regP : ContDiff ℝ ∞ (fun u:Model=>poly u y):=hpoly.comp (contDiff_id.prodMk contDiff_const)
    change ‖iteratedFDeriv ℝ i ((fun u:Model=>cut u y)-(fun u:Model=>poly u y)) x‖≤_
    rw [iteratedFDeriv_sub_apply (regC.contDiffAt.of_le (by simp)) (regP.contDiffAt.of_le (by simp))]
    rw [show iteratedFDeriv ℝ i (fun u:Model=>poly u y) x =
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot i x y) d from
      spatial_jet_width_polynomial fy sf q i d x]
    apply (bound i d hd x (ball_subset_closedBall hx) y).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (paid i hi) (Real.exp_pos _).le)
      (pow_nonneg hd.1.le _)
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y x:Model=>err (x,y)) :=
    { openDomain:=isOpen_ball
      regular:=ae_of_all _ (fun y=>(herr.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun i _ x _=>offset_partial_measurable err herr i x
      envelope:=fun _ y=>d^(q+1)*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (pow_nonneg hd.1.le _) (env_pos y))
      integrable:=fun _ _=>env_int.const_mul _
      bound:=fun i hi=>ae_of_all _ (fun y x hx=>by simpa using point i hi y x hx) }
  obtain ⟨_,_,realTable⟩:=scalar test slot q
  have onO (x:Model) (hx:x∈O) :
      (∫y:Model,cut x y)-∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)=
        ∫y:Model,err (x,y) := by
    obtain ⟨_,ij,_⟩:=realTable η₀ ⟨h₀,le_rfl⟩ x (ball_subset_closedBall hx)
    have ic:=moving_cut_integrable_at_radius G a E₁ test slot x d (d^ν) (Real.rpow_pos_of_pos hd.1 _)
    have it (j:ℕ) (h:j∈Finset.range (q+1)) :
        Integrable (fun y:Model=>(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0):=
      (ij j (by have := Finset.mem_range.mp h; omega)).smul _
    change _=∫y:Model,cut x y-∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0
    rw [integral_sub ic (integrable_finsetSum _ it),integral_finsetSum _ it]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [integral_smul,mul_assoc]
  refine ⟨(offset_integral_finite_regular rows).congr (fun x hx=>onO x hx),?_⟩
  intro z hz k hk
  have near : (fun x:Model=>(∫y:Model,cut x y)-∑j∈Finset.range (q+1),
      d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0))=ᶠ[𝓝 z]
      (fun x:Model=>∫y:Model,err (x,y)) := (isOpen_ball.mem_nhds hz).mono onO
  change ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,cut x y)-
    ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)) z‖≤(1+fee)*d^(q+1)
  rw [(near.iteratedFDeriv ℝ k).eq_of_nhds,rows.integral_jet hk hz]
  calc
    _ ≤ ∫y:Model,d^(q+1)*env y :=
      norm_integral_le_of_norm_le (env_int.const_mul _) (ae_of_all _ fun y=>point k hk y z hz)
    _ = d^(q+1)*fee := integral_const_mul _ _
    _ ≤ _ := by nlinarith only [pow_nonneg hd.1.le (q+1)]

theorem power_integrated_observation_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) :=
  power_integrated_observation_on_slab_at_floor G ν hν small a E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_integrated_observation_regular (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_integrated_observation_on_slab G ν hν small a E₁ c hr inside W⟩

theorem power_integrated_observation_remainder (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  obtain ⟨η,hη,one,buffer,program⟩:=power_integrated_observation_regular G ν hν small a E₁ c hr inside
  refine ⟨η,hη,one,buffer,?_⟩
  intro test slot J q
  obtain ⟨B,hB,price⟩:=program test slot J q
  exact ⟨B,hB,fun d hd=>(price d hd).2⟩


/-- Prices for multiplying the actual observed slot error by a
spatially varying amplitude. All derivatives of the factor are read
on the same original ball. -/
private theorem ball_multiplier_price (A₀:Model→ℝ) (smooth:ContDiff ℝ ∞ A₀)
    (c:Model) (r:ℝ) (J:ℕ) :
    ∃W>0,∀f:Model→ℝ,ContDiffOn ℝ J f (ball c r)→∀H:ℝ,0≤H→
      (∀x∈ball c r,∀i≤J,‖iteratedFDeriv ℝ i f x‖≤H)→
      ∀x∈ball c r,∀i≤J,‖iteratedFDeriv ℝ i (fun w=>A₀ w*f w) x‖≤W*H := by
  classical
  choose C bound using fun i:ℕ=>(isCompact_closedBall c r).exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ i A₀) (smooth.iteratedFDeriv_right (m:=∞) (i:=i) (by simp)).continuous.continuousOn
  let W:=1+∑i∈Finset.range (J+1),|C i|
  let coeff (k:ℕ):=∑i∈Finset.range (k+1),(k.choose i:ℝ)
  let total:=1+∑k∈Finset.range (J+1),coeff k
  have pW : 0<W:=by dsimp [W]; positivity
  have pc (k:ℕ) : 0≤coeff k:=by dsimp [coeff]; positivity
  have ptotal : 0<total:=by dsimp only [total]; linarith [Finset.sum_nonneg (s:=Finset.range (J+1)) (fun k _=>pc k)]
  refine ⟨total*W,mul_pos ptotal pW,?_⟩
  intro f reg H hn hp x hx k hk
  have ob (i:ℕ) (hi:i≤J) : ‖iteratedFDeriv ℝ i A₀ x‖≤W:=by
    have inc:=Finset.single_le_sum (f:=fun j=>|C j|) (fun j _=>abs_nonneg (C j))
      (Finset.mem_range.mpr (show i<J+1 by omega))
    have here:=bound i x (ball_subset_closedBall hx)
    dsimp [W]
    linarith [le_abs_self (C i)]
  have ble:=norm_iteratedFDerivWithin_mul_le (smooth.contDiffOn.of_le (by simp)) reg
      isOpen_ball.uniqueDiffOn hx (show (k:ℕ∞ω)≤J by exact_mod_cast hk)
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx] at ble
  apply ble.trans
  calc
    _ ≤ ∑i∈Finset.range (k+1),(k.choose i:ℝ)*W*H := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ob i (by have := Finset.mem_range.mp hi; omega)) (by positivity))
        (hp x hx (k-i) (by omega)) (norm_nonneg _) (by positivity)
    _ = coeff k*W*H := by simp only [coeff,Finset.sum_mul]
    _ ≤ total*W*H := by
      have inc:=Finset.single_le_sum (f:=coeff) (fun i _=>pc i)
        (Finset.mem_range.mpr (show k<J+1 by omega))
      apply mul_le_mul_of_nonneg_right _ hn
      apply mul_le_mul_of_nonneg_right _ pW.le
      dsimp [total]
      linarith

/-- The four entries are the original Hermitian term, the two
cross terms, and the squared-position term of the product rule. -/
def maskedMomentDegree : Fin 4→ℕ:=![0,3,3,4]

def maskedMomentSlot (u v:Model) : Fin 4→((Model×Model)⊕Option Model):=
  ![Sum.inl (u,v),Sum.inr (some v),Sum.inr (some u),Sum.inr none]

def maskedMomentMultiplier (α:Model→ℝ) (u v:Model) (i:Fin 4) (w:Model) : ℝ:=
  ![(α w)^2, (1/2:ℝ)*α w*(fderiv ℝ α w u), (1/2:ℝ)*α w*(fderiv ℝ α w v),
    (fderiv ℝ α w u)*(fderiv ℝ α w v)] i

private theorem maskedMultiplier_smooth (α:Model→ℝ) (reg:ContDiff ℝ ∞ α) (u v:Model) (i:Fin 4) :
    ContDiff ℝ ∞ (maskedMomentMultiplier α u v i) := by
  have df (w:Model):ContDiff ℝ ∞ (fun x=>fderiv ℝ α x w):=
    (reg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  fin_cases i <;> dsimp [maskedMomentMultiplier]
  · exact reg.pow 2
  · exact (contDiff_const.mul reg).mul (df u)
  · exact (contDiff_const.mul reg).mul (df v)
  · exact (df u).mul (df v)

def finiteWidthMaskedSlot (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (d ρ:ℝ) (z:Model) : ℝ:=
  ∑i:Fin 4,d^(maskedMomentDegree i)*
    (maskedMomentMultiplier α u v i z*(∫y:Model,movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d ρ z y))

def truncatedMaskedSlot (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (order:ℕ) (d:ℝ) (z:Model) : ℝ:=
  ∑i:Fin 4,if maskedMomentDegree i≤order then
    d^(maskedMomentDegree i)*(maskedMomentMultiplier α u v i z*
      ∑j∈Finset.range (order-maskedMomentDegree i+1),d^j*((j.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ (maskedMomentSlot u v i) z y) 0)) else 0


/-- Number of spatial amplitude derivatives in each of the four
Hermitian terms. The corresponding full width degrees are 0,3,3,4. -/
def maskedCutDerivativeCount : Fin 4→ℕ:=![0,1,1,2]

def scaledMaskedMultiplier (α:Model→ℝ) (scale:ℝ) (u v:Model) (i:Fin 4) (z:Model) : ℝ :=
  scale^(maskedCutDerivativeCount i)*maskedMomentMultiplier α u v i z

def integratedSlotError (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (q:ℕ) (d radius:ℝ) (z:Model) : ℝ :=
  (∫y:Model,movingCutAngularSlot G a E₁ slot d radius z y)-
    ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
      ∫y:Model,iteratedDeriv l (movingAngularSlot G a E₁ slot z y) 0)

/-- Reassemble the actual four physical slots at a specified width.
A differentiated amplitude consumes exactly one factor of the inverse
source radius. The two cross terms keep one such factor and the last
term keeps two, including after all observer derivatives. -/
theorem fixed_width_masked_slot_price (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ)
    (smooth:ContDiff ℝ ∞ α) (u₀ u₁:Model) (d radius:ℝ) (dpos:0<d) (J q:ℕ)
    (scale v:{s:ℝ//0<s}) (O Z:Set Model) (openO:IsOpen O) (inside:Z⊆O)
    (maskFee:ℝ) (slotFee:Fin 4→ℝ)
    (weights:∀i:Fin 4,WeightedJetBound J v Z (scaledMaskedMultiplier α scale u₀ u₁ i) maskFee)
    (rows:∀i:Fin 4,let k:=q+4-maskedMomentDegree i
      let f:=integratedSlotError G a E₁ (maskedMomentSlot u₀ u₁ i) k d radius
      ContDiffOn ℝ J f O ∧ WeightedJetBound J v Z f ((d/(v:ℝ))^(k+1)*slotFee i)) :
    let f:=finiteWidthMaskedSlot G a E₁ α u₀ u₁ d radius-truncatedMaskedSlot G a E₁ α u₀ u₁ (q+4) d
    ContDiffOn ℝ J f O ∧ WeightedJetBound J v Z f
      (∑i:Fin 4,d^(maskedMomentDegree i-maskedCutDerivativeCount i)*
        (d/(scale:ℝ))^(maskedCutDerivativeCount i)*
          (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree i+1)*slotFee i))) := by
  classical
  intro f
  let k:=fun i=>q+4-maskedMomentDegree i
  let μ:=scaledMaskedMultiplier α (scale:ℝ) u₀ u₁
  let err:=fun i=>integratedSlotError G a E₁ (maskedMomentSlot u₀ u₁ i) (k i) d radius
  let gain:=fun i=>d^(maskedMomentDegree i-maskedCutDerivativeCount i)*(d/(scale:ℝ))^(maskedCutDerivativeCount i)
  let g:=fun i:Fin 4=>fun z:Model=>gain i • (μ i z*err i z)
  have hg (i:Fin 4):0≤gain i:=mul_nonneg (pow_nonneg dpos.le _) (pow_nonneg (div_nonneg dpos.le scale.property.le) _)
  have degrees (i:Fin 4):maskedCutDerivativeCount i≤maskedMomentDegree i:=by
    fin_cases i <;> decide
  have full (i:Fin 4):maskedMomentDegree i≤q+4:=by
    fin_cases i <;> simp [maskedMomentDegree] <;> omega
  have cancel (i:Fin 4):gain i*(scale:ℝ)^(maskedCutDerivativeCount i)=d^(maskedMomentDegree i):=by
    dsimp only [gain]
    rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ scale.property.ne'),
      ←pow_add,Nat.sub_add_cancel (degrees i)]
  have same:f=∑i:Fin 4,g i:=by
    funext z
    simp only [f,Pi.sub_apply,finiteWidthMaskedSlot,truncatedMaskedSlot,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (full i)]
    dsimp only [g,μ,err,k,scaledMaskedMultiplier,integratedSlotError,smul_eq_mul]
    rw [←cancel i]
    ring
  have product (i:Fin 4):JetBudget J v O Z (fun z=>μ i z*err i z)
      (2^J*maskFee*((d/(v:ℝ))^(k i+1)*slotFee i)):=by
    have mreg:ContDiff ℝ ∞ (μ i):=contDiff_const.mul (maskedMultiplier_smooth α smooth u₀ u₁ i)
    have paidM:JetBudget J v O Z (μ i) maskFee:=
      ⟨mreg.contDiffOn.of_le (by simp),(weights i).1,(weights i).2⟩
    have paidE:JetBudget J v O Z (err i) ((d/(v:ℝ))^(k i+1)*slotFee i):=
      ⟨(rows i).1,(rows i).2.1,(rows i).2.2⟩
    exact JetBudget.bilinear openO inside
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ]ℝ→L[ℝ]ℝ)
      ContinuousLinearMap.opNorm_lsmul_le paidM paidE
  have regular (i:Fin 4):ContDiffOn ℝ J (g i) O:=(product i).1.const_smul (gain i)
  rw [same]
  refine ⟨?_,Finset.sum_nonneg (fun i _=>mul_nonneg (hg i) (product i).2.1),?_⟩
  · simpa only [Finset.sum_apply] using (ContDiffOn.sum (s:=Finset.univ) (fun i _=>regular i))
  intro k₀ enough z hz
  have here:=openO.mem_nhds (inside hz)
  rw [iteratedFDeriv_sum_apply (fun i _=>((regular i).contDiffAt here).of_le (by exact_mod_cast enough))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (v:ℝ)^k₀*‖iteratedFDeriv ℝ k₀ (fun z=>gain i • (μ i z*err i z)) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' (((product i).1.contDiffAt here).of_le (by exact_mod_cast enough)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (hg i),mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((product i).2.2 k₀ enough z hz) (hg i)

/-- The expansion ends at total degree q+4. In particular the two
cross terms use only q+1 further coefficients of this order and the
squared-position term uses q. The cutoff is not differentiated as
a formal constant in the native coordinate. -/
theorem power_masked_hermitian_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  classical
  have prices:=power_integrated_observation_on_slab_at_floor G ν hν small a E₁ c hr inside W rate ratePos damping
  intro α reg u v test J q
  let m:=maskedMomentDegree
  let μ:=maskedMomentMultiplier α u v
  let σ₀:=maskedMomentSlot u v
  let O:=ball c (r/2)
  have hm (i:Fin 4) : m i≤q+4:=by fin_cases i <;> simp [m,maskedMomentDegree] <;> omega
  choose C hC prog using fun i:Fin 4=>prices test (σ₀ i) J (q+4-m i)
  choose W hW mult using fun i:Fin 4=>
    ball_multiplier_price (μ i) (maskedMultiplier_smooth α reg u v i) c (r/2) J
  let B:=1+∑i:Fin 4,W i*C i
  have total : 0≤∑i:Fin 4,W i*C i:=Finset.sum_nonneg fun i _=>mul_nonneg (hW i).le (hC i).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro d hd
  let err (i:Fin 4) (w:Model):=(∫y:Model,movingCutAngularSlot G a E₁ (σ₀ i) d (d^ν) w y)-
    ∑j∈Finset.range (q+4-m i+1),d^j*((j.factorial:ℝ)⁻¹*
      ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ (σ₀ i) w y) 0)
  let term (i:Fin 4) (w:Model):=d^(m i)*(μ i w*err i w)
  have sm (i:Fin 4) : ContDiffOn ℝ J (term i) O :=
    contDiffOn_const.mul (((maskedMultiplier_smooth α reg u v i).contDiffOn.of_le (by simp)).mul (prog i d hd).1)
  have exactErr : finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-truncatedMaskedSlot G a E₁ α u v (q+4) d=
      ∑i:Fin 4,term i:=by
    funext w
    simp only [Pi.sub_apply,finiteWidthMaskedSlot,truncatedMaskedSlot,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (hm i)]
    dsimp only [term,err,m,μ,σ₀]
    ring
  refine ⟨?_,?_⟩
  · rw [exactErr]
    have summed : ContDiffOn ℝ J (fun w=>∑i:Fin 4,term i w) O :=
      ContDiffOn.sum (fun i _=>sm i)
    simpa only [Finset.sum_apply] using summed
  intro z hz k hk
  have each (i:Fin 4) : ‖iteratedFDeriv ℝ k (term i) z‖≤W i*C i*d^(q+5):=by
    have regs : ContDiffAt ℝ k (fun w=>μ i w*err i w) z:=
      (((maskedMultiplier_smooth α reg u v i).contDiffOn.of_le (by simp)).mul (prog i d hd).1
        |>.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk)
    change ‖iteratedFDeriv ℝ k (fun w=>(d^(m i)) • (μ i w*err i w)) z‖≤_
    rw [iteratedFDeriv_const_smul_apply' regs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd.1.le _)]
    have e:=mult i (err i) (prog i d hd).1 _ (by positivity) (prog i d hd).2 z hz k hk
    apply (mul_le_mul_of_nonneg_left e (pow_nonneg hd.1.le _)).trans_eq
    have deg:m i+(q+4-m i+1)=q+5:=by have := hm i; omega
    calc
      _ = W i*C i*(d^(m i)*d^(q+4-m i+1)):=by ring
      _ = _:=by rw [←pow_add,deg]
  rw [exactErr,iteratedFDeriv_sum_apply (fun i _=>((sm i).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _=>each i)).trans
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd.1.le _)
  dsimp [B]
  linarith

theorem power_masked_hermitian_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) :=
  power_masked_hermitian_on_slab_at_floor G ν hν small a E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_masked_hermitian_regular (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_masked_hermitian_on_slab G ν hν small a E₁ c hr inside W⟩

theorem power_masked_hermitian_remainder (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  obtain ⟨η,hη,one,buf,fee⟩:=power_masked_hermitian_regular G ν hν small a E₁ c hr inside
  refine ⟨η,hη,one,buf,?_⟩
  intro α reg u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg u v test J q
  exact ⟨B,hB,fun d hd=>(paid d hd).2⟩

/-- Specialization at both physical exponents. The cutoff in the
positive-width positions is exactly h^β on this purchase, and the
Taylor coefficients are the readings of the original material table. -/
theorem physical_band_observation_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
      ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀z∈ball c (r/2),∀k≤J,
        let d₀:=Real.sqrt (h₀^x)
        ‖iteratedFDeriv ℝ k (fun w:Model=>(∫y:Model,movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) w y)-
          ∑j∈Finset.range (q+1),d₀^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot w y) 0)) z‖
            ≤ B*h₀^(x*(q+1:ℕ)/2) := by
  intro ν Q E'
  have posν:0<ν:=(physical_band_radius P band).1
  have hiν:ν<1:=(physical_band_radius P band).2.1
  obtain ⟨u,hu,_,buffer,priced⟩:=power_integrated_observation_remainder Q ν posν hiν a E' c hr inside
  let η:=min u (Q.plan a).cap
  refine ⟨η,lt_min hu (Q.plan a).positive,min_le_right _ _,
    fun d hd z hz=>buffer d (hd.trans (min_le_left _ _)) z hz,?_⟩
  intro test slot J q
  obtain ⟨B,hB,fee⟩:=priced test slot J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below z hz k hk d₀
  have hd:d₀∈Ioc (0:ℝ) u:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),below.trans (min_le_left _ _)⟩
  have b:=fee d₀ hd z hz k hk
  have matches : d₀^ν=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  have same (w y:Model) : movingAngularSlot Q a E' slot w y=movingAngularSlot G a E₁ slot w y := by
    funext d
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν hiν E₁ slot θ d (w-d•y) y
  have power : d₀^(q+1)=h₀^(x*(q+1:ℕ)/2) := by
    dsimp [d₀]
    rw [←Real.rpow_natCast _ (q+1),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  simpa only [matches,same,power] using b


/-- The density and the physical mean both use the translated center.
The two positions belong to the source plan before multiplication by
the actual manifold amplitude. -/
def materialPlanHermitianRead (a:I) (E₁:G.Coefficients a t) (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) : ℝ :=
  let x:=z-d•y
  E₁.density (θ.val,(d,x))*((G.menu a).mark θ (d,x)).weight*
    (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean (site.chart index) θ z u v

private theorem native_diagonal_off {J':Type*} [Fintype J'] (m:PolynomialMark J' n (criticalDim n))
    (χ:Model→ℝ) (ξ:Fin n→Model→L[ℝ]ℝ) (g:J'→ℕ) (p:J'→Fin n→ℕ)
    (ρ d:ℝ) (y:Model) (off:ρ•y∉tsupport χ) (A₀:ℝ) (dA:Model→L[ℝ]ℝ) (u v:Model) :
    let c:=m.chartAmplitude χ ξ g p true
    spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y A₀ dA u v=0 := by
  intro c
  have near : ∀ᶠ w:Model in 𝓝 y,ρ•w∉tsupport χ :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds off)
  have vanish (b:Bool) : c b ρ=ᶠ[𝓝 y] fun _=>0 := by
    filter_upwards [near] with w hw
    simp [c,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hw]
  simp [spatialAmplitudeKernel,kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜:=ℝ),
    (vanish true).fderiv_eq (𝕜:=ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]

/-- Pointwise finite-radius identity for the actual pair of global
positions. Unoccupied centers and the open complement of the angular
cutoff separately give the zero physical row. -/
theorem materialPlanHermitianRead_slots (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z y:Model) (hz:z∈(site.chart index).target)
    (window:(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer) (θ:Kθ) :
    let α₀:=materialChartPart (site.chart index) α
    let menu:=originalPositionMenu G a E₁
    materialPlanHermitianRead G a E₁ α reg u v d z y θ =
      ∑i:Fin 4,d^(maskedMomentDegree i)*(maskedMomentMultiplier α₀ u v i z*
        cutTranslatedPacketSlot menu (maskedMomentSlot u v i) (G.radius a d) ((θ.val,(d,z-d•y)),y)) := by
  intro α₀ menu
  let e:=site.chart index
  let x:=z-d•y
  let ρ:=G.radius a d
  let m:=(G.menu a).mark θ (d,x)
  let b:=m.chartAmplitude (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi true
  have loc : α₀=ᶠ[𝓝 z] (α ∘ (e.symm:Model→M)) :=
    (e.open_target.mem_nhds hz).mono fun w hw=>materialChartPart_on_target e α hw
  have shift:x+d•y=z:=sub_add_cancel _ _
  have chart (hx:x∈(G.plan a).tube.centerWindow) :
      (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean e θ z u v=
        spatialAmplitudeKernel m.frequency (b false ρ) (b true ρ) d y (α₀ z) (fderiv ℝ α₀ z) u v := by
    have h:=materialAmplitudePrimary_gaussian (G.plan a) α reg hd hx θ y u v (shift.symm ▸ hz)
    simpa only [shift,loc.eq_of_nhds,loc.fderiv_eq (𝕜:=ℝ)] using h
  by_cases hit : ρ•y∈tsupport (G.menu a).cutoff
  · have buf:=window hit
    have inside:=E₁.placed (d,x) buf
    let den:=E₁.density (θ.val,(d,x))
    have eq : menu.mark (θ.val,(d,x))=weightedGaussianMark den m :=
      congrArg (weightedGaussianMark den) (E₁.marks (d,x) buf θ)
    have identity:=cutTranslatedPacketSlot_masked menu test ρ (θ.val,(d,x)) y (α₀ z) (fderiv ℝ α₀ z) u v
    dsimp only at identity
    rw [eq] at identity
    change (den*m.weight)*_=_
    rw [chart inside]
    change den*m.weight*spatialAmplitudeKernel m.frequency (b false ρ) (b true ρ) d y
      (α₀ z) (fderiv ℝ α₀ z) u v=_
    apply identity.trans
    simp [Fin.sum_univ_succ,maskedMomentDegree,maskedMomentSlot,maskedMomentMultiplier]
    <;> ring
  · have zero (i:Fin 4) : cutTranslatedPacketSlot menu (maskedMomentSlot u v i) ρ ((θ.val,(d,x)),y)=0 :=
      cutTranslatedPacketSlot_off menu test _ hit
    change _=∑i:Fin 4,d^(maskedMomentDegree i)*(maskedMomentMultiplier α₀ u v i z*
      cutTranslatedPacketSlot menu (maskedMomentSlot u v i) ρ ((θ.val,(d,x)),y))
    simp only [zero,mul_zero,Finset.sum_const_zero]
    unfold materialPlanHermitianRead
    by_cases hx:x∈(G.plan a).tube.centerWindow
    · change _* (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean e θ z u v=0
      rw [chart hx,native_diagonal_off m (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade
        (G.menu a).multi ρ d y hit]
      exact mul_zero _
    · have inactive : ¬(d∈Ioc (0:ℝ) (G.plan a).cap ∧ x∈(G.plan a).tube.centerWindow):=fun h=>hx h.2
      let V:=(G.plan a).family d x
      let pair:=materialAmplitudePrimary V α reg
      have re : pair.realPosition θ=0:=by
        funext w
        simp [pair,V,materialAmplitudePrimary,GaussianSourcePlan.family,inactive]
      have im : pair.imagPosition θ=0:=by
        funext w
        simp [pair,V,materialAmplitudePrimary,GaussianSourcePlan.family,inactive]
      change _*((1/2:ℝ)*(inner ℝ (weightChartVelocity e (pair.realPosition θ) z u)
        (weightChartVelocity e (pair.realPosition θ) z v)+inner ℝ (weightChartVelocity e (pair.imagPosition θ) z u)
        (weightChartVelocity e (pair.imagPosition θ) z v)))=0
      rw [re,im]
      simp [weightChartVelocity,actualVelocity]


/-- Compare the full density of the continuum's actual global
positions, including the zero branch of their center indicator, to
the four native integrals at one and the same width. -/
private theorem materialPlanHermitian_integral_regular (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z:Model) (hz:z∈(site.chart index).target)
    (window:∀y:Model,(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer)
    (int:∀i:Fin 4,Integrable (movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d (G.radius a d) z)) :
    Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀) ∧
    (∫y:Model,∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
    finiteWidthMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v d (G.radius a d) z := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  let slot:=maskedMomentSlot u v
  let gain (i:Fin 4):=d^(maskedMomentDegree i)*maskedMomentMultiplier (materialChartPart (site.chart index) α) u v i z
  let f (i:Fin 4) (y:Model) (θ:Kθ):=cutTranslatedPacketSlot menu (slot i) (G.radius a d) ((θ.val,(d,z-d•y)),y)
  have angular (y:Model) :
      (∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
      ∑i:Fin 4,gain i*movingCutAngularSlot G a E₁ (slot i) d (G.radius a d) z y := by
    have continuousSample (i:Fin 4) : Continuous (f i y):=
      (cutTranslatedPacketSlot_regular menu test (slot i) (G.radius a d)).continuous.comp
        ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    have integrableSample (i:Fin 4) : Integrable (f i y) G.law₀:=
      (continuousSample i).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have same (θ:Kθ) : materialPlanHermitianRead G a E₁ α reg u v d z y θ=∑i:Fin 4,gain i*f i y θ := by
      rw [materialPlanHermitianRead_slots G a E₁ α reg test u v hd z y hz (window y) θ]
      simp only [gain,f,slot,menu,mul_assoc]
    simp_rw [same]
    rw [integral_finsetSum _ (fun i _=>(integrableSample i).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_const_mul _ _
  have sm : Integrable (fun y=>∑i:Fin 4,gain i*movingCutAngularSlot G a E₁ (slot i) d (G.radius a d) z y) :=
    integrable_finsetSum _ (fun i _=>(int i).const_mul _)
  refine ⟨sm.congr (.of_forall fun y=>(angular y).symm),?_⟩
  simp_rw [angular]
  rw [integral_finsetSum _ (fun i _=>(int i).const_mul _)]
  unfold finiteWidthMaskedSlot
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact mul_assoc _ _ _

private theorem materialPlanHermitian_integral (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z:Model) (hz:z∈(site.chart index).target)
    (window:∀y:Model,(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer)
    (int:∀i:Fin 4,Integrable (movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d (G.radius a d) z)) :
    (∫y:Model,∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
    finiteWidthMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v d (G.radius a d) z := by
  exact (materialPlanHermitian_integral_regular G a E₁ α reg test u v hd z hz window int).2

/-- In each of the two installation bands the original Hermitian mean
of the manifold-valued positions is approximated by the Taylor rows
with their true total degrees. Every derivative is taken after the
two original integrations and the amplitude multiplication. -/
theorem physical_band_plan_rows_on_slab_at_floor {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r (2*P.β/x) η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→Real.sqrt (h₀^x)≤(Q.plan a).cap→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  have posν:= (physical_band_radius P band).1
  have smallν:= (physical_band_radius P band).2.1
  have moved:MaterialWidthSlab Q a E' c r ν η:=
    ⟨W.positive,W.one,W.buffer,W.damping,W.track⟩
  have prices:=power_masked_hermitian_on_slab_at_floor Q ν posν smallν a E' c hr inside moved rate ratePos damping
  intro α reg smooth u v₁ test J q
  let α₀:=materialChartPart (site.chart index) α
  obtain ⟨B,hB,ready⟩:=prices α₀ smooth u v₁ test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below legal d err
  have dd : 0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have planWidth : d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,legal⟩
  have radius : Q.radius a d=d^ν:=rfl
  have existing (w':Model) (hw':w'∈ball c (r/2)) :
      Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀) ∧
      (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀)=
        finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν) w' := by
    have full : w'∈closedBall c r:=
      closedBall_subset_closedBall (by linarith : r/2≤r) (ball_subset_closedBall hw')
    apply materialPlanHermitian_integral_regular Q a E' α reg test u v₁ planWidth w' (N.inside (inside full))
    · intro y hcut
      have offset:‖d^ν • y‖≤materialCutoffBound Q a:=materialCutoffBound_support Q a _ hcut
      have center:=moved.track d ⟨dd,below⟩ w' (ball_subset_closedBall hw') y offset d ⟨dd.le,le_rfl⟩
      exact moved.buffer d (by rwa [abs_of_pos dd]) _ center
    · intro i
      exact moving_cut_integrable_at_radius Q a E' test (maskedMomentSlot u v₁ i) w' d (d^ν)
        (Real.rpow_pos_of_pos dd _)
  have original (slot) (w' y:Model) : movingAngularSlot Q a E' slot w' y=movingAngularSlot G a E₁ slot w' y:=by
    funext s
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν smallν E₁ slot θ s (w'-s•y) y
  have preserved (w':Model) : truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d w'=
      truncatedMaskedSlot G a E₁ α₀ u v₁ (q+4) d w':=by simp only [truncatedMaskedSlot,original]
  have fieldEq : EqOn err
      (finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν)-truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d) (ball c (r/2)) :=
    fun w' hw'=>congrArg₂ (·-·) (existing w' hw').2 (preserved w').symm
  have paid:=ready d ⟨dd,below⟩
  refine ⟨fun w' hw'=>(existing w' hw').1,paid.1.congr fieldEq,?_⟩
  intro z hz k hk
  have near : (fun w':Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀)-
      truncatedMaskedSlot G a E₁ α₀ u v₁ (q+4) d w')=ᶠ[𝓝 z]
      (finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν)-truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d):=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w' hw'
    exact congrArg₂ (·-·) (existing w' hw').2 (preserved w').symm
  have b:=paid.2 z hz k hk
  have power : d^(q+5)=h₀^(x*(q+5:ℕ)/2) := by
    dsimp [d]
    rw [←Real.rpow_natCast _ (q+5),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  rw [(near.iteratedFDeriv ℝ k).eq_of_nhds,←power]
  exact b

theorem physical_band_plan_rows_on_slab {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r (2*P.β/x) η) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→Real.sqrt (h₀^x)≤(Q.plan a).cap→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) :=
  physical_band_plan_rows_on_slab_at_floor G P band E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem physical_band_plan_rows_paid {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨cap,W⟩:=exists_material_width_slab G ν (physical_band_radius P band).2.1 a E₁ c hr inside
  let η:=min cap (Q.plan a).cap
  refine ⟨η,lt_min W.positive (Q.plan a).positive,min_le_right _ _,?_⟩
  intro α reg smooth u v test J q
  obtain ⟨B,hB,price⟩:=physical_band_plan_rows_on_slab G P band E₁ c hr inside W α reg smooth u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>price h₀ hh (hd.trans (min_le_left _ _)) (hd.trans (min_le_right _ _))⟩

theorem physical_band_plan_hermitian_regular {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨η,hη,cap,fee⟩:=physical_band_plan_rows_paid G P band E₁ c hr inside
  refine ⟨η,hη,cap,?_⟩
  intro α reg sm u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg sm u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>(paid h₀ hh hd).2⟩

theorem physical_band_plan_hermitian_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    ∀z∈ball c (r/2),∀k≤J,
      let d:=Real.sqrt (h₀^x)
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨η,hη,cap,fee⟩:=physical_band_plan_hermitian_regular G P band E₁ c hr inside
  refine ⟨η,hη,cap,?_⟩
  intro α reg sm u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg sm u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>(paid h₀ hh hd).2⟩

/-- The actual integrated material row at a positive width. The angular
law and the two functions placed by the source plan are retained. -/
def bandHermitianMean {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (a:I) (E₁:G.Coefficients a t) (α:M→ℝ) (regular:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z:Model) : ℝ :=
  let ν:=2*P.β/x
  let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
  let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
  ∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α regular u v d z y θ ∂Q.law₀

/-- Finite source summation preserves the full spatial jet estimate.
In particular, the width used by the two Hermitian cross terms is the
same width as the one used for the mass and Gram terms. -/
theorem physical_band_room_hermitian_regular {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (coeff:∀a,G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀a,η≤(Q.plan a).cap) ∧
    ∀(α:M→ℝ) (regular:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
      let d:=Real.sqrt (h₀^x)
      let err:=fun z:Model=>(∑a,bandHermitianMean G P band a (coeff a) α regular u v d z)-
        ∑a,truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart index) α) u v (q+4) d z
      ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
        ‖iteratedFDeriv ℝ k err z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro Q
  choose cap pos legal price using fun a:I=>physical_band_plan_hermitian_regular G P band (coeff a) c hr inside
  have allCaps : ∀ᶠ d:ℝ in 𝓝[>] 0,∀a:I,d<cap a :=
    eventually_all.mpr (fun a=>(eventually_lt_nhds (pos a)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,hδ,all⟩:=((self_mem_nhdsWithin:∀ᶠ d:ℝ in 𝓝[>] 0,0<d).and allCaps).exists
  let η:=min 1 δ
  have less (a:I):η≤cap a:=(min_le_right _ _).trans (all a).le
  refine ⟨η,lt_min zero_lt_one hδ,min_le_left _ _,fun a=>(less a).trans (legal a),?_⟩
  intro α regular smooth u v test J q
  choose b hb paid using fun a:I=>price a α regular smooth u v test J q
  let B:=1+∑a,b a
  have nb:0≤∑a,b a:=Finset.sum_nonneg fun a _=>(hb a).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro h₀ hh hd d err
  let f (a:I) (z:Model):=bandHermitianMean G P band a (coeff a) α regular u v d z-
    truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart index) α) u v (q+4) d z
  have smoothAt (a:I):ContDiffOn ℝ J (f a) (ball c (r/2)) :=
    (paid a h₀ hh (hd.trans (less a))).1
  have same : err=∑a,f a:=by
    funext z
    simp only [err,Finset.sum_apply,f,Finset.sum_sub_distrib]
  rw [same]
  refine ⟨?_,?_⟩
  · have s:ContDiffOn ℝ J (fun z=>∑a,f a z) (ball c (r/2)):=ContDiffOn.sum (fun a _=>smoothAt a)
    simpa only [Finset.sum_apply] using s
  intro z hz k hk
  rw [iteratedFDeriv_sum_apply (fun a _=>((smoothAt a).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun a _=>(paid a h₀ hh (hd.trans (less a))).2 z hz k hk)).trans
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.rpow_nonneg hh.le _)

/-- Outside the physical offset cutoff the full Hermitian observation
of the two original positions vanishes, including its density and
both amplitude derivatives. -/
theorem materialPlanHermitianRead_off (a:I) (E₁:G.Coefficients a t) (α:M→ℝ)
    (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z y:Model) (hz:z∈(site.chart index).target)
    (off:(G.radius a d)•y∉tsupport (G.menu a).cutoff) (θ:Kθ) :
    materialPlanHermitianRead G a E₁ α sm u v d z y θ=0 := by
  rw [materialPlanHermitianRead_slots G a E₁ α sm test u v hd z y hz (fun h=>False.elim (off h)) θ]
  apply Finset.sum_eq_zero
  intro i _
  rw [cutTranslatedPacketSlot_off _ test _ off,mul_zero,mul_zero]

/-- The unscaled angular measure and native volume factor accompany
the already reweighted pair. The positive part extends its constant
square-root intensity to centers outside the occupied window. -/
def reachedPositiveHermitianRead (a:I) (unit:G.Coefficients a SpatialGaussianFamily.unitIntensity)
    (strength:Model→ℝ) (α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) : ℝ:=
  let center:=z-d•y
  let pair:=materialAmplitudePrimary ((G.plan a).family d center) α sm
  unit.density (θ.val,(d,center))*((G.menu a).mark θ (d,center)).weight*
    (pair.reweight (fun _=>max 0 (strength center))).chartMean (site.chart index) θ z u v

theorem reachedPositiveHermitianRead_scale (a:I) (unit:G.Coefficients a SpatialGaussianFamily.unitIntensity)
    (strength:Model→ℝ) (α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) :
    reachedPositiveHermitianRead G a unit strength α sm u v d z y θ=
      max 0 (strength (z-d•y))*materialPlanHermitianRead G a unit α sm u v d z y θ := by
  let c:=z-d•y
  let pair:=materialAmplitudePrimary ((G.plan a).family d c) α sm
  have rescale:=pair.chartMean_reweight (fun _=>max 0 (strength c))
    (fun _=>le_max_left _ _) (site.chart index) θ z
  change _*(pair.reweight _).chartMean (site.chart index) θ z u v=_
  rw [rescale]
  unfold materialPlanHermitianRead
  dsimp only [pair,c]
  ring

/-- The integrability price uses the true outer volume, including
centers outside the occupied offset region. It is simultaneous in
every subsequent basis direction. -/
theorem physical_band_integrable_positions {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ ∀(α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),
      ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→∀(test:Fin n) (u v:Model) (h₀:ℝ),
      0<h₀→Real.sqrt (h₀^x)≤η→∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,
        materialPlanHermitianRead Q a E' α sm u v (Real.sqrt (h₀^x)) z y θ ∂Q.law₀) := by
  intro ν Q E'
  obtain ⟨η,pos,cap,pay⟩:=physical_band_plan_rows_paid G P band E₁ c hr inside
  refine ⟨η,pos,cap,?_⟩
  intro α sm chart test u v
  obtain ⟨_,_,rows⟩:=pay α sm chart u v test 0 0
  exact fun h₀ hh hd z hz=>(rows h₀ hh hd).1 z hz


end IntegratedObservationRemainder


section IntegratedGramReadings

open CriticalEmbedding.Convergence.Smoothing
open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
variable {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}
variable (pol:∀a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The left inverse of the native slot map recovers the two entries
of this Gram matrix because the matrix is symmetric at each physical
mark, including negative and zero widths of the smooth extension. -/
private theorem ofNativeSlots_gram {P':Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [FiniteDimensional ℝ P'] {J':Type*} [Fintype J'] (menu:GrowingPrimaryMenu J' P' n)
    (x:P'×Model) (p₀ p₁:Fin n) :
    let b:=nativeSlotBasis n
    N.ofNativeSlots (fun ij:Fin n×Fin n=>menu.fullSlot (b ij.1) (b ij.2) x)
      (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁)))=menu.fullSlot (b p₀) (b p₁) x := by
  intro b
  let entry:=fun ij:Fin n×Fin n=>menu.fullSlot (b ij.1) (b ij.2) x
  have symm (i j:Fin n):entry (i,j)=entry (j,i):=by
    let m:=menu.mark x.1
    let a₀:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true false 0
    let a₁:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true true 0
    change m.weight*kernel m.frequency a₀ a₁ m.width x.2 (b i) (b j)=
      m.weight*kernel m.frequency a₀ a₁ m.width x.2 (b j) (b i)
    unfold kernel
    rw [real_inner_comm (realRow m.frequency a₀ a₁ m.width x.2 (b i))
          (realRow m.frequency a₀ a₁ m.width x.2 (b j)),
      real_inner_comm (imagRow m.frequency a₀ a₁ m.width x.2 (b i))
          (imagRow m.frequency a₀ a₁ m.width x.2 (b j))]
  let cov:=integerFeedbackStressRead N.stress (materialSlotForm entry)
  have reads : N.nativeSlotMap cov=entry:=by
    funext ij
    change integerFeedbackStressRead N.stress (materialSlotForm entry)
      (N.stress.symm (symmetricSquareProduct Model (b ij.1) (b ij.2)))=_
    rw [integerFeedbackStressRead_product,materialSlotForm_read,materialSlotForm_read,symm ij.2 ij.1]
    ring
  change N.ofNativeSlots entry _=entry (p₀,p₁)
  rw [←reads,N.ofNativeSlots_read]
  rfl

private theorem clm_width_coefficient {Y Y':Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (L:Y→L[ℝ]Y') (j:ℕ)
    (f:(Ω×(ℝ×Model))×Model→Y) (sf:ContDiff ℝ ∞ f) (p:Ω) (z y:Model) :
    L (materialWidthCoefficient j f ((p,z),y))=materialWidthCoefficient j (L ∘ f) ((p,z),y) := by
  simp only [materialWidthCoefficient_apply j f sf,materialWidthCoefficient_apply j (L∘f) (L.contDiff.comp sf),map_smul]
  apply congrArg ((j.factorial:ℝ)⁻¹ • ·)
  let h:=fun d:ℝ=>f ((p,(d,z)),y)
  have reg:ContDiff ℝ ∞ h:=sf.comp ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).prodMk contDiff_const)
  change L (iteratedDeriv j h 0)=iteratedDeriv j (L ∘ h) 0
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left reg.contDiffAt (i:=j) (by simp)]
  rfl

private theorem nativeReading_gram_moment (a:I) (E₁:G.Coefficients a t) (p₀ p₁:Fin n)
    (j r:ℕ) (y z:Model) (hz:z∈N.domain) :
    let b:=nativeSlotBasis n
    let slot:=fun w=>translatedPacketSlot (originalPositionMenu G a E₁) (.inl (b p₀,b p₁)) w
    G.nativeReading pol a t j r y z (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))) =
      signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r
        (angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j slot)) (z,y) := by
  classical
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro b slot
  let cov:=N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))
  let ev:=ContinuousLinearMap.apply ℝ ℝ cov
  let D₀:=ev.comp (G.transport a).toContinuousLinearMap
  let menu:=originalPositionMenu G a E₁
  let T:=(G.transport a).symm.toContinuousLinearMap.comp N.ofNativeSlots
  let F₀:=gaussianTensorRead T menu
  let L:=G.mother pol a
  let H:=angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j F₀)
  let scalar:=angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j slot)
  have sF:ContDiff ℝ ∞ F₀:=gaussianTensorRead_smooth T menu
  have ss:ContDiff ℝ ∞ slot:=menu.fullSlot_smooth (b p₀) (b p₁)
  have sfH:ContDiff ℝ ∞ H:=angularIntegral_smooth _ _ continuous_subtype_val _ (materialWidthCoefficient_smooth j F₀ sF)
  have sS:ContDiff ℝ ∞ scalar:=angularIntegral_smooth _ _ continuous_subtype_val _ (materialWidthCoefficient_smooth j slot ss)
  have raw : D₀ ∘ F₀=slot:=by
    funext p
    change (G.transport a) ((G.transport a).symm (N.ofNativeSlots _)) cov=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ofNativeSlots_gram (N:=N) menu p p₀ p₁
  have hub (w:Model×Model):D₀ (H w)=scalar w:=by
    let φ:=fun θ:Kθ=>materialWidthCoefficient j F₀ ((θ.val,w.1),w.2)
    have cont:Continuous φ:=(materialWidthCoefficient_smooth j F₀ sF).continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    change D₀ (∫θ:Kθ,φ θ ∂G.law₀)=_
    rw [←D₀.integral_comp_comm (cont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)]
    apply integral_congr_ae
    apply ae_of_all
    intro θ
    exact (clm_width_coefficient D₀ j F₀ sF θ.val w.1 w.2).trans (by rw [raw])
  have center (w:Model) (hw:w∈N.domain) : L.toTaylor.centerAmplitude t j y w=H (w,y):=
    GaussianSourcePlan.material_centerAmplitude_eq E₁.smooth E₁.smoothDensity
      (Kθ×ˢ({(0:ℝ)}×ˢE₁.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod E₁.compact))
      E₁.floor.choose E₁.floor.choose_spec.1 E₁.floor.choose_spec.2 E₁.openBuffer
      (E₁.realization (pol:=pol)) j w y (E₁.centers w hw) (Or.inl MeasurableEmbedding.id)
  have loc:L.toTaylor.centerAmplitude t j y=ᶠ[𝓝 z] fun w=>H (w,y):=
    (N.openDomain.mem_nhds hz).mono fun w hw=>center w hw
  have proj : D₀ ∘ (fun w:Model=>H (w,y))=fun w=>scalar (w,y):=funext fun w=>hub (w,y)
  have aF:ContDiff ℝ ∞ (fun w:Model=>H (w,y)):=sfH.comp (contDiff_id.prodMk contDiff_const)
  have jet:=D₀.iteratedFDeriv_comp_left (aF.contDiffAt (x:=z)) (i:=r) (by simp)
  rw [proj] at jet
  let ins:=ContinuousLinearMap.inl ℝ Model Model
  have pair (w:Model):((0:Model),y)+ins w=(w,y):=by simp [ins]
  have freeze:iteratedFDeriv ℝ r (fun w:Model=>scalar (w,y)) z=
      (iteratedFDeriv ℝ r scalar (z,y)).compContinuousLinearMap (fun _=>ins):=by
    simpa only [pair] using material_affine_slice_jet scalar sS ((0:Model),y) ins z r
  change D₀ (((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r (L.toTaylor.centerAmplitude t j y) z (fun _=>-y))=_
  rw [map_smul,(loc.iteratedFDeriv ℝ r).eq_of_nhds]
  change ((r.factorial:ℝ)⁻¹) • D₀ (iteratedFDeriv ℝ r (fun w:Model=>H (w,y)) z (fun _=>-y))=_
  have atDir:=congrArg (fun B:Model [×r]→L[ℝ] ℝ=>B (fun _=>-y)) jet
  change _=D₀ (_) at atDir
  rw [←atDir,freeze]
  rfl


/-- A Taylor coefficient of the continuum mean is the actual contribution
of the material table evaluated on the basis stress. The inverse and
forward transport on each particular source cancel on its symmetric
Gram array, with no common-transport or isometry premise. -/
theorem material_table_gram_coefficient (E₁:∀a,G.Coefficients a t) (k:ℕ) (z:N.domain) (p₀ p₁:Fin n) :
    let b:=nativeSlotBasis n
    (G.table pol).operator k t z (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁)))=
      ∑a, (k.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv k
        (movingAngularSlot G a (E₁ a) (.inl (b p₀,b p₁)) z.val y) 0 := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro b
  let s:=N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))
  let ev:=ContinuousLinearMap.apply ℝ ℝ s
  let tab:=G.table pol
  let term (a:I) (j:Fin (k+1)) (y:Model):=G.nativeReading pol a t j.val (k-j.val) y z.val
  have int (a:I) (j:Fin (k+1)) : Integrable (term a j) := by
    obtain ⟨_,_,room⟩:=G.exists_nativeReading_rows pol a t (E₁ a) j.val (k-j.val) 0
    obtain ⟨row,_⟩:=room ⟨1,one_pos⟩ le_rfl
    exact row.value_integrable z.property
  have agree:tab.NativeTermsIntegrable volume t k z := by
    intro i l j
    let a:=(G.labels z).symm ⟨i,l⟩
    change Integrable (fun y=>(tab.source z i l).nativeTerm t j.val (k-j.val) y)
    change Integrable (fun y=>((G.mother pol a).atNativeCenter z.val).nativeTerm t j.val (k-j.val) y)
    exact int a j
  have covector : tab.operator k t z=∑a,∑j:Fin (k+1),∫y:Model,term a j y:=by
    rw [tab.operator_eq_integral t k z (G.table_native pol z) agree]
    simp_rw [G.operatorIntegrand_eq pol z t k]
    rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun j _=>int a j))]
    exact Finset.sum_congr rfl (fun a _=>integral_finsetSum _ fun j _=>int a j)
  change ev (tab.operator k t z)=_
  rw [covector,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum]
  let read:=translatedPacketSlot (originalPositionMenu G a (E₁ a)) (.inl (b p₀,b p₁))
  have reg:ContDiff ℝ ∞ read:=(originalPositionMenu G a (E₁ a)).fullSlot_smooth (b p₀) (b p₁)
  let coeff:=fun y:Model=>iteratedDeriv k (movingAngularSlot G a (E₁ a) (.inl (b p₀,b p₁)) z.val y) 0
  have moments (y:Model) : ∑j:Fin (k+1),ev (term a j y)=(k.factorial:ℝ)⁻¹*coeff y := by
    have angle:=angular_moving_native_coefficient G.law₀ ((↑):Kθ→Ω) continuous_subtype_val read reg z.val y k
    apply Eq.trans _ angle.symm
    exact Finset.sum_congr rfl fun j _=>nativeReading_gram_moment G pol a (E₁ a) p₀ p₁ j.val (k-j.val) y z.val z.property
  have projected (j:Fin (k+1)) : Integrable (fun y:Model=>ev (term a j y)) :=
    ev.integrable_comp (int a j)
  calc
    ∑j:Fin (k+1),ev (∫y:Model,term a j y)=∑j:Fin (k+1),∫y:Model,ev (term a j y) :=
      Finset.sum_congr rfl fun j _=>(ev.integral_comp_comm (int a j)).symm
    _ = ∫y:Model,∑j:Fin (k+1),ev (term a j y) := (integral_finsetSum _ (fun j _=>projected j)).symm
    _ = (k.factorial:ℝ)⁻¹*∫y:Model,coeff y:=by simp_rw [moments]; exact integral_const_mul _ _


private theorem delayed_width_polynomial (m q:ℕ) (d μ:ℝ) (e:ℕ→ℝ) :
    (if m≤q then d^m*(μ*∑j∈Finset.range (q-m+1),d^j*e j) else 0)=
      ∑g∈Finset.range (q+1),d^g*(if m≤g then μ*e (g-m) else 0) := by
  by_cases hm:m≤q
  · let l:=q-m
    have hq:q=m+l:=by dsimp [l]; omega
    rw [if_pos hm,show q+1=m+(l+1) by omega,Finset.sum_range_add]
    have low : ∑j∈Finset.range m,d^j*(if m≤j then μ*e (j-m) else 0)=0:=by
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg (not_le.mpr (Finset.mem_range.mp hj)),mul_zero]
    rw [low,zero_add,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos (by omega),show m+j-m=j by omega,pow_add]
    ring
  · rw [if_neg hm]
    symm
    apply Finset.sum_eq_zero
    intro g hg
    rw [if_neg (by have := Finset.mem_range.mp hg; omega),mul_zero]

def originalMovingSlotCoefficient (a:I) (E₁:G.Coefficients a t) (u:(Model×Model)⊕Option Model)
    (k:ℕ) (z:Model) : ℝ:=
  (k.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv k (movingAngularSlot G a E₁ u z y) 0

def originalMaskedCoefficient (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (k:ℕ) (z:Model) : ℝ:=
  ∑i:Fin 4,if maskedMomentDegree i≤k then maskedMomentMultiplier α u v i z*
    originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) (k-maskedMomentDegree i) z else 0

/-- Add the prices of an explicitly given finite list of smooth scalar rows. -/
private theorem sum_material_jets {T V₀:Type*} [Fintype T] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] {J:ℕ} {v:{s:ℝ//0<s}} {O:Set Model}
    (opened:IsOpen O) (f:T→Model→V₀) (c:T→ℝ)
    (b:∀i,JetBudget J v O O (f i) (c i)) :
    JetBudget J v O O (∑i,f i) (∑i,c i) := by
  classical
  refine ⟨?_,Finset.sum_nonneg (fun i _=>(b i).2.1),?_⟩
  · have smooth:ContDiffOn ℝ J (fun z=>∑i,f i z) O:=ContDiffOn.sum (fun i _=>(b i).1)
    simpa only [Finset.sum_apply] using smooth
  intro k hk z hz
  rw [iteratedFDeriv_sum_apply (fun i _=>((b i).1.contDiffAt (opened.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>(b i).2.2 k hk z hz

private theorem gain_material_jet {J:ℕ} {v:{s:ℝ//0<s}} {O:Set Model} (opened:IsOpen O)
    {f:Model→ℝ} {c:ℝ} (b:JetBudget J v O O f c) (g:ℝ) (pos:0≤g) :
    JetBudget J v O O (fun z=>g*f z) (g*c) := by
  refine ⟨contDiffOn_const.mul b.1,mul_nonneg pos b.2.1,?_⟩
  intro k hk z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>g • f z) z‖≤g*c
  rw [iteratedFDeriv_const_smul_apply' ((b.1.contDiffAt (opened.mem_nhds hz)).of_le (by exact_mod_cast hk)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg pos,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.2.2 k hk z hz) pos

/-- The original delay in each masked coefficient pays its own amplitude
derivatives. On an observation scale at most the mask scale, multiplying
the coefficient of degree k by v^k leaves a bounded full spatial jet. -/
private theorem normalized_masked_material_coefficient (a:I) (E₁:G.Coefficients a t)
    (α:Model→ℝ) (smooth:ContDiff ℝ ∞ α) (u₀ u₁:Model) (J k:ℕ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (small:(v:ℝ)≤1) (O:Set Model) (opened:IsOpen O)
    (maskFee:ℝ) (rowFee:Fin 4→ℝ) (pos:∀s,0≤rowFee s)
    (weights:∀s,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s) maskFee)
    (rows:∀s:Fin 4,maskedMomentDegree s≤k →
      JetBudget J v O O (originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u₀ u₁ s) (k-maskedMomentDegree s))
        (rowFee s/(v:ℝ)^(k-maskedMomentDegree s))) :
    JetBudget J v O O (fun z=>(v:ℝ)^k*originalMaskedCoefficient G a E₁ α u₀ u₁ k z)
      (∑s:Fin 4,2^J*maskFee*rowFee s) := by
  classical
  let m:=maskedMomentDegree
  let δ:=maskedCutDerivativeCount
  let μ:=scaledMaskedMultiplier α (w:ℝ) u₀ u₁
  let T:=fun s=>originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u₀ u₁ s) (k-m s)
  let f:=fun (s:Fin 4) (z:Model)=>if m s≤k then
    (v:ℝ)^k*(maskedMomentMultiplier α u₀ u₁ s z*T s z) else 0
  have each (s:Fin 4):JetBudget J v O O (f s) (2^J*maskFee*rowFee s):=by
    have nn:= (weights s).1
    by_cases live:m s≤k
    · have δm:δ s≤m s:=by fin_cases s <;> decide
      let gain:=(v:ℝ)^(m s)/(w:ℝ)^(δ s)
      have nonneg:0≤gain:=div_nonneg (pow_nonneg v.property.le _) (pow_nonneg w.property.le _)
      have bound:gain≤1:=(div_le_one (pow_pos w.property _)).2
        ((pow_le_pow_of_le_one v.property.le small δm).trans (pow_le_pow_left₀ v.property.le within _))
      have regμ:ContDiff ℝ ∞ (μ s):=contDiff_const.mul (maskedMultiplier_smooth α smooth u₀ u₁ s)
      have mask:JetBudget J v O O (μ s) maskFee:=⟨regμ.contDiffOn.of_le (by simp),weights s⟩
      have normT:JetBudget J v O O (fun z=>(v:ℝ)^(k-m s)*T s z) (rowFee s):=by
        have res:=gain_material_jet opened (rows s live) ((v:ℝ)^(k-m s)) (pow_nonneg v.property.le _)
        have cancel:(v:ℝ)^(k-m s)*(rowFee s/(v:ℝ)^(k-m s))=rowFee s:=by
          field_simp [pow_ne_zero _ v.property.ne']
        simpa only [cancel] using res
      have prod:=JetBudget.bilinear opened Subset.rfl
        (ContinuousLinearMap.lsmul ℝ ℝ:ℝ→L[ℝ]ℝ→L[ℝ]ℝ)
        ContinuousLinearMap.opNorm_lsmul_le mask normT
      have paid:=gain_material_jet opened prod gain nonneg
      have cond: f s=(fun z=>gain*(μ s z*((v:ℝ)^(k-m s)*T s z))):=by
        funext z
        rw [show f s z=(v:ℝ)^k*(maskedMomentMultiplier α u₀ u₁ s z*T s z) from if_pos live]
        have normG:gain*(w:ℝ)^(δ s)=(v:ℝ)^(m s):=div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')
        have split:(v:ℝ)^k=(v:ℝ)^(m s)*(v:ℝ)^(k-m s):=by rw [←pow_add,show m s+(k-m s)=k by omega]
        dsimp only [μ,scaledMaskedMultiplier]
        rw [split,←normG]
        ring
      rw [cond]
      refine ⟨paid.1,mul_nonneg (mul_nonneg (by positivity) nn) (pos s),fun l hl z hz=>(paid.2.2 l hl z hz).trans
        (mul_le_of_le_one_left prod.2.1 bound)⟩
    · have zero:f s=0:=funext (fun z=>if_neg live)
      rw [zero]
      refine ⟨contDiffOn_const,mul_nonneg (mul_nonneg (by positivity) nn) (pos s),?_⟩
      intro l hl z hz
      have nnCost:0≤(2:ℝ)^J*maskFee*rowFee s:=
        mul_nonneg (mul_nonneg (by positivity) nn) (pos s)
      simpa using nnCost
  have total:=sum_material_jets opened f (fun s=>2^J*maskFee*rowFee s) each
  have same:(fun z=>(v:ℝ)^k*originalMaskedCoefficient G a E₁ α u₀ u₁ k z)=∑s,f s:=by
    funext z
    simp only [originalMaskedCoefficient,Finset.mul_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    by_cases live:maskedMomentDegree s≤k
    · simp only [f,m,T,live,if_true]
    · simp only [f,m,T,live,if_false,mul_zero]
  rw [same]
  exact total

theorem truncatedMaskedSlot_coefficients (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (q:ℕ) (d:ℝ) (z:Model) :
    truncatedMaskedSlot G a E₁ α u v q d z=∑k∈Finset.range(q+1),d^k*originalMaskedCoefficient G a E₁ α u v k z := by
  calc
    _ = ∑i:Fin 4, ∑k∈Finset.range(q+1),d^k*
        (if maskedMomentDegree i≤k then maskedMomentMultiplier α u v i z*
          originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) (k-maskedMomentDegree i) z else 0) := by
      unfold truncatedMaskedSlot
      apply Finset.sum_congr rfl
      intro i _
      exact delayed_width_polynomial (maskedMomentDegree i) q d (maskedMomentMultiplier α u v i z)
        (fun k=>originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) k z)
    _ = _ := by rw [Finset.sum_comm]; simp only [originalMaskedCoefficient, Finset.mul_sum]

/-- Every degree of the very same masked continuum polynomial reads
the material table and the mass/velocity corrections. The degree
tests apply before truncating the natural subtraction. -/
theorem material_table_masked_coefficient (E₁:∀a,G.Coefficients a t) (α:Model→ℝ) (p₀ p₁:Fin n)
    (thick:∀a,closure N.domain⊆interior (E₁ a).compactCenters) (grade:ℕ) (z:N.domain) :
    let u:=nativeSlotBasis n p₀
    let v:=nativeSlotBasis n p₁
    ∑a,originalMaskedCoefficient G a (E₁ a) α u v grade z.val=
      α z.val^2*(G.table pol).operator grade t z (N.stress.symm (symmetricSquareProduct Model u v))+
        materialAmplitudeCorrectionSlots G E₁ α grade z.val (p₀,p₁) := by
  intro u v
  have row: (G.table pol).operator grade t z (N.stress.symm (symmetricSquareProduct Model u v))=
      ∑a,originalMovingSlotCoefficient G a (E₁ a) (.inl (u,v)) grade z.val:=
    material_table_gram_coefficient G pol E₁ grade z p₀ p₁
  have mass (dir:Option Model) (k:ℕ) : nativePositionCoefficient G E₁ dir k z.val=
      ∑a,originalMovingSlotCoefficient G a (E₁ a) (.inr dir) k z.val:=by
    rw [nativePositionCoefficient_moving_read G E₁ dir k p₀ thick z]
    apply Finset.sum_congr rfl
    intro a _
    exact integral_const_mul _ _
  rw [row]
  unfold materialAmplitudeCorrectionSlots
  simp_rw [mass]
  by_cases c₃:3≤grade <;> by_cases c₄:4≤grade <;>
    simp [originalMaskedCoefficient,Fin.sum_univ_succ,maskedMomentDegree,maskedMomentSlot,
      maskedMomentMultiplier,u,v,c₃,c₄,Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc,
      add_assoc,add_comm,add_left_comm] <;> ring

end IntegratedGramReadings


section ReachedPhysicalCoefficients
open CriticalEmbedding.Convergence.Smoothing
open Endpoint GaussianPrimary MeasureTheory Metric IsManifold CriticalEmbedding.Convergence

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)


variable (H₁:ReachedGaussianTarget R E₀)

/-- The polynomial being compared to the genuinely placed positions
is exactly the intrinsic contribution already used to choose the
next global target. The equality holds for every truncation order,
including the orders smaller than three and four. -/
theorem ReachedGaussianTarget.truncated_contribution (order history grade:ℕ) (C d:ℝ)
    (i:↥E₀.labels) (z:(E₀.equation R i).domain) (p₀ p₁:Fin n) :
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let u:=nativeSlotBasis n p₀
    let v:=nativeSlotBasis n p₁
    ∑a,truncatedMaskedSlot (E₀.gaussian R order i) a (H₁.coefficient R E₀ order history C i a)
      α u v grade d z.val=
      ∑j∈Finset.range(grade+1),d^j*chartTensorField (site.chart (owner i.val))
        (H₁.contribution R E₀ order history j C i).val z.val u v := by
  classical
  intro α u v
  let G:=E₀.gaussian R order i
  let E':=H₁.coefficient R E₀ order history C i
  have room (a) : closure (E₀.equation R i).domain ⊆interior (E' a).compactCenters :=
    H₁.thick R E₀ order history C i a
  simp_rw [truncatedMaskedSlot_coefficients]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum]
  apply congrArg (d^j*·)
  rw [H₁.contribution_slot R E₀ order history j C i z p₀ p₁]
  exact material_table_masked_coefficient G (E₀.energy R order i) E' α p₀ p₁ room j z

private theorem material_fee_le_sum {I₁:Type*} [Fintype I₁] (f:I₁→ℝ) (nf:∀i,0≤f i) (i:I₁):
    f i≤∑j,f j := Finset.single_le_sum (fun j _=>nf j) (Finset.mem_univ i)


/-- Read one selected coefficient in its actual Haar template. Both
the divided and original tables use the same covector, enumeration and
two mask values. -/
theorem ReachedGaussianTarget.densityRead_template (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (a:Fin m₀) :
    EqOn (H₁.densityRead R E₀ order j C i (slots a))
      (fun z=>materialSheetReader a ((R i.val).packet.templateRaw slots z)
        (if j=0 then C else 0,H₁.chartRead i z)) (E₀.equation R i).domain := by
  intro z hz
  let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
  let Nd:=(R i.val).dividedEquation part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let Ad:=(R i.val).dividedCover part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let G:=(R i.val).dividedGaussian part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order
  let readings:=(R i.val).divided_template_readings part (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order
  let p:MaterialSelectorHost (StrongDual ℝ S) n m₀:=(R i.val).packet.templateRaw slots z
  let x:Nd.domain:=⟨z,hz⟩
  let b:=(G.labels x (slots a)).1
  let Q:=(Ad x).menu b
  let H:=H₁.chartRead i z
  let u:=fun k:Fin m₀=>readings.coordinate x
    (Nd.projectMean z hz (Q.column (readings.enumeration x a k)))
  have rows:u=sheetVector a p:=by
    funext k
    exact ((readings.read x a ((p a).1 k)).trans
      (congrArg (fun T:StrongDual ℝ S=>readings.coordinate x (Nd.projectMean z hz T))
        (readings.column x a k))).symm
  let base:=if j=0 then C*(p a).2.2.2^2 else 0
  let mask:=(p a).2.2.1
  have ht:=Q.intensity_eq_in_coordinates ((Ad x).signed b) (readings.enumeration x a)
    (readings.coordinate x) base mask H a
  change Q.intensity base mask H (readings.enumeration x a a)=
      base*Real.exp (inner ℝ (u a) (matrixExponentialMomentInverse u 0))+
      mask^2*inner ℝ (u a) ((matrixExponentialHessian u 0).inverse
        (readings.coordinate x (Nd.projectMean z hz H))) at ht
  rw [rows,←readings.read x a H,readings.label x a] at ht
  rw [(H₁.densityRead_spec R E₀ order j C i (slots a)).2 ⟨z,hz⟩]
  change (Ad x).selected j C ((E₀.equation R i).readGlobalMeanTensor H₁.tensorField z)
    b (G.labels x (slots a)).2=_
  rw [←H₁.same i hz]
  change Q.intensity (if j=0 then C*((Ad x).guard b)^2 else 0) ((Ad x).mask b) H
      (G.labels x (slots a)).2=materialSheetReader a p (if j=0 then C else 0,H)
  rw [←readings.guard x a,←readings.mask x a,ht]
  change base*_+mask^2*_ =
    ((p a).2.2.2^2*Real.exp (inner ℝ (sheetVector a p a)
      (matrixExponentialMomentInverse (sheetVector a p) 0)))*(if j=0 then C else 0)+mask^2*_
  by_cases lead:j=0 <;> simp only [base,lead,if_true,if_false] <;> ring

/-- Every value of the original signed table can be read in arbitrary
point-dependent kernel coordinates. This is an equality on the whole
chosen room, so it also identifies the germs and their spatial jets. -/
theorem ReachedGaussianTarget.densityRead_in_moving_coordinates (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (a:Fin m₀) (changeBasis:Model→Model≃L[ℝ]Model) :
    EqOn (H₁.densityRead R E₀ order j C i (slots a))
      (fun z=>materialSheetReader a (materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z))
        (if j=0 then C else 0,H₁.chartRead i z)) (E₀.equation R i).domain := by
  intro z hz
  let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
  let Nd:=(R i.val).dividedEquation part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let Ad:=(R i.val).dividedCover part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let G:=(R i.val).dividedGaussian part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order
  let readings:=(R i.val).divided_template_readings part (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order
  let p₀:MaterialSelectorHost (StrongDual ℝ S) n m₀:=(R i.val).packet.templateRaw slots z
  let A₀:=changeBasis z
  let p:=materialReaderCoordinates A₀ p₀
  let x:Nd.domain:=⟨z,hz⟩
  let b:=(G.labels x (slots a)).1
  let Q:=(Ad x).menu b
  let H:=H₁.chartRead i z
  let coord:=(readings.coordinate x).trans A₀
  let u:=fun k:Fin m₀=>coord (Nd.projectMean z hz (Q.column (readings.enumeration x a k)))
  have rows:u=sheetVector a p:=by
    funext k
    apply congrArg A₀
    exact ((readings.read x a ((p₀ a).1 k)).trans
      (congrArg (fun T:StrongDual ℝ S=>readings.coordinate x (Nd.projectMean z hz T))
        (readings.column x a k))).symm
  let base:=if j=0 then C*(p a).2.2.2^2 else 0
  let mask:=(p a).2.2.1
  have ht:=Q.intensity_eq_in_coordinates ((Ad x).signed b) (readings.enumeration x a)
    coord base mask H a
  change Q.intensity base mask H (readings.enumeration x a a)=
      base*Real.exp (inner ℝ (u a) (matrixExponentialMomentInverse u 0))+
      mask^2*inner ℝ (u a) ((matrixExponentialHessian u 0).inverse
        (coord (Nd.projectMean z hz H))) at ht
  have pairing:coord (Nd.projectMean z hz H)=(p a).2.1 H:=by
    change A₀ (readings.coordinate x (Nd.projectMean z hz H))=A₀ ((p₀ a).2.1 H)
    exact congrArg A₀ (readings.read x a H).symm
  rw [rows,pairing,readings.label x a] at ht
  rw [(H₁.densityRead_spec R E₀ order j C i (slots a)).2 ⟨z,hz⟩]
  change (Ad x).selected j C ((E₀.equation R i).readGlobalMeanTensor H₁.tensorField z)
    b (G.labels x (slots a)).2=_
  rw [←H₁.same i hz]
  change Q.intensity (if j=0 then C*((Ad x).guard b)^2 else 0) ((Ad x).mask b) H
      (G.labels x (slots a)).2=materialSheetReader a p (if j=0 then C else 0,H)
  rw [←readings.guard x a,←readings.mask x a,ht]
  change base*_+mask^2*_ =
    ((p a).2.2.2^2*Real.exp (inner ℝ (sheetVector a p a)
      (matrixExponentialMomentInverse (sheetVector a p) 0)))*(if j=0 then C else 0)+mask^2*_
  by_cases lead:j=0 <;> simp only [base,lead,if_true,if_false] <;> ring

/-- Price the extended selected density on the original open equation
domain. The bound is uniform over all subsets of the early label bank.
Only a first power of the new target's own jet budget is charged. -/
theorem ReachedGaussianTarget.densityRead_paid (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (Z:Set Model)
    (inside:Z⊆(E₀.equation R i).domain) (slow targetFee:ℝ) (one:1≤slow)
    (value:∀z∈(E₀.equation R i).domain,‖(R i.val).packet.templateRaw slots z‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw slots z a
      ∃k,γ≤inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v Z ((R i.val).packet.templateRaw slots) slow)
    (targetPrice:WeightedJetBound J v Z (H₁.chartRead i) targetFee) :
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v Z (H₁.densityRead R E₀ order j C i a)
      (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)*
       max ‖if j=0 then C else 0‖ targetFee) := by
  intro label
  let a:=slots.symm label
  let raw:=(R i.val).packet.templateRaw slots
  let base:=if j=0 then C else 0
  let U:=(E₀.equation R i).domain
  have hU:IsOpen U:=(E₀.equation R i).openDomain
  have source:U⊆(R i.val).packet.window:=(R i.val).subset
  have fee:=material_sheet_weight_jets a M₀ γ positive J hU inside raw
    (((R i.val).packet.templateRaw_smooth slots).mono source)
    (fun z hz=>⟨value z hz,margin z hz a⟩) v slow targetFee base one rawPrice
    (H₁.chartRead i) (H₁.smooth i).contDiffOn targetPrice
  have uniform:=materialSheetJetFee_le (StrongDual ℝ S) n maxCount m₀ hm M₀ γ positive J
  have slowNN:0≤slow:=zero_le_one.trans one
  have last:0≤max ‖base‖ targetFee:=(norm_nonneg _).trans (le_max_left _ _)
  have enlarge:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uniform (Nat.cast_nonneg _))
      (pow_nonneg slowNN J)) (by positivity : 0≤(2:ℝ)^J)) last
  refine ⟨fee.1.trans enlarge,?_⟩
  intro k hk z hz
  have eqn:=H₁.densityRead_template R E₀ order j C i slots a
  have germ:(H₁.densityRead R E₀ order j C i label)=ᶠ[𝓝 z]
      (fun y=>materialSheetReader a (raw y) (base,H₁.chartRead i y)):=by
    filter_upwards [hU.mem_nhds (inside hz)] with y hy
    simpa only [a,slots.apply_symm_apply] using eqn hy
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (fee.2 k hk z hz).trans enlarge

/-- Prices in a common reparametrization of the true room read the
actual table with its original density. Bounds on that reparametrized
field can therefore be supplied directly at the observation scale. -/
theorem ReachedGaussianTarget.densityRead_paid_in_moving_coordinates (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (Z:Set Model)
    (inside:Z⊆(E₀.equation R i).domain) (slow targetFee:ℝ) (one:1≤slow)
    (changeBasis:Model→Model≃L[ℝ]Model)
    (regular:ContDiffOn ℝ ∞ (fun z=>materialReaderCoordinates (changeBasis z)
      ((R i.val).packet.templateRaw slots z)) (E₀.equation R i).domain)
    (value:∀z∈(E₀.equation R i).domain,
      ‖materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z)‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z) a
      ∃k,γ≤inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v Z (fun z=>materialReaderCoordinates (changeBasis z)
      ((R i.val).packet.templateRaw slots z)) slow)
    (targetPrice:WeightedJetBound J v Z (H₁.chartRead i) targetFee) :
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v Z (H₁.densityRead R E₀ order j C i a)
      (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)*
       max ‖if j=0 then C else 0‖ targetFee) := by
  intro label
  let a:=slots.symm label
  let raw:=fun z=>materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z)
  let base:=if j=0 then C else 0
  let U:=(E₀.equation R i).domain
  have hU:IsOpen U:=(E₀.equation R i).openDomain
  have source:U⊆(R i.val).packet.window:=(R i.val).subset
  have fee:=material_sheet_weight_jets a M₀ γ positive J hU inside raw
    regular
    (fun z hz=>⟨value z hz,margin z hz a⟩) v slow targetFee base one rawPrice
    (H₁.chartRead i) (H₁.smooth i).contDiffOn targetPrice
  have uniform:=materialSheetJetFee_le (StrongDual ℝ S) n maxCount m₀ hm M₀ γ positive J
  have slowNN:0≤slow:=zero_le_one.trans one
  have last:0≤max ‖base‖ targetFee:=(norm_nonneg _).trans (le_max_left _ _)
  have enlarge:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uniform (Nat.cast_nonneg _))
      (pow_nonneg slowNN J)) (by positivity : 0≤(2:ℝ)^J)) last
  refine ⟨fee.1.trans enlarge,?_⟩
  intro k hk z hz
  have eqn:=H₁.densityRead_in_moving_coordinates R E₀ order j C i slots a changeBasis
  have germ:(H₁.densityRead R E₀ order j C i label)=ᶠ[𝓝 z]
      (fun y=>materialSheetReader a (raw y) (base,H₁.chartRead i y)):=by
    filter_upwards [hU.mem_nhds (inside hz)] with y hy
    simpa only [a,slots.apply_symm_apply] using eqn hy
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (fee.2 k hk z hz).trans enlarge

/-- The covector read by the new global stage, expressed entirely in
terms of the earlier material tensors in their actual charts. -/
def ReachedGaussianPartition.previousMaterialRows (order:ℕ) (C:ℝ) (j:ℕ) (i:↥E₀.labels) (z:Model) :
    StrongDual ℝ S :=
  let stage:=E₀.sharedTargets R order C
  -∑b:Fin(j+1),∑l:↥E₀.labels,
    integerFeedbackStressRead (E₀.equation R i).stress
      (chartTensorField (site.chart (owner i.val))
        ((stage ((j+1)-(b.val+1))).contribution R E₀ order ((j+1)-(b.val+1)) (b.val+1) C l).val z)

theorem ReachedGaussianPartition.succ_read_previous (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {z:Model} (hz:z∈(E₀.equation R i).domain) :
    (E₀.sharedTargets R order C (j+1)).chartRead i z=E₀.previousMaterialRows R order C j i z := by
  classical
  rw [(E₀.sharedTargets R order C (j+1)).same i hz,
    (E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,E₀.sharedTargets_succ R order j C]
  simp only [Function.comp_apply,ReachedGaussianPartition.previousMaterialRows,materialTensorSum_chart,
    ReachedGaussianTarget.totalCoefficient,one_smul,neg_one_smul,map_neg,map_sum]

/-- The matrix response is the very one used by the elected label at
every positive stage. Its offset occurs only in the zeroth intensity. -/
def ReachedGaussianPartition.actualResponse (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (z:Model) : StrongDual ℝ S →L[ℝ] ℝ :=
  ((R i.val).selectedGeometry (materialChartPart (site.chart (owner i.val)) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedResponse z

theorem ReachedGaussianPartition.succ_intensity_previous (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    (E₀.sharedTargets R order C (j+1)).intensities R E₀ (j+1) C i z ((G.labels z a).1) ((G.labels z a).2)=
      E₀.actualResponse R order i a z.val (E₀.previousMaterialRows R order C j i z.val) := by
  intro G
  let H₁:=E₀.sharedTargets R order C (j+1)
  rw [←((H₁.densityRead_spec R E₀ order (j+1) C i a).2 z)]
  simp only [ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
    Nat.succ_ne_zero,ite_false,zero_mul,zero_add,ReachedGaussianPartition.actualResponse,H₁,
    E₀.succ_read_previous R order j C i z.property]

/-- The automatic prices supplied by the reached finite source bound
the actual positive-stage tensor sums on all its compact collars. They
are quantified after this partition and its material fields. -/
theorem ReachedGaussianPartition.attained_previous_prices (order p J:ℕ) (C:ℝ) :
    ∃b:Fin p→ℝ,(∀j,0≤b j) ∧ ∀(i:↥E₀.labels) (j:Fin p) (k:ℕ),k≤J→
      ∀z∈closedBall (R i.val).center (E₀.width i.val),
      ‖iteratedFDeriv ℝ k (E₀.previousMaterialRows R order C j.val i) z‖≤b j := by
  classical
  let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
  let H₁:=E₀.sharedTargets R order C
  choose b pos paid using fun (j:Fin p)=>
    exists_compact_coefficient_jet_price K (fun i=>isCompact_closedBall _ _)
      ((H₁ (j.val+1)).chartRead) (fun i z _=>((H₁ (j.val+1)).smooth i).contDiffAt) 0 J
  refine ⟨b,pos,?_⟩
  intro i j k hk z hz
  have inside:(E₀.equation R i).domain∈𝓝 z:=
    (show IsOpen (E₀.equation R i).domain from isOpen_ball).mem_nhds (((E₀.buffer i.val).2 hz).1)
  have same:(H₁ (j.val+1)).chartRead i=ᶠ[𝓝 z] E₀.previousMaterialRows R order C j.val i:=
    eventuallyEq_of_mem inside fun w hw=>E₀.succ_read_previous R order j.val C i hw
  rw [←(same.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa only [Nat.add_zero] using paid j i k hk z hz

/-- A single bound for all actual linear label responses on the
already chosen closed rooms, independently of the history degree. -/
theorem ReachedGaussianPartition.attained_response_price (order:ℕ) :
    ∃L₀>0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:Model),
    z∈closedBall (R i.val).center (E₀.width i.val)→‖E₀.actualResponse R order i a z‖≤L₀ := by
  classical
  have reg (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
      Continuous (E₀.actualResponse R order i a):=
    ((R i.val).selectedGeometry (materialChartPart (site.chart (owner i.val)) (E₀.part i)) (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedResponse_smooth.continuous
  choose b high using fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>
    (isCompact_closedBall (R i.val).center (E₀.width i.val)).exists_bound_of_continuousOn (reg i a).continuousOn
  let c:=fun i:↥E₀.labels=>∑a:Fin (R i.val).packet.count,|b i a|
  have nc (i):0≤c i:=Finset.sum_nonneg fun a _=>abs_nonneg _
  have total:0≤∑i,c i:=Finset.sum_nonneg fun i _=>nc i
  refine ⟨1+∑i,c i,by linarith,?_⟩
  intro i a z hz
  exact (high i a z hz).trans ((le_abs_self _).trans
    ((material_fee_le_sum _ (fun j=>abs_nonneg (b i j)) a).trans
      ((material_fee_le_sum c nc i).trans (by linarith))))

/-- A fixed zeroth scalar gives one actual lower bound simultaneously
over all retained labels and compact physical center collars. -/
theorem ReachedGaussianPartition.attained_initial_floor (order:ℕ) (C:ℝ) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(N i).domain),z.val∈K i→0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃m>0,∀i a (z:(N i).domain),z.val∈K i→m≤(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro N G stages K leading
  let v (i:↥E₀.labels) (a:Fin (R i.val).packet.count):=(stages 0).densityRead R E₀ order 0 C i a
  have each (i:↥E₀.labels) (a:Fin (R i.val).packet.count):
      ∃m:ℝ,0<m ∧ ∀w∈K i,m≤v i a w:=by
    have ne:(K i).Nonempty:=⟨(R i.val).center,Metric.mem_closedBall_self (E₀.buffer i.val).1.le⟩
    have spec:=(stages 0).densityRead_spec R E₀ order 0 C i a
    obtain ⟨w,hw,low⟩:=(isCompact_closedBall (R i.val).center (E₀.width i.val)).exists_isMinOn ne
      spec.1.continuous.continuousOn
    let z:(N i).domain:=⟨w,((E₀.buffer i.val).2 hw).1⟩
    exact ⟨v i a w,(leading i a z hw).trans_eq (spec.2 z).symm,fun y hy=>low hy⟩
  choose u pos lower using each
  have all:∀ᶠ d:ℝ in 𝓝[>] 0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),d<u i a:=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (pos i a)).filter_mono nhdsWithin_le_nhds
  obtain ⟨m,hm,small⟩:=((self_mem_nhdsWithin:∀ᶠ d:ℝ in 𝓝[>] 0,0<d).and all).exists
  refine ⟨m,hm,?_⟩
  intro i a z hz
  exact ((small i a).le.trans (lower i a z.val hz)).trans_eq
    (((stages 0).densityRead_spec R E₀ order 0 C i a).2 z)

theorem ReachedGaussianPartition.intensity_polynomial_response (order p:ℕ) (C d:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let k₀:=(G.labels z a).1
    let k₁:=(G.labels z a).2
    ∑k:Fin(p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z k₀ k₁=
      (stages 0).intensities R E₀ 0 C i z k₀ k₁+
      E₀.actualResponse R order i a z.val
        (∑j:Fin p,d^(j.val+1) • E₀.previousMaterialRows R order C j.val i z.val) := by
  intro G stages k₀ k₁
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,map_sum,map_smul,smul_eq_mul]
  apply congrArg (_+·)
  exact Finset.sum_congr rfl fun j _=>congrArg (d^(j.val+1)*·)
    (E₀.succ_intensity_previous R order j.val C i a z)

private theorem physical_material_finite_tail
    {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (K : Set Z) (U : Fin p → Z → E) (B loss : Fin p → ℝ)
    {h e s d : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (hd : 0 ≤ d) (hwidth : d ≤ Real.sqrt (h ^ e))
    (hB : ∀ j, 0 ≤ B j)
    (gap : ∀ j : Fin p, loss j + s ≤ ((j.val + 1 : ℕ) : ℝ) * e / 2)
    (cost : ∀ z ∈ K, ∀ j, ‖U j z‖ ≤ B j * h ^ (-loss j)) :
    ∀ z ∈ K, ‖∑ j : Fin p, d ^ (j.val + 1) • U j z‖ ≤ h ^ s * ∑ j : Fin p, B j := by
  have root : Real.sqrt (h ^ e) = h ^ (e / 2) := calc
    Real.sqrt (h ^ e) = (h ^ e) ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow _
    _ = h ^ (e * (1 / (2 : ℝ))) := (Real.rpow_mul hh.le e _).symm
    _ = h ^ (e / 2) := congrArg (fun t : ℝ => h ^ t) (by ring)
  have hd' : d ≤ h ^ (e / 2) := by simpa only [root] using hwidth
  intro z hz
  have term (j : Fin p) : ‖d ^ (j.val + 1) • U j z‖ ≤ h ^ s * B j := by
    let k : ℕ := j.val + 1
    have gain : s ≤ (e / 2) * (k : ℝ) + (-loss j) := calc
      s ≤ ((j.val + 1 : ℕ) : ℝ) * e / 2 - loss j := by linarith only [gap j]
      _ = (e / 2) * (k : ℝ) + (-loss j) := by dsimp only [k]; ring
    calc
      ‖d ^ (j.val + 1) • U j z‖ = d ^ k * ‖U j z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd _)]
      _ ≤ (h ^ (e / 2)) ^ k * (B j * h ^ (-loss j)) :=
        mul_le_mul (pow_le_pow_left₀ hd hd' k) (cost z hz j) (norm_nonneg _)
          (pow_nonneg (Real.rpow_nonneg hh.le _) k)
      _ = h ^ ((e / 2) * (k : ℝ) + (-loss j)) * B j := by
        rw [Real.rpow_add hh, Real.rpow_mul_natCast hh.le]; ring
      _ ≤ h ^ s * B j := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hh h₁ gain) (hB j)
  calc
    ‖∑ j : Fin p, d ^ (j.val + 1) • U j z‖ ≤ ∑ j : Fin p, ‖d ^ (j.val + 1) • U j z‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin p, h ^ s * B j := Finset.sum_le_sum (fun j _ => term j)
    _ = h ^ s * ∑ j : Fin p, B j := by rw [Finset.mul_sum]

/-- Spend an already purchased growth bound on the earlier physical
tensor contributions. One use of the original fixed-source threshold
pays the common response term of every real label, for both band widths.
Neither the scalar C nor the amplitude h is chosen in this result. -/
theorem ReachedGaussianPartition.positive_at_fixed_source_threshold (order p stage:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) (loss B:Fin p→ℝ) {m L₀ s h₀:ℝ}
    (mpos:0<m) (lp:0<L₀) (sp:0<s) (hh:0<h₀) (nb:∀j,0≤B j)
    (gap:∀j:Fin p,loss j+s≤((j.val+1:ℕ):ℝ)*blockExponent stage/2) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→m≤(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀) →
    (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤B j*h₀^(-loss j)) →
    h₀≤fixedSourceThreshold (L₀*∑j,B j) s (m/2) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      m/2≤∑k:Fin(p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro G stages K initial bound prices entry x band d hd i a z hz
  have nsum:0≤∑j,B j:=Finset.sum_nonneg fun j _=>nb j
  have hs:=fixedSourceThreshold_spec (mul_nonneg lp.le nsum) sp (half_pos mpos)
  have one:h₀≤1:=entry.trans hs.2.1.le
  have expo:blockExponent stage≤x:=by rcases band with rfl|rfl <;> linarith only [P.beta_pos]
  have usable:d≤Real.sqrt (h₀^blockExponent stage):=
    hd.2.trans (Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge hh one expo))
  have cash:h₀^s*(L₀*∑j,B j)≤m/2:=by
    simpa only [one_mul,pow_one] using hs.2.2 h₀ 1 hh entry zero_lt_one le_rfl 1 le_rfl
      (L₀*∑j,B j) (mul_nonneg lp.le nsum) le_rfl
  let sumV:=∑j:Fin p,d^(j.val+1) • E₀.previousMaterialRows R order C j.val i z.val
  let f:=E₀.actualResponse R order i a z.val
  have size:‖sumV‖≤h₀^s*∑j,B j:=physical_material_finite_tail (K i)
    (fun j:Fin p=>E₀.previousMaterialRows R order C j.val i) B loss hh one hd.1 usable nb gap
      (fun y hy j=>prices i j y hy) z.val hz
  have amount:‖f sumV‖≤m/2:=calc
    _ ≤ ‖f‖*‖sumV‖:=f.le_opNorm sumV
    _ ≤ L₀*‖sumV‖:=mul_le_mul_of_nonneg_right (bound i a z.val hz) (norm_nonneg _)
    _ ≤ L₀*(h₀^s*∑j,B j):=mul_le_mul_of_nonneg_left size lp.le
    _ = h₀^s*(L₀*∑j,B j):=by ring
    _ ≤ m/2:=cash
  rw [E₀.intensity_polynomial_response R order p C d i a z]
  have absBound:|f sumV|≤m/2:=by simpa only [Real.norm_eq_abs] using amount
  have low:-(m/2)≤f sumV:=(abs_le.mp absBound).1
  change m/2≤(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2+f sumV
  linarith only [low,initial i a z hz]

/-- For fixed material data, the explicit threshold is computed from
their attained previous rows, the common response and the original
leading density floor. No subsequent positive width or new scalar is
selected. In families where the rooms themselves depend on h, the
preceding theorem permits independent earlier prices with losses. -/
theorem ReachedGaussianPartition.attained_fixed_density_threshold (order p stage:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃m>0,∃L₀>0,∃b:Fin p→ℝ,(∀j,0≤b j) ∧
    (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀) ∧
    (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤b j) ∧
    ∀h₀:ℝ,0<h₀→h₀≤fixedSourceThreshold (L₀*∑j,b j) (blockExponent stage/4) (m/2)→
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      m/2≤∑k:Fin(p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro G stages K leading
  obtain ⟨m,mp,hm⟩:=E₀.attained_initial_floor R order C leading
  obtain ⟨L₀,lp,response⟩:=E₀.attained_response_price R order
  obtain ⟨b,nonneg,jet⟩:=E₀.attained_previous_prices R order p 0 C
  have value (i:↥E₀.labels) (j:Fin p) (z:Model) (hz:z∈K i):
      ‖E₀.previousMaterialRows R order C j.val i z‖≤b j:=by
    simpa only [norm_iteratedFDeriv_zero] using jet i j 0 le_rfl z hz
  refine ⟨m,mp,L₀,lp,b,nonneg,response,value,?_⟩
  intro h₀ hh paid
  have e:=blockExponent_pos stage
  have gap (j:Fin p): (0:ℝ)+blockExponent stage/4≤((j.val+1:ℕ):ℝ)*blockExponent stage/2:=by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) e.le]
  apply E₀.positive_at_fixed_source_threshold R order p stage C P (fun _=>0) b mp lp
    (by positivity) hh nonneg gap hm response _ paid
  intro i j z hz
  simpa only [neg_zero,Real.rpow_zero,mul_one] using value i j z hz

/-- All intensities of the reached history are multiples of this same
unit-density source. Its two original positions, raw marks and Haar
law are unchanged by passage to later Taylor stages. -/
def ReachedGaussianPartition.unitPacket (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    (E₀.gaussian R order i).Coefficients a SpatialGaussianFamily.unitIntensity :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose

theorem ReachedGaussianTarget.coefficient_unit_density (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (θ) (d:ℝ) (z:Model) :
    (H₁.coefficient R E₀ order j C i a).density (θ,(d,z)) =
      H₁.densityRead R E₀ order j C i a z*(E₀.unitPacket R order i a).density (θ,(d,z)) := rfl

def ReachedGaussianPartition.actualStrength (order p:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (d:ℝ) (z:Model) : ℝ:=
  ∑j:Fin(p+1),d^j.val*(E₀.sharedTargets R order C j.val).densityRead R E₀ order j.val C i a z

theorem ReachedGaussianPartition.actualStrength_eq (order p:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (d:ℝ) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    E₀.actualStrength R order p C i a d z.val=∑j:Fin(p+1),d^j.val*(stages j.val).intensities R E₀
      j.val C i z (G.labels z a).1 (G.labels z a).2:=by
  intro G stages
  exact Finset.sum_congr rfl fun j _=>congrArg (d^j.val*·) (((stages j.val).densityRead_spec R E₀ order j.val C i a).2 z)

def ReachedGaussianPartition.positiveBandMean (order p:ℕ) (C:ℝ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (u v:Model) (d:ℝ) (z:Model) : ℝ:=
  let G:=E₀.gaussian R order i
  let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
  let U₀:=powerGaussianCoefficients G (2*P.β/x) (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (E₀.unitPacket R order i a)
  ∫y:Model,∫θ,reachedPositiveHermitianRead Q a U₀ (E₀.actualStrength R order p C i a d)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z y θ ∂Q.law₀

/-- The difference actually observed at positive width, with the
positive real/imaginary pair placed once per source and the shared
global coefficient tensors read in the same standard matrix entry. -/
def ReachedGaussianPartition.physicalBandDifference (order p q:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (p₀ p₁:Fin n) (h₀:ℝ) (z:Model) : ℝ:=
  let d:=Real.sqrt (h₀^x)
  let u:=nativeSlotBasis n p₀
  let v:=nativeSlotBasis n p₁
  let stages:=E₀.sharedTargets R order C
  (∑a:Fin (R i.val).packet.count,E₀.positiveBandMean R order p C P band i a u v d z)-
    ∑j:Fin(p+1),d^j.val*∑l∈Finset.range(q+4+1),d^l*chartTensorField (site.chart (owner i.val))
      ((stages j.val).contribution R E₀ order j.val l C i).val z u v

/-- All signed Taylor stages retain the same Gaussian mark on the
extended compact set. Changing the signed intensity changes only
the density. Each angle has its own purchased frequency and ground pair. -/
theorem ReachedGaussianTarget.coefficient_original_parameters (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    (∀θ:P.commonBody,∀z∈row.compactCenters,∀d:ℝ,
      row.raw =ᶠ[𝓝 (θ.val,(d,z))] fun w=>repeatGroundCoefficient (G.menu a).size
        (P.sheetPolynomial a 1 (w.2.2,(P.original a).offset w.2.2+P.samplingRadius • w.1 a) w.2.1)) ∧
    ∀rate value:ℝ,P.PolynomialGaussianBounds r rate value→∀θ:P.commonBody,∀z∈row.compactCenters,∀d:ℝ,
      let mark:=row.raw (θ.val,(d,z))
      (∀u:Model,rate*‖u‖^2≤mark.damping u u) ∧ ∀l,
        ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  intro G P row
  exact ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.2.2.2.2

/-- The complete compact extension used by every Taylor coefficient
lies in the first purchased material window. -/
theorem ReachedGaussianTarget.coefficient_compact_centers (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    (H₁.coefficient R E₀ order j C i a).compactCenters⊆(R i.val).packet.window :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.2.2.2.1

/-- On the signed material cylinder the normalized weight is the
actual stage density divided by its purchased price. The Gaussian
tuple keeps the joint angle/width/space price. The Gaussian price
does not acquire a power of the magnitude of the signed density. -/
theorem ReachedGaussianTarget.paid_ground_slot (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let X:=Θ×(ℝ×Model)
    let A:GrowingPrimaryMenu (Fin 1) X n:=originalPositionMenu G a row
    let gaussian:=fun x:X=>
      let mark:=row.raw x
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))
    ∀Z:Set X,(∀p∈Z,p.1∈P.commonBody ∧ |p.2.1|≤1 ∧ p.2.2∈row.compactCenters) →
      WeightedJetBound N v Z row.density densityFee →
      (∀K⊆P.window,P.JointCoefficientPrice N v K jointFee) →
      let gain:=max 1 densityFee
      let B:=gain*((N.factorial:ℝ)*groundParameterPrice rate value positive ν posν test slot N q*(max 1 jointFee)^N)
      ∀p∈Z,∀y:Model,∀k≤N,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot A slot) (p,y)‖≤
        B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^k*‖iteratedFDeriv ℝ k
        (cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot) (p,y)‖≤
        d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro G P row Θ X A gaussian Z whereZ densityPrice allCenters gain B
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have actual:=H₁.coefficient_original_parameters R E₀ order j C i a
  have originalJoint:=(allCenters row.compactCenters (H₁.coefficient_compact_centers R E₀ order j C i a))
    a (G.menu a).size row.raw (fun θ hθ z hz d=>actual.1 ⟨θ,hθ⟩ z hz d) 0
  have jointPrice:WeightedJetBound N v Z gaussian jointFee:=
    ⟨originalJoint.1,fun k hk x hx=>originalJoint.2 k hk x ⟨(whereZ x hx).1,(whereZ x hx).2.2⟩⟩
  let widthL:X→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Model).comp
    (ContinuousLinearMap.snd ℝ Θ (ℝ×Model))
  have widNorm:‖widthL‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by
    simpa only [one_mul] using (le_max_left ‖x.2.1‖ ‖x.2.2‖).trans (le_max_right ‖x.1‖ ‖x.2‖))
  have widthPaid:WeightedJetBound N v Z widthL 1:=by
    simpa only [max_self] using weighted_jet_linear_map widthL Z v small N 1 1 zero_le_one
      (fun p hp=>by simpa only [Real.norm_eq_abs] using (whereZ p hp).2.1) widNorm
  have densityPaid:=normalized_density_jets row.density row.smoothDensity Z v N densityFee densityPrice
  have split:=weighted_jet_pair widthL (fun p=>row.density p/gain) isOpen_univ
    widthL.contDiff.contDiffOn (row.smoothDensity.div_const gain).contDiffOn (subset_univ Z)
    v N widthPaid densityPaid
  have gaussianSmooth:ContDiff ℝ ∞ gaussian:=row.smooth.frequency.prodMk
    (row.smooth.damping.prodMk (row.smooth.chirp.prodMk
      ((row.smooth.realCoeff 0).prodMk (row.smooth.imagCoeff 0))))
  have combined:=weighted_jet_pair (fun p:X=>(widthL p,row.density p/gain)) gaussian isOpen_univ
    (widthL.contDiff.prodMk (row.smoothDensity.div_const gain)).contDiffOn
    gaussianSmooth.contDiffOn (subset_univ Z) v N split jointPrice
  have hostEq (p:X) (hp:p∈Z):
      (fun x=>normalizedGroundParameter gain (A.mark x)) =ᶠ[𝓝 p]
        (fun x:X=>((widthL x,row.density x/gain),gaussian x)):=by
    obtain ⟨theta,wid,center⟩:=whereZ p hp
    have germ:=actual.1 ⟨p.1,theta⟩ p.2.2 center p.2.1
    filter_upwards [germ] with x hx
    change (( (row.raw x).width,(row.density x*(row.raw x).weight)/gain),gaussian x)=_
    rw [hx]
    simp only [widthL,one_smul,mul_one] <;> rfl
  have host:WeightedJetBound N v Z (fun p=>normalizedGroundParameter gain (A.mark p)) (max 1 jointFee):=by
    refine ⟨zero_le_one.trans (le_max_left _ _),?_⟩
    intro k hk p hp
    rw [((hostEq p hp).iteratedFDeriv ℝ k).eq_of_nhds]
    simpa only [max_self] using combined.2 k hk p hp
  have point(p:X)(hp:p∈Z) :
      |(A.mark p).width|≤1 ∧ |(A.mark p).weight|≤gain ∧
      ‖((A.mark p).frequency,((A.mark p).damping,((A.mark p).chirp,
        ((A.mark p).realCoeff 0,(A.mark p).imagCoeff 0))))‖≤value ∧
      ∀y:Model,rate*‖y‖^2≤(A.mark p).damping y y:=by
    obtain ⟨theta,wid,center⟩:=whereZ p hp
    have param:=(actual.2 rate value early ⟨p.1,theta⟩ p.2.2 center p.2.1)
    have eqn:=(actual.1 ⟨p.1,theta⟩ p.2.2 center p.2.1).self_of_nhds
    have w:(A.mark p).width=p.2.1:=congrArg PolynomialMark.width eqn
    have wt:(row.raw p).weight=1:=congrArg PolynomialMark.weight eqn
    have absWeight:|row.density p|≤gain:=by
      have zeroCost:|row.density p|≤densityFee:=by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
          using densityPrice.2 0 (Nat.zero_le N) p hp
      exact zeroCost.trans (le_max_right _ _)
    refine ⟨by simpa only [w] using wid,?_,param.2 0,param.1⟩
    change |row.density p*(row.raw p).weight|≤gain
    simpa only [wt,mul_one] using absWeight
  have bound:=physical_ground_slot_price A rate value positive cut rfl rfl rfl ν posν test slot N q
    v small gain (max 1 jointFee) gp host point
  simpa only [max_assoc,max_left_comm,max_comm,max_self] using bound

/-- Every width belongs to the certified native buffer above the same
original center domain. The unit density still is the original
constant material sheet density, even at nonzero width. -/
theorem ReachedGaussianPartition.unitPacket_cylinder (order:ℕ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    let u:=E₀.unitPacket R order i a
    u.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain ∧
        u.density=(fun _=>((R i.val).packet.density a:ℝ)) := by
  have spec:=((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec
  exact ⟨spec.2.1,spec.2.2.1⟩

/-- The actual ground Hessian on a sheet depends on its material
point and angular translation, and is constant in its width. The
same width-zero lower bound therefore holds at every real width. -/
theorem ReachedGaussianTarget.coefficient_damping_all_widths (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let unit:=E₀.unitPacket R order i a
    let row:=H₁.coefficient R E₀ order j C i a
    row.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain ∧
    row.raw=unit.raw ∧ ∀θ:(R i.val).packet.commonBody,∀z:(E₀.equation R i).domain,∀d:ℝ,
      (row.raw (θ.val,(d,z.val))).damping=(row.raw (θ.val,(0,z.val))).damping ∧
      ∀y:Model,row.floor.choose*‖y‖^2≤(row.raw (θ.val,(d,z.val))).damping y y := by
  intro G unit row
  have cylinder:row.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain :=
    (E₀.unitPacket_cylinder R order i a).1
  refine ⟨cylinder,rfl,?_⟩
  intro θ z d
  have buf (s:ℝ):(s,z.val)∈row.buffer:=by rw [cylinder]; exact z.property
  have mark (s:ℝ):
      (row.raw (θ.val,(s,z.val))).damping=((G.menu a).mark θ (s,z.val)).damping:=
    congrArg PolynomialMark.damping (row.marks (s,z.val) (buf s) θ)
  have actual:((G.menu a).mark θ (d,z.val)).damping=((G.menu a).mark θ (0,z.val)).damping:=rfl
  have same:=(mark d).trans (actual.trans (mark 0).symm)
  refine ⟨same,?_⟩
  intro y
  rw [same]
  exact row.floor.choose_spec.2 (θ.val,((0:ℝ),z.val)) ⟨θ.property,rfl,row.contains z.property⟩ y

/-- A lower bound for the actual sheet at zero width holds on the full
signed coefficient cylinder at every width. This uses the charged
angular mark itself, independently of the auxiliary coefficient floor. -/
theorem ReachedGaussianTarget.coefficient_sheet_damping (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (rate:ℝ)
    (floor:∀ θ:(R i.val).packet.commonBody,∀ z:(E₀.equation R i).domain,∀ y:Model,
      rate*‖y‖^2≤(((E₀.gaussian R order i).menu a).mark θ (0,z.val)).damping y y) :
    let row:=H₁.coefficient R E₀ order j C i a
    ∀ θ:(R i.val).packet.commonBody,∀ z:(E₀.equation R i).domain,∀d:ℝ,∀y:Model,
      rate*‖y‖^2≤(row.raw (θ.val,(d,z.val))).damping y y := by
  intro row θ z d y
  obtain ⟨buffer,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  have zero:((0:ℝ),z.val)∈row.buffer:=by rw [buffer];exact z.property
  rw [(damp θ z d).1,congrArg PolynomialMark.damping (row.marks (0,z.val) zero θ)]
  exact floor θ z y

/-- The source derivatives are priced up through the supplied width,
without shrinking to a width chosen from continuity at zero. This
works on the exact signed extension used in each global stage. -/
theorem ReachedGaussianTarget.coefficient_full_width_jet_price (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (cap:ℝ) :
    let G:=E₀.gaussian R order i
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let row:=H₁.coefficient R E₀ order j C i a
    (∀d:ℝ,∀z∈K,(d,z)∈row.buffer) ∧ ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a row) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ:(R i.val).packet.commonBody,∀d,|d|≤cap→∀z∈K,∀y:Model,∀k≤J,
        ‖iteratedFDeriv ℝ k read ((θ.val,(d,z)),y)‖≤B*Real.exp (-(row.floor.choose/4)*‖y‖^2) := by
  intro G K row
  obtain ⟨buffer,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  refine ⟨?_,?_⟩
  · intro d z hz
    rw [buffer]
    exact inside hz
  have price:=original_slot_price_at_width G a row K (isCompact_closedBall _ _) cap
    (fun θ ht d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self row.floor.choose_spec.1.le) (sq_nonneg _)).trans
        ((damp ⟨θ,ht⟩ ⟨z,inside hz⟩ d).2 y))
  intro test slot J read
  obtain ⟨smooth,B,positive,fee⟩:=price test slot J
  exact ⟨smooth,B,positive,fun θ=>fee θ.val θ.property⟩

/-- Admission of an already fixed amplitude, in either band, is
equivalent to two concrete tests on the original installation tube. -/
theorem ReachedGaussianPartition.band_plan_admission (order:ℕ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x h₀:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀) :
    let G:=E₀.gaussian R order i
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d:=Real.sqrt (h₀^x)
    d≤(Q.plan a).cap ↔ d≤(G.plan a).tube.cap ∧ h₀^(x/2-P.β)≤(G.plan a).tube.cap := by
  intro G Q d
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  change d≤powerPlanCap (G.plan a).tube.cap (2*P.β/x) ↔ _
  rw [powerPlanCap_iff (G.plan a).tube.positive dd (physical_band_radius P band).2.1,
    ((physical_band_radius P band).2.2 h₀ hh).2]

theorem ReachedGaussianPartition.band_stage_offset_buffer (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x h₀:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (L:ℝ) (fee:h₀^(x/2-P.β)*L≤E₀.width i.val/2) :
    let d:=Real.sqrt (h₀^x)
    let row:=H₁.coefficient R E₀ order j C i a
    ∀z∈closedBall (R i.val).center (E₀.width i.val/2),∀y:Model,‖(h₀^P.β)•y‖≤L→
      ∀s∈Icc (0:ℝ) d,(s,z-s•y)∈row.buffer := by
  intro d row z hz y hy s hs
  have ratio:d/(h₀^P.β)=h₀^(x/2-P.β):=P.growing_radius_identity hh
  have center:=power_offset_collar_of_ratio (R i.val).center (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _))
    (Real.rpow_pos_of_pos hh _) (by simpa only [ratio] using fee) hz hy hs
  rw [(H₁.coefficient_damping_all_widths R E₀ order j C i a).1]
  exact ((E₀.buffer i.val).2 center).1


/-- The material half-ball must absorb every center translation
`d / d^ν` times the support radius. This cap uses only the original
ball and cutoff. It is common to all signed Taylor stages. -/
def materialTrackCap (r L ν:ℝ) : ℝ := min 1 ((r/(2*L))^((1-ν)⁻¹))

theorem materialTrackCap_positive {r L ν:ℝ} (hr:0<r) (hL:0<L) :
    0<materialTrackCap r L ν :=
  lt_min one_pos (Real.rpow_pos_of_pos (div_pos hr (by positivity)) _)

theorem materialTrackCap_iff {r L ν d:ℝ} (hr:0<r) (hL:0<L) (hd:0<d) (small:ν<1) :
    d≤materialTrackCap r L ν ↔ d≤1 ∧ (d/d^ν)*L≤r/2 := by
  let b:=r/(2*L)
  have hb:0<b:=div_pos hr (by positivity)
  have tpos:0<1-ν:=sub_pos.mpr small
  have identity:d^(1-ν)=d/d^ν:=by rw [Real.rpow_sub hd,Real.rpow_one]
  have scale:b*L=r/2:=by dsimp [b]; field_simp [hL.ne'] <;> ring
  change d≤min 1 (b^((1-ν)⁻¹)) ↔ _
  rw [le_min_iff]
  apply and_congr_right
  intro _
  constructor
  · intro limit
    have raised:=Real.rpow_le_rpow hd.le limit tpos.le
    rw [Real.rpow_inv_rpow hb.le tpos.ne',identity] at raised
    exact (mul_le_mul_of_nonneg_right raised hL.le).trans_eq scale
  · intro limit
    have gain:d^(1-ν)≤b:=by
      rw [identity]
      exact (mul_le_mul_right hL).mp (limit.trans_eq scale.symm)
    have raised:=Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) gain (inv_nonneg.mpr tpos.le)
    rwa [Real.rpow_rpow_inv hd.le tpos.ne'] at raised

/-- The slab for an elected signed coefficient is certified by the
same cylindrical extension that built its table. Only its material
width and the true cutoff support enter the cap. -/
theorem ReachedGaussianTarget.coefficient_material_slab (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (ν:ℝ) (small:ν<1) :
    let G:=E₀.gaussian R order i
    let c:=(R i.val).center
    let r:=E₀.width i.val
    MaterialWidthSlab G a (H₁.coefficient R E₀ order j C i a) c r ν
      (materialTrackCap r (materialCutoffBound G a) ν) := by
  intro G c r
  let row:=H₁.coefficient R E₀ order j C i a
  let L:=materialCutoffBound G a
  have hr:0<r:=(E₀.buffer i.val).1
  have hL:0<L:=zero_lt_one.trans_le (materialCutoffBound_one G a)
  have inside:closedBall c r⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  obtain ⟨cyl,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  refine ⟨materialTrackCap_positive hr hL,min_le_left _ _,?_,?_,?_⟩
  · intro d _ z hz
    rw [cyl]
    exact inside hz
  · intro θ hθ d _ z hz y
    exact (mul_le_mul_of_nonneg_right (half_le_self row.floor.choose_spec.1.le) (sq_nonneg _)).trans
      ((damp ⟨θ,hθ⟩ ⟨z,inside hz⟩ d).2 y)
  · intro d hd z hz y hy s hs
    exact power_offset_collar_of_ratio c hd.1 (Real.rpow_pos_of_pos hd.1 _)
      ((materialTrackCap_iff hr hL hd.1 small).mp hd.2).2 hz hy hs


/-- The density of the selected physical sheet depends only on its center.
Pulling its derivatives to the product space costs only the actual constant
Haar density from that same room. -/
theorem ReachedGaussianTarget.coefficient_density_spatial_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (J:ℕ) (v:{s:ℝ//0<s}) (K:Set Model) (fee:ℝ)
    (bought:WeightedJetBound J v K (H₁.densityRead R E₀ order j C i a) fee) :
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    WeightedJetBound J v (packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)) row.density ((packet.density a:ℝ)*fee) := by
  intro packet row
  let gain:ℝ:=packet.density a
  have gn:0≤gain:=(packet.density a).property
  let Θ:=(l:Fin packet.count)→NativeMarkSource 96 (packet.arity l)
  let proj:(Θ×(ℝ×Model))→L[ℝ]Model:=(ContinuousLinearMap.snd ℝ ℝ Model).comp
    (ContinuousLinearMap.snd ℝ Θ (ℝ×Model))
  let f:=H₁.densityRead R E₀ order j C i a
  have reg:ContDiff ℝ ∞ f:=(H₁.densityRead_spec R E₀ order j C i a).1
  have eqn:row.density=gain • (f∘proj):=by
    funext p
    change row.density (p.1,(p.2.1,p.2.2))=gain*f p.2.2
    rw [H₁.coefficient_unit_density R E₀ order j C i a p.1 p.2.1 p.2.2,
      (E₀.unitPacket_cylinder R order i a).2]
    exact mul_comm _ _
  have normP:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    simpa only [one_mul] using (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ ‖p.2‖))
  refine ⟨mul_nonneg gn bought.1,?_⟩
  intro k hk p hp
  have jet:=proj.iteratedFDerivWithin_comp_right (reg.contDiffOn (s:=univ)) uniqueDiffOn_univ
    (by simpa only [preimage_univ] using (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ:Set (Θ×(ℝ×Model)))))
    (Set.mem_univ (proj p)) (i:=k) (by simp)
  simp only [preimage_univ,iteratedFDerivWithin_univ] at jet
  have contract:‖iteratedFDeriv ℝ k (f∘proj) p‖≤‖iteratedFDeriv ℝ k f (proj p)‖:=by
    rw [jet]
    apply ((iteratedFDeriv ℝ k f (proj p)).norm_compContinuousLinearMap_le (fun _:Fin k=>proj)).trans
    have hprod:(∏_i:Fin k,‖proj‖)≤1:=by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using pow_le_one₀ (norm_nonneg proj) normP
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ k f (proj p)))
  rw [eqn,iteratedFDeriv_const_smul_apply' ((reg.comp proj.contDiff).contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg gn]
  calc
    _ = gain*((v:ℝ)^k*‖iteratedFDeriv ℝ k (f∘proj) p‖) := by ring
    _ ≤ gain*fee := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left contract (pow_nonneg v.property.le _)).trans (bought.2 k hk (proj p) hp.2.2)) gn

/-- All tests for a fixed amplitude are readings of the original
installation tube and the original material ball. -/
def ReachedGaussianPartition.admitsBand (order:ℕ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (x h₀:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) : Prop :=
  let G:=E₀.gaussian R order i
  let d:=Real.sqrt (h₀^x)
  d≤1 ∧ d≤(G.plan a).tube.cap ∧ h₀^(x/2-P.β)≤(G.plan a).tube.cap ∧
    h₀^(x/2-P.β)*materialCutoffBound G a≤E₀.width i.val/2

theorem ReachedGaussianPartition.admitsBand_iff (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d:=Real.sqrt (h₀^x)
    E₀.admitsBand R order P x h₀ i a ↔
      d≤materialTrackCap (E₀.width i.val) (materialCutoffBound G a) ν ∧ d≤(Q.plan a).cap := by
  intro G ν Q d
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have width:=materialTrackCap_iff (E₀.buffer i.val).1 (zero_lt_one.trans_le (materialCutoffBound_one G a))
    dd (physical_band_radius P band).2.1
  rw [width,E₀.band_plan_admission R order i a P band hh,((physical_band_radius P band).2.2 h₀ hh).2]
  unfold admitsBand
  tauto

/-- The full weighted observation of the admitted source has a price
with explicit dependence on its signed density, the prior joint Gaussian
price and the mass of its original angular law. It applies at the already
chosen amplitude and uses the two original band exponents. -/
theorem ReachedGaussianTarget.paid_integrated_source (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let f:=fun z:Model=>(∫y:Model,movingCutAngularSlot G a row slot d (h₀^P.β) z y)-
      ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv l (movingAngularSlot G a row slot z y) 0)
    ContDiffOn ℝ J f (ball c (w/2)) ∧ ∀z∈ball c (w/2),∀k≤J,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤(d/(v:ℝ))^(q+1)*
        ((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q)*
          ∫y:Model,Real.exp (-(rate/16)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh admit d f
  have allowed:=physical_band_radius P band
  have hprice:0<groundParameterPrice rate value positive ν allowed.1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν allowed.1 test slot N₀ (q+1)).choose_spec.1
  have bpos:0<B:=by
    dsimp only [B]
    exact mul_pos (zero_lt_one.trans_le (le_max_left _ _))
      (mul_pos (mul_pos (by positivity) hprice) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _))
  have inside:closedBall c w⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have fits:closedBall c w⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  have prices:=H₁.paid_ground_slot R E₀ order j C i a cut rate value positive early ν allowed.1
    test slot N₀ (q+1) v one densityFee jointFee Z
    (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) density joint
  let W:=H₁.coefficient_material_slab R E₀ order j C i a ν allowed.2.1
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have bought:=((E₀.admitsBand_iff R order P band hh i a).mp admit).1
  let factor:=(d/(v:ℝ))^(q+1)*((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q)
  have factor_pos:0≤factor:=by
    dsimp only [factor,materialTaylorOffsetFactor]
    have hm:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
    positivity
  let env:=fun y:Model=>factor*Real.exp (-(rate/16)*‖y‖^2)
  have envInt:Integrable env:=(integrable_floor_gaussian n (div_pos positive (by norm_num : 0<(16:ℝ)))).const_mul factor
  have estimate (k:ℕ) (hk:k≤J) (z:Model) (hz:z∈closedBall c (w/2)) (y:Model):
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a row slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a row slot k z y) d‖≤env y:=by
    have tracks:=power_spatial_jet_from_slot_prices G ν allowed.1 allowed.2.1 a row c (E₀.buffer i.val).1 W
      rate positive test slot k q v one B bpos (fun θ hθ s hs u hu y' b hb=>
        prices (θ,(s,u)) ⟨hθ,abs_le.mp (hs.trans W.one),hu⟩ y' b (hb.trans (Nat.add_le_add_right hk _)))
    simpa only [env,factor,mul_assoc] using tracks d ⟨dd,bought⟩ z hz y
  have out:=material_integrated_error_from_envelope G ν allowed.1 allowed.2.1 a row c
    (E₀.buffer i.val).1 inside test slot J q v d dd env
    (fun y=>mul_nonneg factor_pos (Real.exp_pos _).le) envInt estimate
  have radius:d^ν=h₀^P.β:=(allowed.2.2 h₀ hh).1
  simpa only [radius,env,integral_const_mul,factor,f] using out

theorem ReachedGaussianTarget.paid_integrated_source_from_center (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (massCap weightFee jointFee:ℝ) (positiveCap:1≤massCap) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 (massCap*weightFee))*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    G.law₀.real univ≤massCap → (packet.density a:ℝ)≤massCap →
    WeightedJetBound N₀ v (closedBall c w) (H₁.densityRead R E₀ order j C i a) weightFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let f:=fun z:Model=>(∫y:Model,movingCutAngularSlot G a row slot d (h₀^P.β) z y)-
      ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv l (movingAngularSlot G a row slot z y) 0)
    ContDiffOn ℝ J f (ball c (w/2)) ∧ ∀z∈ball c (w/2),∀k≤J,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤(d/(v:ℝ))^(q+1)*
        ((1+massCap)*B*materialTaylorOffsetFactor ν rate q)*
          ∫y:Model,Real.exp (-(rate/16)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B massBound densityBound weight joint h₀ hh admit d f
  have weighted:=H₁.coefficient_density_spatial_price R E₀ order j C i a N₀ v (closedBall c w) weightFee weight
  have density:WeightedJetBound N₀ v Z row.density (massCap*weightFee):=
    ⟨mul_nonneg (zero_le_one.trans positiveCap) weight.1,fun k hk p hp=>
      (weighted.2 k hk p hp).trans (mul_le_mul_of_nonneg_right densityBound weight.1)⟩
  obtain ⟨regular,bd⟩:=H₁.paid_integrated_source R E₀ order j C i a cut P band rate value positive early
    test slot J q v one (massCap*weightFee) jointFee density joint h₀ hh admit
  refine ⟨regular,?_⟩
  intro z hz k hk
  apply (bd z hz k hk).trans
  have pprice:0≤groundParameterPrice rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1)).choose_spec.1.le
  have bnn:0≤B:=by dsimp only [B]; positivity
  have fnn:0≤materialTaylorOffsetFactor ν rate q:=by dsimp only [materialTaylorOffsetFactor]; positivity
  have intnn:0≤∫y:Model,Real.exp (-(rate/16)*‖y‖^2):=integral_nonneg (fun _=>(Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left massBound 1) bnn) fnn) (by positivity)) intnn



/-- The true Taylor row used to build the next shared tensor is paid at
the same center and with the same signed density. Each width derivative
uses one power of the purchased observation length, independently of
the number of spatial derivatives. -/
theorem ReachedGaussianTarget.paid_taylor_row (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (O:Set Model) (openO:IsOpen O) (inside:O⊆(E₀.equation R i).domain)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let N₀:=J+l
    let B:=max 1 (mass*density)*((N₀.factorial:ℝ)*
      groundParameterPrice rate value positive (1/2) (by norm_num) test slot N₀ 0*(max 1 joint)^N₀)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound N₀ v O (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K joint) →
    ContDiffOn ℝ J (originalMovingSlotCoefficient G a row slot l) O ∧
      WeightedJetBound J v O (originalMovingSlotCoefficient G a row slot l)
        (((1+mass)*B*Real.exp (1+1/rate)*∫y:Model,Real.exp (-(rate/4)*‖y‖^2))/(v:ℝ)^l) := by
  intro G packet row N₀ B hMass hDensity weight raw
  let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ O)
  have fits:O⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  have actual:=H₁.coefficient_density_spatial_price R E₀ order j C i a N₀ v O density weight
  have dd:WeightedJetBound N₀ v Z row.density (mass*density):=
    ⟨mul_nonneg (zero_le_one.trans mpos) weight.1,fun k hk z hz=>
      (actual.2 k hk z hz).trans (mul_le_mul_of_nonneg_right hDensity weight.1)⟩
  have all:=H₁.paid_ground_slot R E₀ order j C i a cut rate value positive early (1/2) (by norm_num)
    test slot N₀ 0 v one (mass*density) joint Z
    (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) dd raw
  have core:0<groundParameterPrice rate value positive (1/2) (by norm_num) test slot N₀ 0:=
    (ground_parameter_slot_prices rate value positive (1/2) (by norm_num) test slot N₀ 0).choose_spec.1
  have bpos:0<B:=by dsimp only [B]; positivity
  have atWidth:=integrated_width_coefficient_price G a row test slot J l v one O openO rate B positive bpos
    (fun θ hθ z hz y k hk=>(all (θ,(0,z)) ⟨hθ,by norm_num,hz⟩ y k hk).1)
  have massTerm:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  have greater:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_left hMass 1) bpos.le) (Real.exp_pos _).le) massTerm)
    (pow_nonneg v.property.le l)
  exact ⟨atWidth.1,atWidth.2.1.trans greater,fun k hk z hz=>(atWidth.2.2 k hk z hz).trans greater⟩

/-- The actual elected partition supplies the four scaled product-rule
coefficients on the entire original ground domain. The scale inside the
differential factors remains the bump width even for a smaller observer. -/
theorem ReachedGaussianPartition.selected_mask_prices (i:↥E₀.labels)
    (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (within:(v:ℝ)≤w)
    (siteSmall:(site.scale:ℝ)≤1) (u₀ u₁:Model) (J:ℕ) :
    let e:=site.chart (owner i.val)
    let O:=(E₀.equation R i).domain
    let α:=materialChartPart e (E₀.amplitude R i)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let L:=max 1 (max ‖u₀‖ ‖u₁‖)
    ∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s)
      (L^2*(2^J*A*A)) := by
  intro e O α A L s
  have openO:IsOpen O:=(E₀.equation R i).openDomain
  have orig:O⊆CenteredGaussianMenu.sourceInterior site (owner i.val):=
    subset_closure.trans (R i.val).source
  obtain ⟨_,pr⟩:=E₀.physical_amplitude_observer R (w:ℝ) bumps siteSmall (J+1) (owner i.val) O orig
  have on:EqOn α ((E₀.amplitude R i) ∘ (e.symm:Model→M)) e.target:=
    fun _ hz=>materialChartPart_on_target e (E₀.amplitude R i) hz
  have native:WeightedJetBound (J+1) w O α A:=by
    refine ⟨(pr i).1,?_⟩
    intro k hk z hz
    have h:e.target∈𝓝 z:=e.open_target.mem_nhds ((E₀.equation R i).inside hz)
    have near:α=ᶠ[𝓝 z] ((E₀.amplitude R i) ∘ (e.symm:Model→M)):=eventuallyEq_of_mem h on
    rw [(near.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (pr i).2 k hk z hz
  have smooth:ContDiff ℝ ∞ α:=((E₀.amplitude_data R).2.2.1 i).1
  have L1:1≤L:=le_max_left _ _
  have Lpos:0<L:=zero_lt_one.trans_le L1
  let b₀:=L⁻¹ • u₀
  let b₁:=L⁻¹ • u₁
  have unit (u:Model) (hu:‖u‖≤L):‖L⁻¹ • u‖≤1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos Lpos,←div_eq_inv_mul]
    exact (div_le_one Lpos).2 hu
  have b₀one:‖b₀‖≤1:=unit _ ((le_max_left _ _).trans (le_max_right _ _))
  have b₁one:‖b₁‖≤1:=unit _ ((le_max_right _ _).trans (le_max_right _ _))
  have input:=scaledMaterialMaskWeight_price α openO smooth.contDiffOn Subset.rfl w J native b₀ b₁ b₀one b₁one s
  let normField:=fun z=>scaledMaterialMaskWeights α (w:ℝ) b₀ b₁ z s
  have price:=weighted_jet_scale_comparison normField O w v J input (le_refl (1:ℝ))
    (by simpa only [one_mul] using within)
  have hprice:WeightedJetBound J v O normField (2^J*A*A):=by simpa only [one_pow,one_mul] using price
  have regular:ContDiffOn ℝ ∞ normField O:=
    scaledMaterialMaskWeights_smooth α openO smooth.contDiffOn w b₀ b₁ s
  have eqn:scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s=(fun z=>L^(maskedCutDerivativeCount s) • normField z):=by
    funext z
    fin_cases s <;> simp [normField,scaledMaskedMultiplier,maskedMomentMultiplier,maskedCutDerivativeCount,
      scaledMaterialMaskWeights,b₀,b₁,map_smul,smul_eq_mul] <;> field_simp [Lpos.ne'] <;> ring
  have amplified:=weighted_jet_fixed_scalar normField openO regular Subset.rfl v J hprice (L^(maskedCutDerivativeCount s))
  have less:|L^(maskedCutDerivativeCount s)|*(2^J*A*A)≤L^2*(2^J*A*A):=by
    rw [abs_of_nonneg (pow_nonneg Lpos.le _)]
    apply mul_le_mul_of_nonneg_right _ hprice.1
    apply pow_le_pow_right₀ L1
    fin_cases s <;> decide
  rw [eqn]
  exact ⟨amplified.1.trans less,fun k hk z hz=>(amplified.2 k hk z hz).trans less⟩

/-- The Gaussian integral and the finite-dimensional parameter price in
the unmasked width coefficient, without its inverse observation length. -/
def physicalWidthCoefficientFee (mass density joint rate value:ℝ) (positive:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) : ℝ :=
  let N:=J+l
  let B:=max 1 (mass*density)*((N.factorial:ℝ)*
    groundParameterPrice rate value positive (1/2) (by norm_num) test slot N 0*(max 1 joint)^N)
  (1+mass)*B*Real.exp (1+1/rate)*∫y:Model,Real.exp (-(rate/4)*‖y‖^2)

private theorem widthCoefficientFee_nonneg (mass density joint rate value:ℝ)
    (m:1≤mass) (positive:0<rate) (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) :
    0≤physicalWidthCoefficientFee mass density joint rate value positive test slot J l := by
  have math:0≤groundParameterPrice rate value positive (1/2) (by norm_num) test slot (J+l) 0:=
    (ground_parameter_slot_prices rate value positive (1/2) (by norm_num) test slot _ _).choose_spec.1.le
  have integ:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  dsimp only [physicalWidthCoefficientFee]
  positivity

/-- A fixed entry of the intrinsic tensor used to choose the next target.
After normalization by the actual observation length to the width degree,
the estimate only charges the early maximum number of sheets and four
Gaussian integrals. The room and the signed history are the original ones. -/
theorem ReachedGaussianTarget.paid_contribution_slot (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (count:ℕ) (counted:(R i.val).packet.count≤count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (p₀ p₁:Fin n) (J:ℕ) (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1)
    (O:Set Model) (openO:IsOpen O) (inside:O⊆(E₀.equation R i).domain)
    (mass density joint maskFee:ℝ) (mpos:1≤mass) :
    let e:=site.chart (owner i.val)
    let G:=E₀.gaussian R order i
    let α:=materialChartPart e (E₀.amplitude R i)
    let u₀:=nativeSlotBasis n p₀
    let u₁:=nativeSlotBasis n p₁
    let cost:=fun s:Fin 4=>physicalWidthCoefficientFee mass density joint rate value positive
      p₀ (maskedMomentSlot u₀ u₁ s) J (k-maskedMomentDegree s)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀a,WeightedJetBound (J+k) v O (H₁.densityRead R E₀ order j C i a) density) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint) →
    (∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s) maskFee) →
    JetBudget J v O O (fun z=>(v:ℝ)^k*
        chartTensorField e (H₁.contribution R E₀ order j k C i).val z u₀ u₁)
      ((count:ℝ)*∑s:Fin 4,2^J*maskFee*cost s) := by
  classical
  intro e G α u₀ u₁ cost lawMass sheetMass weights gaussian mask
  let coeff:=H₁.coefficient R E₀ order j C i
  let f:=fun a z=>(v:ℝ)^k*originalMaskedCoefficient G a (coeff a) α u₀ u₁ k z
  let bound:=∑s:Fin 4,2^J*maskFee*cost s
  have pos (s:Fin 4):0≤cost s:=widthCoefficientFee_nonneg _ _ _ _ _ mpos positive _ _ _ _
  have nn:0≤bound:=Finset.sum_nonneg (fun s _=>mul_nonneg (mul_nonneg (by positivity) (mask s).1) (pos s))
  have per (a:Fin (R i.val).packet.count):JetBudget J v O O (f a) bound:=by
    apply normalized_masked_material_coefficient G a (coeff a) α ((E₀.amplitude_data R).2.2.1 i).1
      u₀ u₁ J k w v within one O openO maskFee cost pos mask
    intro s eligible
    let l:=k-maskedMomentDegree s
    have enough:J+l≤J+k:=Nat.add_le_add_left (Nat.sub_le _ _) J
    have w₁:WeightedJetBound (J+l) v O (H₁.densityRead R E₀ order j C i a) density:=
      ⟨(weights a).1,fun n hn=>(weights a).2 n (hn.trans enough)⟩
    have g₁:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+l) v K joint:=by
      intro K hK b size co reads u
      have h:=gaussian K hK b size co reads u
      exact ⟨h.1,fun n hn=>h.2 n (hn.trans enough)⟩
    exact H₁.paid_taylor_row R E₀ order j C i a cut rate value positive early p₀ (maskedMomentSlot u₀ u₁ s)
      J l v one O openO inside mass density joint mpos lawMass (sheetMass a) w₁ g₁
  have all:=sum_material_jets openO f (fun _=>bound) per
  let field:=fun z=>(v:ℝ)^k*chartTensorField e (H₁.contribution R E₀ order j k C i).val z u₀ u₁
  have same:EqOn field (∑a,f a) O:=by
    intro z hz
    let zz:(E₀.equation R i).domain:=⟨z,inside hz⟩
    have each:=material_table_masked_coefficient G (E₀.energy R order i) coeff α p₀ p₁
      (H₁.thick R E₀ order j C i) k zz
    have original:=H₁.contribution_slot R E₀ order j k C i zz p₀ p₁
    change (v:ℝ)^k*chartTensorField e (H₁.contribution R E₀ order j k C i).val z u₀ u₁=_
    rw [show chartTensorField e (H₁.contribution R E₀ order j k C i).val z u₀ u₁=
      ∑a,originalMaskedCoefficient G a (coeff a) α u₀ u₁ k z from original.trans each.symm,Finset.mul_sum]
    rfl
  have less:(∑_a:Fin (R i.val).packet.count,bound)≤(count:ℝ)*bound:=by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (mul_le_mul_of_nonneg_right (show ((R i.val).packet.count:ℝ)≤count by exact_mod_cast counted) nn)
  refine ⟨all.1.congr same,all.2.1.trans less,?_⟩
  intro k₀ hk₀ z hz
  have germ:field=ᶠ[𝓝 z] ∑a,f a:=eventuallyEq_of_mem (openO.mem_nhds hz) same
  change (v:ℝ)^k₀*‖iteratedFDeriv ℝ k₀ field z‖≤_
  rw [(germ.iteratedFDeriv ℝ k₀).eq_of_nhds]
  exact (all.2.2 k₀ hk₀ z hz).trans less

private def materialSlotAssembler : (Fin n×Fin n→ℝ)→L[ℝ]ChartForm Model :=
  LinearMap.toContinuousLinearMap {
    toFun:=materialSlotForm
    map_add':=by
      intro a b
      apply chartForm_eq_of_slots
      intro i j
      simp only [ContinuousLinearMap.add_apply,materialSlotForm_read,Pi.add_apply]
    map_smul':=by
      intro c a
      apply chartForm_eq_of_slots
      intro i j
      simp only [RingHom.id_apply,ContinuousLinearMap.smul_apply,materialSlotForm_read,Pi.smul_apply,
        smul_eq_mul] }

private theorem ReachedGaussianTarget.own_tensor_chart (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    {z:Model} (hz:z∈(site.chart (owner i.val)).target) :
    chartTensorField (site.chart (owner i.val)) (H₁.contribution R E₀ order j k C i).val z=
      H₁.localPrimary R E₀ order j k C i z := by
  let e:=site.chart (owner i.val)
  have maximal:=original_mixed_chart_maximal (site:=site) (owner i.val)
  have read:=materialPatchTensor_observed e e maximal maximal (H₁.localPrimary R E₀ order j k C i)
    (H₁.localPrimary_symmetric R E₀ order j k C i) hz (e.map_target hz)
  have near:(e:M→Model) ∘ (e.symm:Model→M)=ᶠ[𝓝 z] id:=
    eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun y hy=>e.right_inv hy)
  change chartTensorField e (materialPatchTensor e _ _).val z=_
  rw [read,near.fderiv_eq (𝕜:=ℝ),fderiv_id,e.right_inv hz]
  rfl

/-- Price the whole bilinear coefficient in its physical chart. All
spatial derivatives of the two native slots are assembled by one
fixed continuous linear map. The finite sum in the fee uses only n. -/
theorem ReachedGaussianTarget.paid_native_tensor (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (count:ℕ) (counted:(R i.val).packet.count≤count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (J:ℕ) (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let O:=(E₀.equation R i).domain
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let b:=nativeSlotBasis n
    let bill:=fun a:Fin n×Fin n=>
      let L:=max 1 (max ‖b a.1‖ ‖b a.2‖)
      (count:ℝ)*∑s:Fin 4,2^J*(L^2*(2^J*ampFee*ampFee))*
        physicalWidthCoefficientFee mass density joint rate value positive a.1
          (maskedMomentSlot (b a.1) (b a.2) s) J (k-maskedMomentDegree s)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀a,WeightedJetBound (J+k) v O (H₁.densityRead R E₀ order j C i a) density) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint) →
    WeightedJetBound J v O (fun z=>(v:ℝ)^k • H₁.localPrimary R E₀ order j k C i z)
      (‖materialSlotAssembler (n:=n)‖*∑a:Fin n×Fin n,bill a) := by
  classical
  intro G O ampFee b bill lawMass sheetMass weights gaussian
  let e:=site.chart (owner i.val)
  let orig:=H₁.localPrimary R E₀ order j k C i
  let f:Fin n×Fin n→Model→ℝ:=fun a z=>(v:ℝ)^k*orig z (b a.1) (b a.2)
  have reg:=H₁.localPrimary_regular R E₀ order j k C i
  have opened:IsOpen O:=(E₀.equation R i).openDomain
  have regular (a:Fin n×Fin n):ContDiffOn ℝ ∞ (f a) O:=
    (contDiff_const.mul ((reg.clm_apply contDiff_const).clm_apply contDiff_const)).contDiffOn
  have per (a:Fin n×Fin n):WeightedJetBound J v O (f a) (bill a):=by
    let rad:=max 1 (max ‖b a.1‖ ‖b a.2‖)
    have mask:=E₀.selected_mask_prices R i w v bumps within siteSmall (b a.1) (b a.2) J
    have p:=H₁.paid_contribution_slot R E₀ order j k C i count counted cut rate value positive early
      a.1 a.2 J w v within one O opened Subset.rfl mass density joint (rad^2*(2^J*ampFee*ampFee))
      mpos lawMass sheetMass weights gaussian mask
    refine ⟨p.2.1,?_⟩
    intro l hl z hz
    have eqn:f a=ᶠ[𝓝 z] (fun x=>(v:ℝ)^k*
      chartTensorField e (H₁.contribution R E₀ order j k C i).val x (b a.1) (b a.2)):=by
      filter_upwards [opened.mem_nhds hz] with x hx
      rw [H₁.own_tensor_chart R E₀ order j k C i ((E₀.equation R i).inside hx)]
    rw [(eqn.iteratedFDeriv ℝ l).eq_of_nhds]
    exact p.2.2 l hl z hz
  have nn (a):0≤bill a:=(per a).1
  have sumPos:0≤∑a,bill a:=Finset.sum_nonneg (fun a _=>nn a)
  have all:=weighted_jet_finite_family f opened regular Subset.rfl v J (∑a,bill a) sumPos (fun a=>
    ⟨sumPos,fun l hl z hz=>((per a).2 l hl z hz).trans (material_fee_le_sum bill nn a)⟩)
  let slots:=fun z a=>f a z
  have same:(fun z=>(v:ℝ)^k • orig z)=(materialSlotAssembler (n:=n)) ∘ slots:=by
    funext z
    apply chartForm_eq_of_slots
    intro p q
    change (v:ℝ)^k*(orig z (b p) (b q))=materialSlotForm (slots z) (b p) (b q)
    rw [materialSlotForm_read]
  rw [same]
  exact weighted_jet_linear_image materialSlotAssembler slots opened (contDiffOn_pi.mpr regular)
    Subset.rfl v J le_rfl all

/-- The fee at unit density is a function of the physical dimension,
fixed Gaussian and atlas data, number of earlier sheets and two finite
grades. It can be evaluated before the reached center and its widths. -/
def nativeMaterialCoefficientPrice (n count J k:ℕ) (ampFee mass joint rate value:ℝ) (positive:0<rate) : ℝ :=
  let b:=nativeSlotBasis n
  ‖materialSlotAssembler (n:=n)‖*∑a:Fin n×Fin n,
    (count:ℝ)*∑s:Fin 4,2^J*((max 1 (max ‖b a.1‖ ‖b a.2‖))^2*(2^J*ampFee*ampFee))*
      physicalWidthCoefficientFee mass 0 joint rate value positive a.1
        (maskedMomentSlot (b a.1) (b a.2) s) J (k-maskedMomentDegree s)

theorem nativeMaterialCoefficientPrice_nonneg (n count J k:ℕ) (A mass joint rate value:ℝ)
    (hm:1≤mass) (p:0<rate) : 0≤nativeMaterialCoefficientPrice n count J k A mass joint rate value p := by
  unfold nativeMaterialCoefficientPrice
  dsimp only
  apply mul_nonneg (norm_nonneg _) (Finset.sum_nonneg ?_)
  intro ij _
  apply mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg ?_)
  intro s _
  apply mul_nonneg _ (widthCoefficientFee_nonneg _ _ _ _ _ hm p _ _ _ _)
  have nA:0≤(2:ℝ)^J*A*A:=by rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
  positivity

/-- A normalized earlier density pays the corresponding power of the
next actual tensor. The additive unit in the Gaussian envelope only
costs one, since the actual observation length is at most one. -/
theorem ReachedGaussianTarget.normalized_native_tensor (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (count:ℕ) (counted:(R i.val).packet.count≤count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (J:ℕ) (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) (dn:0≤density) :
    let O:=(E₀.equation R i).domain
    let G:=E₀.gaussian R order i
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀a,WeightedJetBound (J+k) v O (H₁.densityRead R E₀ order j C i a) (density/(v:ℝ)^j)) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint) →
    WeightedJetBound J v O (fun z=>(v:ℝ)^(j+k) • H₁.localPrimary R E₀ order j k C i z)
      ((1+mass*density)*nativeMaterialCoefficientPrice n count J k A mass joint rate value positive) := by
  classical
  intro O G A lawMass sheetMass weights gaussian
  let S₀:=nativeMaterialCoefficientPrice n count J k A mass joint rate value positive
  let gain:=(v:ℝ)^j
  let F:=fun z=>(v:ℝ)^k • H₁.localPrimary R E₀ order j k C i z
  have zeroGain:0<gain:=pow_pos v.property j
  have unitGain:gain≤1:=pow_le_one₀ v.property.le one
  have bb:=H₁.paid_native_tensor R E₀ order j k C i count counted cut rate value positive early J w v within
    one bumps siteSmall mass (density/gain) joint mpos lawMass sheetMass weights gaussian
  have piece (test:Fin n) (slot:(Model×Model)⊕Option Model) (l:ℕ) :
      physicalWidthCoefficientFee mass (density/gain) joint rate value positive test slot J l=
        max 1 (mass*(density/gain))*physicalWidthCoefficientFee mass 0 joint rate value positive test slot J l:=by
    simp only [physicalWidthCoefficientFee,mul_zero,max_eq_left zero_le_one]
    ring
  let am:=max 1 (mass*(density/gain))
  let b:=nativeSlotBasis n
  let B:=fun ij:Fin n×Fin n=>(max 1 (max ‖b ij.1‖ ‖b ij.2‖))^2*(2^J*A*A)
  let supply:=fun (d:ℝ) (ij:Fin n×Fin n) (s:Fin 4)=>
    physicalWidthCoefficientFee mass d joint rate value positive ij.1
      (maskedMomentSlot (b ij.1) (b ij.2) s) J (k-maskedMomentDegree s)
  let term:=fun (d:ℝ) (ij:Fin n×Fin n)=>(count:ℝ)*∑s:Fin 4,2^J*B ij*supply d ij s
  have peel (ij:Fin n×Fin n):term (density/gain) ij=am*term 0 ij:=by
    have inner (s:Fin 4):2^J*B ij*supply (density/gain) ij s=am*(2^J*B ij*supply 0 ij s):=by
      rw [show supply (density/gain) ij s=am*supply 0 ij s from piece _ _ _]
      ring
    dsimp only [term]
    simp_rw [inner]
    rw [←Finset.mul_sum]
    ring
  change WeightedJetBound J v O F (‖materialSlotAssembler (n:=n)‖*∑ij,term (density/gain) ij) at bb
  have paid:WeightedJetBound J v O F (max 1 (mass*(density/gain))*S₀):=by
    change WeightedJetBound J v O F (am*(‖materialSlotAssembler (n:=n)‖*∑ij,term 0 ij))
    have eqn:‖materialSlotAssembler (n:=n)‖*(∑ij,term (density/gain) ij)=
        am*(‖materialSlotAssembler (n:=n)‖*∑ij,term 0 ij):=by
      simp_rw [peel]
      rw [←Finset.mul_sum]
      ring
    rwa [eqn] at bb
  have smooth:ContDiffOn ℝ ∞ F O:=
    ((H₁.localPrimary_regular R E₀ order j k C i).contDiffOn).const_smul _
  have res:=weighted_jet_fixed_scalar F (E₀.equation R i).openDomain smooth Subset.rfl v J paid gain
  have nnS:0≤S₀:=nativeMaterialCoefficientPrice_nonneg _ _ _ _ _ _ _ _ _ mpos positive
  have factor:gain*max 1 (mass*(density/gain))≤1+mass*density:=by
    rw [mul_max_of_nonneg _ _ zeroGain.le,mul_one]
    apply max_le
    · exact unitGain.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans mpos) dn))
    · rw [show gain*(mass*(density/gain))=mass*density by field_simp [zeroGain.ne']]
      linarith
  have less:|gain|*(max 1 (mass*(density/gain))*S₀)≤(1+mass*density)*S₀:=by
    rw [abs_of_pos zeroGain,←mul_assoc]
    exact mul_le_mul_of_nonneg_right factor nnS
  have actual:(fun z=>(v:ℝ)^(j+k) • H₁.localPrimary R E₀ order j k C i z)=(fun z=>gain • F z):=by
    funext z
    simp only [F,gain,pow_add,smul_smul]
  rw [actual]
  exact ⟨res.1.trans less,fun l hl z hz=>(res.2 l hl z hz).trans less⟩


/-- In any true observing chart an original contribution vanishes on a
neighborhood of every material point outside its amplitude support. -/
private theorem ReachedGaussianTarget.observer_off_amplitude (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (observer:L) (z:Model) (hz:z∈(site.chart observer).target)
    (off:(site.chart observer).symm z∉tsupport (E₀.amplitude R i)) :
    chartTensorField (site.chart observer) (H₁.contribution R E₀ order j k C i).val=ᶠ[𝓝 z] 0 := by
  let e:=site.chart (owner i.val)
  let ob:=site.chart observer
  have far:∀ᶠ y in 𝓝 z,ob.symm y∉tsupport (E₀.amplitude R i):=
    (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
  filter_upwards [far,ob.open_target.mem_nhds hz] with y gone target
  by_cases hit:ob.symm y∈e.source
  · change chartTensorField ob (materialPatchTensor e _ _).val y=0
    rw [materialPatchTensor_observed e ob (original_mixed_chart_maximal (site:=site) _)
      (original_mixed_chart_maximal (site:=site) _) _ _ target hit]
    rw [H₁.localPrimary_off R E₀ order j k C i (e (ob.symm y)) (e.map_source hit)
      (by simpa only [e.left_inv hit] using gone)]
    ext u v
    rfl
  · ext u v
    change (if ob.symm y∈e.source then forgetScalarForm _ else 0)
      (inverseChartTangent ob y u) (inverseChartTangent ob y v)=0
    simp [hit]

/-- Sum the actual earlier room tensors in a fixed observing chart, with
the early packing multiplicity in place of the number of centers.
The only pointwise estimates needed are those on closed, active supports. -/
private theorem ReachedGaussianTarget.sum_observed_contributions (order j k:ℕ) (C:ℝ) (observer:L)
    (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (gain:ℝ) (J:ℕ)
    (Z:Set Model) (inside:Z⊆(site.chart observer).target) (fee:ℝ) (nn:0≤fee)
    (per:∀i:↥E₀.labels,∀x∈Z,(site.chart observer).symm x∈tsupport (E₀.amplitude R i) →
      ∀l≤J,(v:ℝ)^l*‖iteratedFDeriv ℝ l (fun y=>gain • chartTensorField (site.chart observer)
        (H₁.contribution R E₀ order j k C i).val y) x‖≤fee) :
    WeightedJetBound J v Z (fun z=>∑i:↥E₀.labels,gain • chartTensorField (site.chart observer)
      (H₁.contribution R E₀ order j k C i).val z) ((physicalMaterialOverlap (n:=n) M L:ℝ)*fee) := by
  classical
  let ob:=site.chart observer
  let field:=fun (i:↥E₀.labels) (z:Model)=>gain • chartTensorField ob
    (H₁.contribution R E₀ order j k C i).val z
  have vanishes (i:↥E₀.labels) (x:Model) (hx:x∈Z) (off:ob.symm x∉tsupport (E₀.amplitude R i)) :
      field i=ᶠ[𝓝 x] 0:=by
    have near:=H₁.observer_off_amplitude R E₀ order j k C i observer x (inside hx) off
    filter_upwards [near] with y hy
    simp only [field,hy,Pi.zero_apply,smul_zero]
  have each (i:↥E₀.labels):WeightedJetBound J v Z (field i) fee:=by
    refine ⟨nn,?_⟩
    intro l hl x hx
    by_cases live:ob.symm x∈tsupport (E₀.amplitude R i)
    · exact per i x hx live l hl
    · have jet:iteratedFDeriv ℝ l (field i) x=0:=by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using ((vanishes i x hx live).iteratedFDeriv ℝ l).eq_of_nhds
      rw [jet,norm_zero,mul_zero]
      exact nn
  obtain ⟨hw,small,inner,covered,overlap,support,form⟩:=bumps
  apply weighted_jet_sum_overlap field ob.open_target
    (fun i=>(H₁.contribution_regular R E₀ order j k C i ob
      (original_mixed_chart_maximal (site:=site) observer)).const_smul gain)
    inside v J (physicalMaterialOverlap (n:=n) M L) each nn
  intro x hx
  let patches:=fun i:↥E₀.labels=>materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
    (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
  have subset:Finset.univ.filter (fun i:↥E₀.labels=>x∈tsupport (field i))⊆
      Finset.univ.filter (fun i:↥E₀.labels=>ob.symm x∈tsupport (patches i)):=by
    intro i hi
    have trueSupport:ob.symm x∈tsupport (E₀.amplitude R i):=by
      by_contra off
      exact (notMem_tsupport_iff_eventuallyEq.mpr (vanishes i x hx off)) (Finset.mem_filter.mp hi).2
    have names:tsupport (E₀.amplitude R i)=tsupport (patches i):=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,names ▸ trueSupport⟩
  exact (Finset.card_le_card subset).trans (overlap (ob.symm x))

/-- The next target reads the negative of the same transported tensor
sum. All chart changes in the hypothesis refer to precisely the earlier
summands that entered the global recursion and to their actual supports. -/
theorem ReachedGaussianPartition.feedback_from_observed_rows (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (J:ℕ)
    (fee:Fin (j+1)→ℝ) (nn:∀b,0≤fee b) :
    let O:=(E₀.equation R i).domain
    let ob:=site.chart (owner i.val)
    let read:=integerFeedbackStressRead (E₀.equation R i).stress
    let stages:=E₀.sharedTargets R order C
    let before:=fun b:Fin(j+1)=>(j+1)-(b.val+1)
    let gain:=(v:ℝ)^(j+1)
    (∀b:Fin(j+1),∀l:↥E₀.labels,∀z∈O,ob.symm z∈tsupport (E₀.amplitude R l) →
      ∀p≤J,(v:ℝ)^p*‖iteratedFDeriv ℝ p (fun y=>gain • chartTensorField ob
        ((stages (before b)).contribution R E₀ order (before b) (b.val+1) C l).val y) z‖≤fee b) →
    WeightedJetBound J v O (fun z=>gain • (stages (j+1)).chartRead i z)
      (‖read‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*∑b,fee b)) := by
  classical
  intro O ob read stages before gain per
  let K:=physicalMaterialOverlap (n:=n) M L
  let row:=fun (b:Fin(j+1)) (z:Model)=>∑l:↥E₀.labels,gain • chartTensorField ob
    ((stages (before b)).contribution R E₀ order (before b) (b.val+1) C l).val z
  have openO:IsOpen O:=(E₀.equation R i).openDomain
  have into:O⊆ob.target:=(E₀.equation R i).inside
  have smooth (b:Fin(j+1)):ContDiffOn ℝ ∞ (row b) O:=by
    apply ContDiffOn.sum (s:=Finset.univ)
    intro l _
    exact (((stages (before b)).contribution_regular R E₀ order (before b) (b.val+1) C l ob
      (original_mixed_chart_maximal (site:=site) _)).mono into).const_smul gain
  have each (b):JetBudget J v O O (row b) ((K:ℝ)*fee b):=
    ⟨(smooth b).of_le (by simp),(stages (before b)).sum_observed_contributions R E₀ order (before b)
      (b.val+1) C (owner i.val) w v bumps gain J O into (fee b) (nn b) (per b)⟩
  have total:=sum_material_jets openO row (fun b=>(K:ℝ)*fee b) each
  let all:=fun z=>∑b,row b z
  have cost:WeightedJetBound J v O all ((K:ℝ)*∑b,fee b):=by
    simpa only [all,Finset.sum_apply,Finset.mul_sum] using total.2
  have reg:ContDiffOn ℝ ∞ all O:=ContDiffOn.sum (s:=Finset.univ) (fun b _=>smooth b)
  let negRead:ChartForm Model→L[ℝ]StrongDual ℝ S:=-read
  have lc:‖negRead‖≤‖read‖:=by simp only [negRead,norm_neg,le_refl]
  have charged:=weighted_jet_linear_image negRead all openO reg Subset.rfl v J lc cost
  refine ⟨charged.1,?_⟩
  intro p hp z hz
  have near:(fun y=>gain • (stages (j+1)).chartRead i y)=ᶠ[𝓝 z] negRead ∘ all:=by
    filter_upwards [openO.mem_nhds hz] with y hy
    rw [E₀.succ_read_previous R order j C i hy]
    simp only [ReachedGaussianPartition.previousMaterialRows,Function.comp_apply,read,negRead,all,
      row,before,stages,map_sum,map_smul,ContinuousLinearMap.neg_apply,Finset.smul_sum,smul_neg]
  rw [(near.iteratedFDeriv ℝ p).eq_of_nhds]
  exact charged.2 p hp z hz


/-- The actual native-coordinate transition at every active support
point belongs to the fixed compact overlap of the two original charts. -/
private theorem ReachedGaussianTarget.active_pullback_price (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (o:L) (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (small:(v:ℝ)≤1)
    (gain:ℝ) (J:ℕ) (fee:ℝ)
    (price:WeightedJetBound J v (E₀.equation R i).domain
      (fun z=>gain • H₁.localPrimary R E₀ order j k C i z) fee)
    (z:Model) (hz:z∈CenteredGaussianMenu.sourceInterior site o)
    (live:(site.chart o).symm z∈tsupport (E₀.amplitude R i)) :
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (J+1)).choose
    WeightedJetBound J v ({z}:Set Model)
      (fun y=>gain • chartTensorField (site.chart o) (H₁.contribution R E₀ order j k C i).val y)
      (materialTensorPullbackPrice J A*fee) := by
  intro A
  obtain ⟨hw,_,buffers,_,_,support,_⟩:=bumps
  let e:=site.chart (owner i.val)
  let ob:=site.chart o
  let g:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
  let base:=H₁.localPrimary R E₀ order j k C i
  let F:=fun y=>gain • base y
  let Ω:=ob.target ∩ (ob.symm:Model→M) ⁻¹' e.source
  have opened:IsOpen Ω:=ob.isOpen_inter_preimage_symm e.open_source
  have good:(ob.symm z)∈tsupport (materialPhysicalBump e (R i.val).center w):=by
    rw [←support i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i]
    exact live
  have active:=materialPhysicalBump_support_read e (R i.val).center w
    ((buffers i).trans inter_subset_right) good
  have here:z∈Ω:=⟨(interior_subset hz).1,active.1⟩
  have inRoom:g z∈(E₀.equation R i).domain:=(buffers i (Metric.mem_closedBall.mpr active.2)).1
  have src:= (R i.val).source (subset_closure inRoom)
  have inCore:ob.symm z∈site.window (owner i.val):=by
    have h:e.symm (e (ob.symm z))∈site.window (owner i.val):=(interior_subset src).2
    rwa [e.left_inv active.1] at h
  let trans:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (J+1)
  have pr (l:ℕ) (lo:1≤l) (hi:l≤J+1):‖iteratedFDeriv ℝ l g z‖≤A^l:=
    trans.choose_spec.2 (owner i.val) o (site.center (owner i.val)) (site.center o) site.scale
      siteSmall l lo hi z here.1 ⟨inCore,(interior_subset hz).2⟩
  have sf:ContDiff ℝ ∞ F:=(H₁.localPrimary_regular R E₀ order j k C i).const_smul gain
  have sg:ContDiffOn ℝ ∞ g Ω:=maximalTransition_contDiffOn
    (original_mixed_chart_maximal (site:=site) (owner i.val)) (original_mixed_chart_maximal (site:=site) o)
  have atSource:WeightedJetBound J v ({g z}:Set Model) F fee:=by
    refine ⟨price.1,?_⟩
    intro l hl y hy
    have eqn:y=g z:=mem_singleton_iff.mp hy
    simpa only [eqn] using price.2 l hl (g z) inRoom
  have pulled:=material_tensor_pullback_point_price g F opened isOpen_univ sg sf.contDiffOn z here (mem_univ _)
    v small J trans.choose_spec.1 atSource pr
  refine ⟨pulled.1,?_⟩
  intro l hl y hy
  have equal:y=z:=mem_singleton_iff.mp hy
  subst y
  have near:(fun y=>gain • chartTensorField ob (H₁.contribution R E₀ order j k C i).val y)=ᶠ[𝓝 z]
      (fun y=>(F (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)):=by
    filter_upwards [opened.mem_nhds here] with y hy
    change gain • chartTensorField ob (materialPatchTensor e _ _).val y=_
    rw [materialPatchTensor_observed e ob (original_mixed_chart_maximal (site:=site) _)
      (original_mixed_chart_maximal (site:=site) _) _ _ hy.1 hy.2]
    ext u t
    rfl
  rw [(near.iteratedFDeriv ℝ l).eq_of_nhds]
  exact pulled.2 l hl z (mem_singleton z)


/-- Transferring a normalized material field back to its unscaled
physical coordinates preserves every derivative with the reciprocal
constant. The multiplier is a single positive real on the entire chart. -/
private theorem unscale_material_source {V₀:Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {J:ℕ} {O:Set Model} (op:IsOpen O) (F:Model→V₀) (smooth:ContDiffOn ℝ ∞ F O)
    (v:{s:ℝ//0<s}) (k:ℕ) (B:ℝ)
    (price:WeightedJetBound J v O (fun z=>(v:ℝ)^k • F z) B) :
    WeightedJetBound J v O F (B/(v:ℝ)^k) := by
  have positive:0<(v:ℝ)^k:=pow_pos v.property k
  refine ⟨div_nonneg price.1 positive.le,?_⟩
  intro l hl z hz
  have equal:=price.2 l hl z hz
  rw [iteratedFDeriv_const_smul_apply' ((smooth.contDiffAt (op.mem_nhds hz)).of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos positive] at equal
  apply (le_div_iff₀ positive).2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using equal

/-- A single step of the physical triangular recursion in normalized
coordinates. The previous density in degree j−b contributes to width
degree b+1. The two exponents add to j+1 before moving either slot
to the observing chart. -/
theorem ReachedGaussianPartition.feedback_from_native_densities (order j J:ℕ) (C:ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint:ℝ) (positive:0<rate) (mpos:1≤mass)
    (counts:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (density:Fin (j+1)→ℝ) (nn:∀b,0≤density b) :
    let o:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let stages:=E₀.sharedTargets R order C
    let prev:=fun b:Fin(j+1)=>(j+1)-(b.val+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (J+1)).choose
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let bill:=fun b:Fin(j+1)=>materialTensorPullbackPrice J A*((1+mass*density b)*
      nativeMaterialCoefficientPrice n count J (b.val+1) ampFee mass joint rate value positive)
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(b:Fin(j+1)) (i:↥E₀.labels) a,WeightedJetBound (J+(b.val+1)) v (o i)
      (fun z=>(v:ℝ)^(prev b) • (stages (prev b)).densityRead R E₀ order (prev b) C i a z) (density b)) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice (J+(j+1)) v K joint) →
    ∀i:↥E₀.labels,WeightedJetBound J v (o i)
      (fun z=>(v:ℝ)^(j+1) • (stages (j+1)).chartRead i z)
      (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*∑b,bill b)) := by
  classical
  intro o stages prev A ampFee bill lawMass sheetMass weights gauss observer
  have trans:1≤A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
    site.window (fun l=>(site.closed l).isCompact) site.inside (J+1)).choose_spec.1
  have T:0≤materialTensorPullbackPrice J A:=by
    have np:0≤A:=zero_le_one.trans trans
    dsimp only [materialTensorPullbackPrice]
    positivity
  have cost (b:Fin(j+1)):0≤bill b:=mul_nonneg T
    (mul_nonneg (by have m:0≤mass:=zero_le_one.trans mpos; have d:=nn b; positivity)
      (nativeMaterialCoefficientPrice_nonneg _ _ _ _ _ _ _ _ _ mpos positive))
  have stress:(E₀.equation R observer).stress=tensor:=(R observer.val).tensor_eq
  have read:‖integerFeedbackStressRead tensor‖=‖integerFeedbackStressRead (E₀.equation R observer).stress‖:=
    congrArg (fun t:S≃ₗ[ℝ]SymmetricSquare Model=>‖integerFeedbackStressRead t‖) stress.symm
  rw [read]
  apply E₀.feedback_from_observed_rows R order j C observer w v bumps J bill cost
  intro b i z hz live p hp
  let Hᵢ:=stages (prev b)
  let k:=b.val+1
  have deg:k≤j+1:=b.isLt
  have sum:prev b+k=j+1:=Nat.sub_add_cancel deg
  have fees (a:Fin (R i.val).packet.count):WeightedJetBound (J+k) v (o i)
      (Hᵢ.densityRead R E₀ order (prev b) C i a) (density b/(v:ℝ)^(prev b)):=
    unscale_material_source (E₀.equation R i).openDomain _ (Hᵢ.densityRead_spec R E₀ order (prev b) C i a).1.contDiffOn
      v _ _ (weights b i a)
  have gaussian:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint:=by
    intro K fits a size co same l
    have r:=gauss i K fits a size co same l
    exact ⟨r.1,fun m hm=>r.2 m (hm.trans (Nat.add_le_add_left deg J))⟩
  have native:=Hᵢ.normalized_native_tensor R E₀ order (prev b) k C i count (counts i) (cut i)
    rate value positive (damping i) J w v within one bumps siteSmall mass (density b) joint mpos (nn b)
    (lawMass i) (sheetMass i) fees gaussian
  rw [sum] at native
  have obs:z∈CenteredGaussianMenu.sourceInterior site (owner observer.val):=
    (R observer.val).source (subset_closure hz)
  have result:=Hᵢ.active_pullback_price R E₀ order (prev b) k C i (owner observer.val) w v bumps
    siteSmall one ((v:ℝ)^(j+1)) J _ native z obs live
  exact result.2 p hp z (mem_singleton z)


/-- The signed density responds linearly to the actual target. Normalizing
a positive history degree therefore normalizes both its price and the
previous target by the same observation length. -/
theorem ReachedGaussianTarget.normalized_sheet_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (slow targetFee:ℝ) (oneSlow:1≤slow)
    (value:∀z∈(E₀.equation R i).domain,‖(R i.val).packet.templateRaw slots z‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw slots z a
      ∃k,γ≤inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v (E₀.equation R i).domain ((R i.val).packet.templateRaw slots) slow)
    (targetPrice:WeightedJetBound J v (E₀.equation R i).domain (fun z=>(v:ℝ)^j • H₁.chartRead i z) targetFee) :
    let O:=(E₀.equation R i).domain
    let coefficient:=2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v O
      (fun z=>(v:ℝ)^j • H₁.densityRead R E₀ order j C i a z)
      (coefficient*max ‖C‖ targetFee) := by
  intro O coefficient a
  let gain:=(v:ℝ)^j
  let lead:=if j=0 then C else 0
  have gp:0<gain:=pow_pos v.property _
  have gs:gain≤1:=pow_le_one₀ v.property.le one
  have non:0≤coefficient:=by
    have nonFee:0≤materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J:=
      Finset.sum_nonneg (fun k _=>(exists_material_sheet_jet_fee _ _ k _ _ positive J).choose_spec.1.le)
    have nonSlow:=zero_le_one.trans oneSlow
    dsimp only [coefficient]
    positivity
  have target:=unscale_material_source (E₀.equation R i).openDomain _ (H₁.smooth i).contDiffOn v j targetFee targetPrice
  have orig:=H₁.densityRead_paid R E₀ order j C i slots maxCount hm M₀ γ positive J v O
    Subset.rfl slow (targetFee/gain) oneSlow value margin rawPrice target a
  have scaled:=weighted_jet_fixed_scalar (H₁.densityRead R E₀ order j C i a)
    (E₀.equation R i).openDomain (H₁.densityRead_spec R E₀ order j C i a).1.contDiffOn Subset.rfl
    v J orig gain
  have left:‖lead‖≤‖C‖:=by by_cases he:j=0 <;> simp [lead,he]
  have bound:gain*max ‖lead‖ (targetFee/gain)≤max ‖C‖ targetFee:=by
    rw [mul_max_of_nonneg _ _ gp.le,show gain*(targetFee/gain)=targetFee by field_simp [gp.ne']]
    apply max_le _ (le_max_right _ _)
    exact ((mul_le_of_le_one_left (norm_nonneg _) gs).trans left).trans (le_max_left _ _)
  have fee:|gain|*(coefficient*max ‖lead‖ (targetFee/gain))≤coefficient*max ‖C‖ targetFee:=by
    rw [abs_of_pos gp,mul_left_comm]
    exact mul_le_mul_of_nonneg_left bound non
  exact ⟨scaled.1.trans fee,fun l hl z hz=>(scaled.2 l hl z hz).trans fee⟩

/-- Numerical budget for the one actual solved sequence. The two
degree-dependent inputs are the first selected sheet price and the
transported coefficient of unit density. They are independent of the
reached widths and of the number of physical centers. -/
def materialFeedbackPrice (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth:ℕ) : ℕ→ℝ :=
  fun k=>Nat.strongRecOn k (fun index prior=>
    match index with
    | 0=>initial
    | j+1=>reader*∑b:Fin(j+1),
      let l:=(j+1)-(b.val+1)
      let paid:=prior l (by dsimp only [l]; have h:=b.isLt; omega)
      slot (depth-(j+1)) (b.val+1)*(1+mass*(sheet (depth-l)*max ‖C‖ paid)))

private theorem materialFeedbackPrice_zero (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth:ℕ) :
    materialFeedbackPrice initial mass reader sheet slot C depth 0=initial:=by
  rw [materialFeedbackPrice,Nat.strongRecOn_eq] <;> rfl

private theorem materialFeedbackPrice_succ (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth j:ℕ) :
    let price:=materialFeedbackPrice initial mass reader sheet slot C depth
    price (j+1)=reader*∑b:Fin(j+1),
      let l:=(j+1)-(b.val+1)
      slot (depth-(j+1)) (b.val+1)*(1+mass*(sheet (depth-l)*max ‖C‖ (price l))) := by
  intro price
  rw [show price (j+1)=materialFeedbackPrice initial mass reader sheet slot C depth (j+1) from rfl,
    materialFeedbackPrice,Nat.strongRecOn_eq] <;> rfl


/-- The finite source prices for all solved global targets and all their
actual signed sheet intensities. The derivative order drops by exactly
the consumed width degree. No price here depends on a reached point,
a stem, a choice of active subset, an observation length or a mesh. -/
theorem ReachedGaussianPartition.paid_shared_source_jets (order depth:ℕ) (C initial:ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let stages:=E₀.sharedTargets R order C
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee C depth
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice depth v K joint) →
    (∀i,WeightedJetBound depth v (O i) ((stages 0).chartRead i) initial) →
    ∀k≤depth,∀i:↥E₀.labels,
      WeightedJetBound (depth-k) v (O i) (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k) ∧
      ∀a,WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).densityRead R E₀ order k C i a z)
        (sheet (depth-k)*max ‖C‖ (price k)) := by
  classical
  intro O stages A ampFee sheet tensorFee reader price angular masses full hull ordinary gaussian initialJet
  have size (i:↥E₀.labels):(R i.val).packet.count≤count:=by
    have eq:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number i)
  have sNon (k:ℕ):0≤sheet k:=by
    have fee:0≤materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k:=
      Finset.sum_nonneg (fun b _=>(exists_material_sheet_jet_fee _ _ b _ _ hγ k).choose_spec.1.le)
    have sl:0≤slow:=zero_le_one.trans oneSlow
    dsimp only [sheet]
    positivity
  have getSheet (k:ℕ) (i:↥E₀.labels)
      (source:WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k)) :
      ∀a,WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).densityRead R E₀ order k C i a z)
        (sheet (depth-k)*max ‖C‖ (price k)):=by
    have raw:WeightedJetBound (depth-k) v (O i) ((R i.val).packet.templateRaw (slots i)) slow:=
      ⟨(ordinary i).1,fun l hl=>(ordinary i).2 l (hl.trans (Nat.sub_le _ _))⟩
    exact (stages k).normalized_sheet_price R E₀ order k C i (slots i) count (number i) M₀ γ hγ
      (depth-k) v one slow (price k) oneSlow (full i) (hull i) raw source
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro admissible i
    have source:WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k):=by
      cases k with
      | zero =>
        simpa only [Nat.sub_zero,pow_zero,one_smul,price,materialFeedbackPrice_zero] using initialJet i
      | succ j =>
        let J:=depth-(j+1)
        let prev:=fun b:Fin(j+1)=>(j+1)-(b.val+1)
        let dens:=fun b:Fin(j+1)=>sheet (depth-prev b)*max ‖C‖ (price (prev b))
        have dn (b:Fin(j+1)):0≤dens b:=
          mul_nonneg (sNon _) ((norm_nonneg _).trans (le_max_left _ _))
        have total:J+(j+1)=depth:=Nat.sub_add_cancel admissible
        have earlier (b:Fin(j+1)):prev b<j+1:=by dsimp only [prev]; have h:=b.isLt; omega
        have exactOrder (b:Fin(j+1)):J+(b.val+1)=depth-prev b:=by
          dsimp only [J,prev]
          have h:=b.isLt
          omega
        have lower (b:Fin(j+1)) (l:↥E₀.labels) (a:Fin (R l.val).packet.count):
            WeightedJetBound (J+(b.val+1)) v (O l)
              (fun z=>(v:ℝ)^(prev b) • (stages (prev b)).densityRead R E₀ order (prev b) C l a z) (dens b):=by
          rw [exactOrder]
          exact (ih (prev b) (earlier b) ((earlier b).le.trans admissible) l).2 a
        have g:∀(l:↥E₀.labels) K,K⊆(R l.val).packet.window →
            (R l.val).packet.JointCoefficientPrice (J+(j+1)) v K joint:=by
          simpa only [total] using gaussian
        have actual:=E₀.feedback_from_native_densities R order j J C w v within one bumps small count
          rate value mass joint positive mpos size cut damping dens dn angular masses lower g i
        have priceEq:price (j+1)=reader*∑b:Fin(j+1),tensorFee J (b.val+1)*(1+mass*dens b):=
          materialFeedbackPrice_succ initial mass reader sheet tensorFee C depth j
        rw [priceEq]
        let norm0:=‖integerFeedbackStressRead tensor‖
        let pack:ℝ:=physicalMaterialOverlap (n:=n) M L
        let tcost:=materialTensorPullbackPrice J (A J)
        let base:=fun b:Fin(j+1)=>nativeMaterialCoefficientPrice n count J (b.val+1) (ampFee J)
          mass joint rate value positive
        change WeightedJetBound J v (O i) _ (norm0*(pack*∑b:Fin(j+1),tcost*((1+mass*dens b)*base b))) at actual
        change WeightedJetBound J v (O i) _ ((norm0*pack)*∑b:Fin(j+1),(tcost*base b)*(1+mass*dens b))
        have eqn:(∑b:Fin(j+1),tcost*((1+mass*dens b)*base b))=∑b:Fin(j+1),(tcost*base b)*(1+mass*dens b):=
          Finset.sum_congr rfl (fun b _=>by ring)
        simpa only [eqn,mul_assoc] using actual
    exact ⟨source,getSheet k i source⟩

/-- The two columns of the early price are the actual tensor
and signed density. They depend on the fixed atlas and its original
compact geometry before centers, amplitudes and active labels are chosen. -/
def physicalSolvedSourcePrices {L₀:Type*} [Fintype L₀]
    (base:BufferedScalarAtlas L₀ n M) (geometry:MixedPriceGeometry base)
    (tensor₀:S≃ₗ[ℝ] SymmetricSquare Model) (depth count:ℕ)
    (initial mass joint rate value M₀ γ slow scalar:ℝ) (p:0<rate) (hg:0<γ) :
    ℕ→ℝ×ℝ :=
  let A:=fun k:ℕ=>(compact_material_native_transition_price base.chart base.smoothChart
    geometry.window (fun l=>(geometry.closed l).isCompact) geometry.inside (k+1)).choose
  let price:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hg k*slow^k)
  let row:=fun k b=>materialTensorPullbackPrice k (A k)*nativeMaterialCoefficientPrice n count k b
    (materialNativeAmplitudePrice base geometry (k+1)) mass joint rate value p
  let read:=‖integerFeedbackStressRead tensor₀‖*(physicalMaterialOverlap (n:=n) M L₀:ℝ)
  let fee:=materialFeedbackPrice initial mass read price row scalar depth
  fun k=>(fee k,price (depth-k)*max ‖scalar‖ (fee k))

/-- The two width tests needed by the original tensor estimate use
only the stage exponent, flight multiplier and fixed atlas radius. -/
def physicalObserverEntry (stage:ℕ) (b radius:ℝ) : ℝ :=
  min (fixedSourceThreshold (1+b) (blockExponent stage/1024) 1)
      (fixedSourceThreshold 2 (blockExponent stage/2048) radius)

theorem physicalObserverEntry_spec {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (b radius:ℝ) (bn:0≤b) (rp:0<radius) :
    0<physicalObserverEntry stage b radius ∧
    ∀h:ℝ,0<h → h≤1 → h≤physicalObserverEntry stage b radius →
    ∀ incoming e:ℝ,e=blockExponent stage/2048 → h^incoming≤1 →
      physicalFeedbackMargin stage<blockExponent stage/2-incoming-e →
    ((1+b)*h^(blockExponent stage/2-P.β-P.η))/128≤h^incoming*h^e ∧
      2*(h^incoming*h^e)≤radius := by
  have coarse:=blockExponent_pos stage
  have first:=fixedSourceThreshold_spec (by linarith:0≤1+b)
    (div_pos coarse (by norm_num:0<(1024:ℝ))) one_pos
  have second:=fixedSourceThreshold_spec (by norm_num:0≤(2:ℝ))
    (div_pos coarse (by norm_num:0<(2048:ℝ))) rp
  refine ⟨lt_min first.1 second.1,?_⟩
  intro h hp hs reached incoming e exp wi gap
  have cap₁:=first.2.2 h 1 hp (reached.trans (min_le_left _ _)) one_pos le_rfl 1 le_rfl (1+b)
    (by linarith) le_rfl
  have cap₂:=second.2.2 h 1 hp (reached.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl 2
    (by norm_num) le_rfl
  simp only [one_mul,mul_one,pow_one] at cap₁ cap₂
  have non:0≤2*(n:ℝ)*P.β:=mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) P.beta_pos.le
  have det:=P.determinant_loss
  unfold physicalFeedbackMargin at gap det
  have lower:incoming+e+blockExponent stage/1024≤blockExponent stage/2-P.β-P.η:=
    by linarith only [gap,det,non,P.fine_width,coarse]
  have shrink:=Real.rpow_le_rpow_of_exponent_ge hp hs lower
  rw [Real.rpow_add hp,Real.rpow_add hp] at shrink
  have base:0≤h^incoming*h^e:=mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  have pay:(1+b)*h^(blockExponent stage/2-P.β-P.η)≤h^incoming*h^e:=by
    calc
      _≤(1+b)*(h^incoming*h^e*h^(blockExponent stage/1024)):=mul_le_mul_of_nonneg_left shrink (by linarith)
      _=(h^incoming*h^e)*(h^(blockExponent stage/1024)*(1+b)):=by ring
      _≤(h^incoming*h^e)*1:=mul_le_mul_of_nonneg_left cap₁ base
      _=_:=mul_one _
  refine ⟨by linarith only [pay,base],?_⟩
  have bounded:h^incoming*h^e≤h^e:=mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) wi
  exact (mul_le_mul_of_nonneg_left bounded (by norm_num:0≤(2:ℝ))).trans (by
    rw [exp,mul_comm]; exact cap₂)

/-- The common upper bound for every prefix of the signed density polynomial.
The coefficient of order zero is paid separately by the original mean table. -/
def physicalSharedTailPrice (J:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  1+∑p:Fin(J+1),∑s:Fin p.val,|(fee (s.val+1)).2|

theorem physicalSharedTailPrice_prefix (J:ℕ) (fee:ℕ→ℝ×ℝ) {p:ℕ} (hp:p≤J) :
    1+∑s:Fin p,|(fee (s.val+1)).2|≤physicalSharedTailPrice J fee := by
  let index:Fin(J+1):=⟨p,Nat.lt_succ_of_le hp⟩
  let tails:=fun j:Fin(J+1)=>∑s:Fin j.val,|(fee (s.val+1)).2|
  have nonneg (j:Fin(J+1)):0≤tails j:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  exact add_le_add_left (Finset.single_le_sum (s:=Finset.univ) (f:=tails)
    (fun j _=>nonneg j) (Finset.mem_univ index)) 1

/-- A single amplitude cap for the physical observer and both bandwidths
of every density polynomial of order at most `J`. -/
def physicalSharedDensityEntry {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (fee:ℕ→ℝ×ℝ) (J:ℕ) : ℝ :=
  min (physicalObserverEntry stage flight radius)
    (fixedSourceThreshold (128*physicalSharedTailPrice J fee) (P.β+P.η) (min 1 ((1:ℝ)/2)))

theorem physicalSharedDensityEntry_spec {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (fee:ℕ→ℝ×ℝ) (J:ℕ) (hf:0≤flight) (hr:0<radius) :
    0<physicalSharedDensityEntry P flight radius fee J ∧
    ∀h:ℝ,0<h→h≤physicalSharedDensityEntry P flight radius fee J →
      h≤physicalObserverEntry stage flight radius ∧
      128*physicalSharedTailPrice J fee*h^(P.β+P.η)≤1/2 := by
  have one:1≤physicalSharedTailPrice J fee:=by
    simpa using physicalSharedTailPrice_prefix J fee (p:=0) (Nat.zero_le _)
  have cap:0≤128*physicalSharedTailPrice J fee:=mul_nonneg (by norm_num) (zero_le_one.trans one)
  have paid:=fixedSourceThreshold_spec cap (add_pos P.beta_pos P.eta_pos)
    (lt_min one_pos (by norm_num:0<(1:ℝ)/2))
  refine ⟨lt_min (physicalObserverEntry_spec P flight radius hf hr).1 paid.1,?_⟩
  intro h hp he
  have spent:=paid.2.2 h 1 hp (he.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128*physicalSharedTailPrice J fee) cap le_rfl
  refine ⟨he.trans (min_le_left _ _),?_⟩
  have estimate:h^(P.β+P.η)*(128*physicalSharedTailPrice J fee)≤min 1 ((1:ℝ)/2):=by
    simpa only [one_mul,mul_one,pow_one] using spent
  rw [mul_comm (128*physicalSharedTailPrice J fee)]
  exact estimate.trans (min_le_right _ _)

open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09 in
/-- The smoothing kernel is fixed by the published grade of this stage.
Its tensor price therefore precedes the choice of an installed block. -/
def physicalDemandJetFee {I:Type*} [Fintype I] (base:BufferedScalarAtlas I n M) (stage J:ℕ) : ℝ :=
  (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ) base
    (Checks.outputGrade (blockExponent stage)) J).choose

open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09 in
theorem physicalDemandJetFee_at_entry {I:Type*} [Fintype I] (base:BufferedScalarAtlas I n M)
    (win:MixedPriceGeometry base) (center:I→Model) (s:{z:ℝ//0<z}) (small:(s:ℝ)≤1)
    (family:ℕ→TransferBlock) (metric₀:Reference.Draft.Metric n M) (F:M→CriticalEmbedding.E (criticalDim n))
    (regular:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (μ:ℝ) (μpos:0<μ) (μsmall:μ≤1) (stage J:ℕ) (P:PhysicalFeedbackParameters n stage)
    (flight:ℝ) (flightNN:0≤flight) (fee:ℕ→ℝ×ℝ) (state:PhysicalIterationState (n:=n) (M:=M))
    (phase:I→(ℕ⊕ℕ)→Model→ℝ) (wave:I→(ℕ⊕ℕ)→ℝ)
    (standard:PhysicalIterationStandard base center s small family metric₀ F ((s:ℝ)*μ) stage state)
    (grade:(family stage).grade=Checks.outputGrade (blockExponent stage))
    (exp:(family stage).ε=blockExponent stage/2048)
    (entry:state.amplitude≤physicalSharedDensityEntry P flight base.radius fee J)
    (v:{t:ℝ//0<t})
    (length:(v:ℝ)=(1+flight)*state.amplitude^(blockExponent stage/2-P.β-P.η)/128) :
    let site:=physicalMixedSite base win center s small (family stage) metric₀ F regular
      μ μpos μsmall stage P.β P.beta_pos.le P.fine_width state phase wave
    ∀i,ForcingJet J v (site.chart i).target (site.obs i)
      (chartTensorField (site.chart i) site.demand.val) (physicalDemandJetFee base stage J) := by
  intro site
  have paid:=(physicalSharedDensityEntry_spec P flight base.radius fee J flightNN base.radius_pos).2
    state.amplitude state.positive entry
  have width:=(physicalObserverEntry_spec P flight base.radius flightNN base.radius_pos).2
    state.amplitude state.positive state.small.le paid.1 state.incomingExponent
    (family stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have law:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
    base (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
  exact law win center s small (family stage) grade metric₀ F regular μ μpos μsmall stage
    P.β P.beta_pos.le P.fine_width state phase wave standard.1 width.2 v (length.trans_le width.1)

/-- The initial reader is the fixed stress-coordinate read of the
actual physical demand on every original selected room. -/
theorem ReachedGaussianPartition.initial_from_physical_demand (order J:ℕ) (C:ℝ)
    (v:{s:ℝ//0<s}) (fee:ℝ)
    (observed:∀i:↥E₀.labels,(E₀.equation R i).domain⊆site.obs (owner i.val))
    (tensorPaid:∀o:L,ForcingJet J v (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) fee) :
    ∀i:↥E₀.labels,WeightedJetBound J v (E₀.equation R i).domain
      ((E₀.sharedTargets R order C 0).chartRead i) (‖integerFeedbackStressRead tensor‖*fee) := by
  intro i
  let O:=(E₀.equation R i).domain
  let read:=integerFeedbackStressRead tensor
  let e:=site.chart (owner i.val)
  let T:=chartTensorField e site.demand.val
  have seen:=tensorPaid (owner i.val)
  have wj:WeightedJetBound J v O T fee:=
    ⟨seen.budget.2.1,fun l hl z hz=>seen.budget.2.2 l hl z (observed i hz)⟩
  have full:=weighted_jet_linear_image read T e.open_target seen.smooth
    (E₀.equation R i).inside v J le_rfl wj
  refine ⟨full.1,?_⟩
  intro l hl z hz
  have same:(E₀.sharedTargets R order C 0).chartRead i=ᶠ[𝓝 z] (read ∘ T):=by
    filter_upwards [(E₀.equation R i).openDomain.mem_nhds hz] with x hx
    rw [(E₀.sharedTargets R order C 0).same i hx,E₀.sharedTargets_zero R order C,
      (E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead]
    change integerFeedbackStressRead (R i.val).normal.stress (T x)=read (T x)
    rw [(R i.val).tensor_eq]
  rw [(same.iteratedFDeriv ℝ l).eq_of_nhds]
  exact full.2 l hl z hz


/-- Both physical bands fit the same prior observation length. The
coarser band costs the factor 128 h^(β+η), with the same early flight
constant and the same spatial bumps as the finer band. -/
theorem physical_band_density_ratio_of_width_le {stage:ℕ} (P:PhysicalFeedbackParameters n stage) (b:ℝ)
    (bnn:0≤b) (h₀:ℝ) (positive:0<h₀) (small:h₀≤1)
    (v:{s:ℝ//0<s}) (width:((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128≤(v:ℝ))
    {x d:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (dd:d≤Real.sqrt (h₀^x)) :
    d/(v:ℝ)≤128*h₀^(P.β+P.η) := by
  have e:blockExponent stage≤x:=by rcases band with h|h <;> rw [h] <;> linarith only [P.beta_pos]
  have dcoarse:d≤h₀^(blockExponent stage/2):=by
    have eqn:Real.sqrt (h₀^x)=h₀^(x/2):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul positive.le]
      congr 1
      ring
    rw [eqn] at dd
    exact dd.trans (Real.rpow_le_rpow_of_exponent_ge positive small (by linarith only [e]))
  apply (div_le_iff₀ v.property).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left width (by positivity))
  rw [show 128*h₀^(P.β+P.η)*(((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)=
      (1+b)*(h₀^(P.β+P.η)*h₀^(blockExponent stage/2-P.β-P.η)) by ring,
    ←Real.rpow_add positive,show P.β+P.η+(blockExponent stage/2-P.β-P.η)=blockExponent stage/2 by ring]
  exact dcoarse.trans (le_mul_of_one_le_left (Real.rpow_nonneg positive.le _) (by linarith))

theorem physical_band_density_ratio {stage:ℕ} (P:PhysicalFeedbackParameters n stage) (b:ℝ)
    (bnn:0≤b) (h₀:ℝ) (positive:0<h₀) (small:h₀≤1)
    (v:{s:ℝ//0<s}) (width:(v:ℝ)=((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)
    {x d:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (dd:d≤Real.sqrt (h₀^x)) :
    d/(v:ℝ)≤128*h₀^(P.β+P.η) := by
  exact physical_band_density_ratio_of_width_le P b bnn h₀ positive small v width.ge band dd

/-- Spend the original, fixed amplitude threshold on the solved
positive grades. The zeroth density is read from the very same table
and both band sums retain that same scalar, tuple and ground chart. -/
theorem ReachedGaussianPartition.fixed_positive_density_on_larger_scale (order p stage:ℕ) (C floor:ℝ)
    (fp:0<floor) (P:PhysicalFeedbackParameters n stage) (b:ℝ) (bnn:0≤b)
    (v:{s:ℝ//0<s}) (h₀:ℝ) (hp:0<h₀)
    (length:((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128≤(v:ℝ))
    (degree:Fin p→ℕ) (price:Fin p→ℝ) (tail:ℝ)
    (enough:1+∑s:Fin p,|price s|≤tail) :
    let G:=E₀.gaussian R order
    let H:=E₀.sharedTargets R order C
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    (∀i a (z:(E₀.equation R i).domain),floor≤(H 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀(s:Fin p)(i:↥E₀.labels) a,WeightedJetBound (degree s) v (O i)
      (fun z=>(v:ℝ)^(s.val+1) • (H (s.val+1)).densityRead R E₀ order (s.val+1) C i a z) (price s)) →
    h₀≤fixedSourceThreshold (128*tail) (P.β+P.η) (min 1 (floor/2)) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
      floor/2≤∑k:Fin (p+1),d^k.val*(H k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro G H O first rows entry x band d hd i a z
  have tailOne:1≤tail:=(le_add_of_nonneg_right (Finset.sum_nonneg (fun s _=>abs_nonneg (price s)))).trans enough
  have tnn:0≤tail:=zero_le_one.trans tailOne
  have exponent:0<P.β+P.η:=add_pos P.beta_pos P.eta_pos
  have cap:0≤128*tail:=by positivity
  have pre:=fixedSourceThreshold_spec cap exponent (lt_min one_pos (half_pos fp))
  have hs:h₀≤1:=entry.trans pre.2.1.le
  have cash:h₀^(P.β+P.η)*(128*tail)≤min 1 (floor/2):=by
    simpa only [one_mul,mul_one,pow_one] using pre.2.2 h₀ 1 hp entry one_pos le_rfl 1 le_rfl
      (128*tail) cap le_rfl
  let ratio:=d/(v:ℝ)
  have nonneg:0≤ratio:=div_nonneg hd.1 v.property.le
  have cost:ratio*tail≤min 1 (floor/2):=by
    have pr:=physical_band_density_ratio_of_width_le P b bnn h₀ hp hs v length band hd.2
    exact (mul_le_mul_of_nonneg_right pr tnn).trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using cash)
  have one:ratio≤1:=(le_mul_of_one_le_right nonneg tailOne).trans (cost.trans (min_le_left _ _))
  let q:=fun k:ℕ=>(H k).intensities R E₀ k C i z ((G i).labels z a).1 ((G i).labels z a).2
  have bound (s:Fin p):|d^(s.val+1)*q (s.val+1)|≤ratio*|price s|:=by
    have val:=((H (s.val+1)).densityRead_spec R E₀ order (s.val+1) C i a).2 z
    have norm:(v:ℝ)^(s.val+1)*|q (s.val+1)|≤price s:=by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
        abs_mul,abs_of_nonneg (pow_nonneg v.property.le _),val,q] using
        (rows s i a).2 0 (Nat.zero_le _) z.val z.property
    have pow:ratio^(s.val+1)≤ratio:=by
      rw [pow_succ]
      exact mul_le_of_le_one_left nonneg (pow_le_one₀ nonneg one)
    calc
      |d^(s.val+1)*q (s.val+1)|=ratio^(s.val+1)*((v:ℝ)^(s.val+1)*|q (s.val+1)|):=by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hd.1 _)]
        dsimp only [ratio]
        rw [div_pow]
        field_simp [pow_ne_zero _ v.property.ne']
      _≤ratio*|price s|:=mul_le_mul pow (norm.trans (le_abs_self _)) (by positivity) nonneg
  have total:|∑s:Fin p,d^(s.val+1)*q (s.val+1)|≤floor/2:=by
    rw [←Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    calc
      _≤∑s:Fin p,ratio*|price s|:=Finset.sum_le_sum (fun s _=>by simpa only [Real.norm_eq_abs] using bound s)
      _=ratio*(∑s:Fin p,|price s|):=(Finset.mul_sum ..).symm
      _≤ratio*tail:=mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans enough) nonneg
      _≤floor/2:=cost.trans (min_le_right _ _)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  change floor/2≤q 0+∑s:Fin p,d^(s.val+1)*q (s.val+1)
  linarith only [(abs_le.mp total).1,show floor≤q 0 from first i a z]


theorem ReachedGaussianPartition.fixed_positive_density_from_paid_jets (order p stage:ℕ) (C floor:ℝ)
    (fp:0<floor) (P:PhysicalFeedbackParameters n stage) (b:ℝ) (bnn:0≤b)
    (v:{s:ℝ//0<s}) (h₀:ℝ) (hp:0<h₀)
    (length:(v:ℝ)=((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)
    (degree:Fin p→ℕ) (price:Fin p→ℝ) (tail:ℝ)
    (enough:1+∑s:Fin p,|price s|≤tail) :
    let G:=E₀.gaussian R order
    let H:=E₀.sharedTargets R order C
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    (∀i a (z:(E₀.equation R i).domain),floor≤(H 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀(s:Fin p)(i:↥E₀.labels) a,WeightedJetBound (degree s) v (O i)
      (fun z=>(v:ℝ)^(s.val+1) • (H (s.val+1)).densityRead R E₀ order (s.val+1) C i a z) (price s)) →
    h₀≤fixedSourceThreshold (128*tail) (P.β+P.η) (min 1 (floor/2)) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
      floor/2≤∑k:Fin (p+1),d^k.val*(H k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact E₀.fixed_positive_density_on_larger_scale R order p stage C floor fp P b bnn v h₀ hp
    length.ge degree price tail enough

/-- Use the purchased room data on the first installed state at its prescribed
amplitude. The physical target, its selected density and its positive constant
term are taken from the same table in each room. -/
theorem ReachedGaussianPartition.shared_density_on_larger_scale (order stage J:ℕ)
    (P:PhysicalFeedbackParameters n stage) (flight:ℝ) (hf:0≤flight)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (one:(w:ℝ)≤1) (siteSmall:(site.scale:ℝ)≤1)
    (amplitude:ℝ) (hp:0<amplitude) (length:(1+flight)*amplitude^(blockExponent stage/2-P.β-P.η)/128≤(w:ℝ))
    (count:ℕ) (rate value mass joint bound γ slow scalar:ℝ)
    (ratePos:0<rate) (massOne:1≤mass) (marginPos:0<γ) (slowOne:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (size:∀i,m₀ i≤count) (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (angular:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass)
    (density:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass)
    (nativeWidth:{t:ℝ//0<t}) (unit:ℝ)
    (mtj:∀i:↥E₀.labels,(R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      J nativeWidth scalar unit (keepFloor:=true)) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let tensorPrice:=physicalDemandJetFee site.atlas stage J
    let fee:=physicalSolvedSourcePrices site.atlas ⟨site.window,site.closed,site.inside⟩ tensor
      J count (‖integerFeedbackStressRead tensor‖*tensorPrice) mass joint rate value bound
      (γ/2) slow scalar ratePos (half_pos marginPos)
    (∀i:↥E₀.labels,O i⊆site.obs (owner i.val)) →
    (∀i:↥E₀.labels,∀z∈O i,‖(R i.val).packet.templateRaw (slots i) z‖≤bound) →
    (∀i:↥E₀.labels,∀z∈O i,∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) →
    (∀i:↥E₀.labels,WeightedJetBound J w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) Z,Z⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice J w Z joint) →
    (∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice) →
    amplitude≤physicalSharedDensityEntry P flight site.atlas.radius fee J →
    let target:=E₀.sharedTargets R order scalar
    let G:=E₀.gaussian R order
    (∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
      (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
    ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
      ∀d∈Icc (0:ℝ) (Real.sqrt (amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
        (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
          ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro O tensorPrice fee observed normed margin raw gaussian source entry target G
  have first:=E₀.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have paid:=E₀.paid_shared_source_jets R order J scalar (‖integerFeedbackStressRead tensor‖*tensorPrice)
    w w le_rfl one bumps siteSmall count rate value mass joint bound (γ/2) slow ratePos massOne
    (half_pos marginPos) slowOne m₀ slots size cut damping angular density normed margin raw gaussian first
  refine ⟨paid,?_⟩
  intro p hpJ
  have floorOne (i:↥E₀.labels) a (z:(E₀.equation R i).domain):
      1≤(target 0).intensities R E₀ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2:=by
    let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
    have primitive:=(R i.val).divided_material_price_with_floor part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (slots i) order J nativeWidth scalar unit (mtj i)
    let N:=E₀.equation R i
    let A:=E₀.cover R i
    change 1≤(A z).selected 0 scalar (N.readGlobalMeanTensor (target 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E₀.fixed_positive_density_on_larger_scale R order p stage scalar 1 one_pos P flight hf w amplitude hp
    length (fun s=>J-(s.val+1)) (fun s=>(fee (s.val+1)).2) (physicalSharedTailPrice J fee)
    (physicalSharedTailPrice_prefix J fee hpJ) floorOne
    (fun s i a=>(paid _ ((Nat.succ_le_of_lt s.isLt).trans hpJ) i).2 a)
    (entry.trans (min_le_right _ _))

theorem ReachedGaussianPartition.shared_density_at_prepaid_entry (order stage J:ℕ)
    (P:PhysicalFeedbackParameters n stage) (flight:ℝ) (hf:0≤flight)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (one:(w:ℝ)≤1) (siteSmall:(site.scale:ℝ)≤1)
    (amplitude:ℝ) (hp:0<amplitude) (length:(w:ℝ)=(1+flight)*amplitude^(blockExponent stage/2-P.β-P.η)/128)
    (count:ℕ) (rate value mass joint bound γ slow scalar:ℝ)
    (ratePos:0<rate) (massOne:1≤mass) (marginPos:0<γ) (slowOne:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (size:∀i,m₀ i≤count) (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (angular:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass)
    (density:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass)
    (nativeWidth:{t:ℝ//0<t}) (unit:ℝ)
    (mtj:∀i:↥E₀.labels,(R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      J nativeWidth scalar unit (keepFloor:=true)) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let tensorPrice:=physicalDemandJetFee site.atlas stage J
    let fee:=physicalSolvedSourcePrices site.atlas ⟨site.window,site.closed,site.inside⟩ tensor
      J count (‖integerFeedbackStressRead tensor‖*tensorPrice) mass joint rate value bound
      (γ/2) slow scalar ratePos (half_pos marginPos)
    (∀i:↥E₀.labels,O i⊆site.obs (owner i.val)) →
    (∀i:↥E₀.labels,∀z∈O i,‖(R i.val).packet.templateRaw (slots i) z‖≤bound) →
    (∀i:↥E₀.labels,∀z∈O i,∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) →
    (∀i:↥E₀.labels,WeightedJetBound J w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) Z,Z⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice J w Z joint) →
    (∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice) →
    amplitude≤physicalSharedDensityEntry P flight site.atlas.radius fee J →
    let target:=E₀.sharedTargets R order scalar
    let G:=E₀.gaussian R order
    (∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
      (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
    ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
      ∀d∈Icc (0:ℝ) (Real.sqrt (amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
        (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
          ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact E₀.shared_density_on_larger_scale R order stage J P flight hf w bumps one siteSmall
    amplitude hp length.ge count rate value mass joint bound γ slow scalar ratePos massOne
    marginPos slowOne m₀ slots size cut damping angular density nativeWidth unit mtj

/-- Price of the joint width and space jets of the actual Taylor
intensity. The coefficient of degree k uses its purchased order J-k. -/
def physicalDensityPolynomialFee (p N:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  ∑ k:Fin (p+1),((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|

private theorem paid_half_density_sqrt (N:ℕ) (R:ℝ) :
    ∃ B>0,∀ x∈Icc (1/2:ℝ) R,∀ k≤N,‖iteratedFDeriv ℝ k Real.sqrt x‖≤B := by
  have smooth:ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)):=fun x hx=>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  obtain ⟨B,hB,pay⟩:=compactChartFiniteOrders N (fun _:Unit=>Real.sqrt)
    (fun _=>Icc (1/2:ℝ) R) (fun _=>Ioi (0:ℝ)) (fun _=>isCompact_Icc)
    (fun _=>isOpen_Ioi) (fun _ _ hx=>lt_of_lt_of_le (by norm_num) hx.1)
    (fun _=>smooth.of_le (by simp))
  exact ⟨B,hB,fun x hx k hk=>pay () k hk x hx⟩

def physicalDensitySqrtFee (p N:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  let R:=physicalDensityPolynomialFee p N fee
  (N.factorial:ℝ)*(paid_half_density_sqrt N R).choose*(1+((N:ℝ)+1)*R)^N

/-- The normalized width has unit first derivative at the spatial
scale, and every derivative of order at least two vanishes. -/
private theorem normalized_material_width_jets (w:{x:ℝ//0<x}) (K:Set (ℝ×Model))
    (fit:∀u∈K,|u.1|≤(w:ℝ)) (N:ℕ) :
    WeightedJetBound N w K (fun u:ℝ×Model=>u.1/(w:ℝ)) 1 := by
  let P:ℝ×Model→L[ℝ]ℝ:=(w:ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ Model
  have equal:(fun u:ℝ×Model=>u.1/(w:ℝ))=P:=by
    funext u
    simp [P,div_eq_mul_inv,mul_comm]
  have size:‖P‖≤(w:ℝ)⁻¹:=ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr w.property.le)
    (fun u=>by
      change ‖(w:ℝ)⁻¹ • u.1‖≤_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w.property)]
      exact mul_le_mul_of_nonneg_left (le_max_left ‖u.1‖ ‖u.2‖) (inv_nonneg.mpr w.property.le))
  rw [equal]
  refine ⟨zero_le_one,?_⟩
  intro k _ u hu
  rcases k with _|k
  · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,←equal]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos w.property]
    exact (div_le_one w.property).mpr (fit u hu)
  rcases k with _|k
  · rw [pow_one,norm_iteratedFDeriv_one,P.fderiv]
    simpa only [mul_inv_cancel₀ w.property.ne'] using mul_le_mul_of_nonneg_left size w.property.le
  · have derivative:fderiv ℝ (P:ℝ×Model→ℝ)=(fun _=>P):=funext fun x=>P.fderiv
    rw [←norm_iteratedFDeriv_fderiv,derivative,iteratedFDeriv_succ_const,norm_zero,mul_zero]
    exact zero_le_one

private theorem normalized_width_power_jets (w:{x:ℝ//0<x}) (K:Set (ℝ×Model))
    (fit:∀u∈K,|u.1|≤(w:ℝ)) (N k:ℕ) :
    WeightedJetBound N w K (fun u:ℝ×Model=>(u.1/(w:ℝ))^k) (((2:ℝ)^N)^k) := by
  have smooth:ContDiff ℝ ∞ (fun u:ℝ×Model=>u.1/(w:ℝ)):=contDiff_fst.div_const _
  induction k with
  | zero => simpa using weighted_jet_constant (1:ℝ) K w N
  | succ k ih =>
    have product:=weighted_jet_scalar_product (fun u:ℝ×Model=>u.1/(w:ℝ))
      (fun u:ℝ×Model=>(u.1/(w:ℝ))^k) isOpen_univ smooth.contDiffOn (smooth.pow k).contDiffOn
      (subset_univ K) w N (normalized_material_width_jets w K fit N) ih
    simpa only [smul_eq_mul,pow_succ,mul_one,mul_comm] using product

/-- Uniform joint width and space prices of the positive square root
on the two actual bands. The price depends on the paid finite source
fees and their orders only. It requires no width derivatives of an
independent density extension. -/
theorem ReachedGaussianPartition.actualStrength_sqrt_jet (order p N J:ℕ) (orderFit:N+p≤J)
    (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (w:{x:ℝ//0<x}) (fee:ℕ→ℝ×ℝ) (Iset:Set ℝ)
    (fit:∀d∈Iset,|d|≤(w:ℝ))
    (source:∀k≤p,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z) (fee k).2)
    (floor:∀d∈Iset,∀z:(E₀.equation R i).domain,
      (1/2:ℝ)≤E₀.actualStrength R order p C i a d z.val) :
    let O:=(E₀.equation R i).domain
    let K:=Iset ×ˢ O
    let rho:=fun u:ℝ×Model=>E₀.actualStrength R order p C i a u.1 u.2
    ContDiff ℝ ∞ rho ∧ (∀x∈K,ContDiffAt ℝ ∞ (Real.sqrt ∘ rho) x) ∧
    WeightedJetBound N w K rho (physicalDensityPolynomialFee p N fee) ∧
    WeightedJetBound N w K (Real.sqrt ∘ rho) (physicalDensitySqrtFee p N fee) := by
  classical
  intro O K rho
  let f:=fun (k:Fin (p+1))=>(E₀.sharedTargets R order C k.val).densityRead R E₀ order k.val C i a
  let proj:=ContinuousLinearMap.snd ℝ ℝ Model
  let term:=fun (k:Fin (p+1)) (u:ℝ×Model)=>(u.1/(w:ℝ))^k.val*((w:ℝ)^k.val*f k u.2)
  have reg (k:Fin (p+1)):ContDiff ℝ ∞ (f k):=
    ((E₀.sharedTargets R order C k.val).densityRead_spec R E₀ order k.val C i a).1
  have smoothTerm (k:Fin (p+1)):ContDiff ℝ ∞ (term k):=
    ((contDiff_fst.div_const _).pow k.val).mul (contDiff_const.mul ((reg k).comp contDiff_snd))
  have eqn:rho=fun u=>∑k:Fin(p+1),term k u:=by
    funext u
    apply Finset.sum_congr rfl
    intro k _
    change u.1^k.val*f k u.2=(u.1/(w:ℝ))^k.val*((w:ℝ)^k.val*f k u.2)
    rw [div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]
  have regRho:ContDiff ℝ ∞ rho:=by
    rw [eqn]
    exact ContDiff.sum (s:=Finset.univ) (fun k _=>smoothTerm k)
  have pnorm:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u=>by simpa only [one_mul] using le_max_right ‖u.1‖ ‖u.2‖)
  have paid (k:Fin (p+1)):
      WeightedJetBound N w K (term k) (((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|) := by
    have hk:k.val≤p:=Nat.le_of_lt_succ k.isLt
    have orig:=source k.val hk
    have truncated:WeightedJetBound N w O (fun z=>(w:ℝ)^k.val • f k z) (fee k.val).2:=
      ⟨orig.1,fun l hl z hz=>orig.2 l (by omega) z hz⟩
    have projected:=weighted_jet_precompose_contraction proj pnorm (fun z=>(w:ℝ)^k.val • f k z)
      (Ω:=univ) (B:=O) (K:=K) isOpen_univ (((reg k).const_smul _).contDiffOn)
      (subset_univ _) (fun _ hu=>hu.2) w N truncated
    have factor:=normalized_width_power_jets w K (fun u hu=>fit _ hu.1) N k.val
    have price:=weighted_jet_scalar_product (fun u:ℝ×Model=>(u.1/(w:ℝ))^k.val)
      ((fun z=>(w:ℝ)^k.val • f k z) ∘ proj) isOpen_univ ((contDiff_fst.div_const _).pow _).contDiffOn
      ((((reg k).const_smul _).comp proj.contDiff).contDiffOn) (subset_univ _) w N factor projected
    have scaleCost:(2:ℝ)^N*(((2:ℝ)^N)^k.val)*(fee k.val).2=
        ((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|:=by
      rw [abs_of_nonneg orig.1,pow_succ]
      ring
    rw [←scaleCost]
    exact price
  have posFee:0≤physicalDensityPolynomialFee p N fee:=by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg fun k _=>by positivity
  have poly:WeightedJetBound N w K rho (physicalDensityPolynomialFee p N fee):=by
    refine ⟨posFee,?_⟩
    intro l hl u hu
    rw [eqn,iteratedFDeriv_fun_sum_apply (fun k _=>(smoothTerm k).contDiffAt.of_le (by simp))]
    calc
      _ ≤ (w:ℝ)^l*∑k:Fin(p+1),‖iteratedFDeriv ℝ l (term k) u‖:=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le _)
      _ = ∑k:Fin(p+1),(w:ℝ)^l*‖iteratedFDeriv ℝ l (term k) u‖:=by rw [Finset.mul_sum]
      _ ≤ _:=Finset.sum_le_sum fun k _=>(paid k).2 l hl u hu
  have valRange (x:ℝ×Model) (hx:x∈K):rho x∈Icc (1/2:ℝ) (physicalDensityPolynomialFee p N fee):=by
    refine ⟨floor x.1 hx.1 ⟨x.2,hx.2⟩,?_⟩
    exact (le_abs_self _).trans (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] using poly.2 0 (Nat.zero_le _) x hx)
  let cap:=paid_half_density_sqrt N (physicalDensityPolynomialFee p N fee)
  have op:ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)):=fun x hx=>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have gt(x:ℝ×Model)(hx:x∈K):0<rho x:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (valRange x hx).1
  refine ⟨regRho,fun x hx=>(Real.contDiffAt_sqrt (gt x hx).ne').comp x regRho.contDiffAt,poly,?_,?_⟩
  · change 0≤(N.factorial:ℝ)*cap.choose*(1+((N:ℝ)+1)*physicalDensityPolynomialFee p N fee)^N
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) cap.choose_spec.1.le) (pow_nonneg (by positivity) _)
  · intro k hk x hx
    exact weighted_spatial_operator_comp_price rho Real.sqrt isOpen_univ isOpen_Ioi
      regRho.contDiffOn op x (mem_univ x) hx (gt x hx) w N _ cap.choose poly
      (fun l hl=>cap.choose_spec.2 _ (valRange x hx) l hl) k hk

private theorem weighted_second_projection {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:X→Y×Z) (smooth:ContDiff ℝ ∞ f)
    (v:{s:ℝ//0<s}) (K:Set X) (N:ℕ) (fee:ℝ) (paid:WeightedJetBound N v K f fee) :
    WeightedJetBound N v K (fun x=>(f x).2) fee := by
  let P:=ContinuousLinearMap.snd ℝ Y Z
  have pn:‖P‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by
    simpa only [one_mul] using le_max_right ‖x.1‖ ‖x.2‖)
  simpa only [one_mul] using weighted_jet_linear_image P f isOpen_univ smooth.contDiffOn
    (subset_univ K) v N pn paid

/-- On either purchased band, the two original Gaussian position
coefficients carry one positive square root of the solved density. Joint
derivatives include the actual width coordinate and the moving center.
The scalar intensity stays attached to the same sheet and Haar law. -/
theorem ReachedGaussianPartition.paid_positive_position_coefficients
    (order p N J:ℕ) (orderFit:N+p≤J) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (w:{s:ℝ//0<s}) (fee:ℕ→ℝ×ℝ) (jointFee:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (flight:ℝ) (flightNN:0≤flight)
    (h:ℝ) (hpos:0<h) (hOne:h≤1)
    (length:(w:ℝ)=(1+flight)*h^(blockExponent stage/2-par.β-par.η)/128)
    (entry:h≤physicalSharedDensityEntry par flight site.atlas.radius fee J)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (source:∀k≤p,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z) (fee k).2)
    (floor:∀d∈Icc 0 (Real.sqrt (h^x)),∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(E₀.sharedTargets R order C k.val).intensities R E₀ k.val C i z
        ((G.labels z a).1) ((G.labels z a).2))
    (cost:(R i.val).packet.JointCoefficientPrice N w (E₀.equation R i).domain jointFee) :
    let P:=(R i.val).packet
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let O:=(E₀.equation R i).domain
    let Iset:=Icc 0 (Real.sqrt (h^x))
    let K:Set (Θ×(ℝ×Model)):=P.commonBody ×ˢ (Iset ×ˢ O)
    let unit:=E₀.unitPacket R order i a
    let strength:=fun q:ℝ×Model=>E₀.actualStrength R order p C i a q.1 q.2
    let rootFee:=physicalDensitySqrtFee p N fee
    (∀u∈Iset ×ˢ O,(1/2:ℝ)≤strength u ∧
      (Real.sqrt (strength u))^2=strength u ∧ ContDiffAt ℝ ∞ (Real.sqrt ∘ strength) u) ∧
    WeightedJetBound N w (Iset ×ˢ O) (Real.sqrt ∘ strength) rootFee ∧
    WeightedJetBound N w K (fun z=>
      Real.sqrt (strength z.2) • ((unit.raw z).realCoeff 0,(unit.raw z).imagCoeff 0))
      (2^N*rootFee*jointFee) ∧
    ∀ u∈Iset ×ˢ O,∀ θ:P.commonBody,∀ m:M,
      let V:=((E₀.gaussian R order i).plan a).family u.1 u.2
      let α:=E₀.amplitude R i
      let pair:=(materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight
        (fun _=>max 0 (strength u))
      pair.realPosition θ m=Real.sqrt (strength u) • (α m • V.realPosition θ m) ∧
      pair.imagPosition θ m=Real.sqrt (strength u) • (α m • V.imagPosition θ m) := by
  classical
  intro P Θ O Iset K unit strength rootFee
  have floorAt (d:ℝ)(hd:d∈Iset)(z:O):(1/2:ℝ)≤strength (d,z.val):=by
    change _≤E₀.actualStrength R order p C i a d z.val
    rw [E₀.actualStrength_eq R order p C i a d z]
    exact floor d hd z
  have ratio:=((physicalSharedDensityEntry_spec par flight site.atlas.radius fee J
    flightNN site.atlas.radius_pos).2 h hpos entry).2
  have tail:1≤physicalSharedTailPrice J fee:=by
    simpa using
      (physicalSharedTailPrice_prefix J fee (p:=0) (Nat.zero_le _))
  have fit(d:ℝ)(hd:d∈Iset):|d|≤(w:ℝ):=by
    rw [abs_of_nonneg hd.1]
    apply (div_le_one w.property).mp
    have step:=physical_band_density_ratio par flight flightNN h hpos hOne w length band hd.2
    have pos:0≤h^(par.β+par.η):=Real.rpow_nonneg hpos.le _
    nlinarith only [step,ratio,mul_nonneg (sub_nonneg.mpr tail) pos]
  obtain ⟨sr,germs,_,sqrtPaid⟩:=
    E₀.actualStrength_sqrt_jet R order p N J orderFit C i a w fee Iset fit source floorAt
  refine ⟨fun u hu=>⟨floorAt u.1 hu.1 ⟨u.2,hu.2⟩,
    Real.sq_sqrt ((by norm_num : (0:ℝ)≤1/2).trans (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)),germs u hu⟩,sqrtPaid,?_,?_⟩
  · let stage₀:=E₀.sharedTargets R order C 0
    let row:=stage₀.coefficient R E₀ order 0 C i a
    let G:=E₀.gaussian R order i
    let params:=fun u:Θ×(ℝ×Model)=>let m:=row.raw u
      (m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))
    have selected:=stage₀.coefficient_original_parameters R E₀ order 0 C i a
    have whole:=cost a (G.menu a).size row.raw (fun θ hθ z hz d=>
      selected.1 ⟨θ,hθ⟩ z (interior_subset (stage₀.thick R E₀ order 0 C i a (subset_closure hz))) d) 0
    have paramsPaid:WeightedJetBound N w K params jointFee:=
      ⟨whole.1,fun k hk z hz=>whole.2 k hk z ⟨hz.1,hz.2.2⟩⟩
    have regular:ContDiff ℝ ∞ params:=row.smooth.frequency.prodMk
      (row.smooth.damping.prodMk (row.smooth.chirp.prodMk
        ((row.smooth.realCoeff 0).prodMk (row.smooth.imagCoeff 0))))
    have h₁:=weighted_second_projection params regular w K N jointFee paramsPaid
    have h₂:=weighted_second_projection _ regular.snd w K N jointFee h₁
    have h₃:=weighted_second_projection _ regular.snd.snd w K N jointFee h₂
    let proj:=ContinuousLinearMap.snd ℝ Θ (ℝ×Model)
    let V:Set (ℝ×Model):=strength ⁻¹' Ioi 0
    have openV:IsOpen V:=isOpen_Ioi.preimage sr.continuous
    have inside:Iset ×ˢ O⊆V:=fun u hu=>
      lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)
    have rootReg:ContDiffOn ℝ ∞ (Real.sqrt ∘ strength) V:=fun u hu=>
      ((Real.contDiffAt_sqrt (ne_of_gt hu)).comp u sr.contDiffAt).contDiffWithinAt
    have projNorm:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun u=>by simpa only [one_mul] using le_max_right ‖u.1‖ ‖u.2‖)
    have rprice:=weighted_jet_precompose_contraction proj projNorm (Real.sqrt ∘ strength)
      openV rootReg inside (show MapsTo proj K (Iset ×ˢ O) from fun _ hz=>hz.2)
      w N sqrtPaid
    have complexPair:=weighted_jet_scalar_product ((Real.sqrt ∘ strength) ∘ proj)
      (fun z=>(params z).2.2.2) (openV.preimage proj.continuous)
      (rootReg.comp proj.contDiff.contDiffOn (fun _ hz=>hz))
      regular.snd.snd.snd.contDiffOn (fun _ hz=>inside hz.2) w N rprice h₃
    have same:row.raw=unit.raw:=rfl
    rw [←same]
    exact complexPair
  · intro u hu θ m V α pair
    have nn:0≤strength u:=(by norm_num : (0:ℝ)≤1/2).trans (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)
    dsimp only [pair]
    rw [max_eq_right nn]
    exact ⟨rfl,rfl⟩

/-- All factors from the unnormalised Haar product, signed scalar
density, Gaussian parameter derivatives, and offset integration. -/
def physicalGroundTaylorFee (mass density joint rate value ν:ℝ) (positive:0<rate)
    (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) : ℝ :=
  let N:=J+(q+1)
  let B:=max 1 (mass*density)*((N.factorial:ℝ)*
    groundParameterPrice rate value positive ν posν test slot N (q+1)*(max 1 joint)^N)
  ((1+mass)*B*materialTaylorOffsetFactor ν rate q)*
    ∫y:Model,Real.exp (-(rate/16)*‖y‖^2)

private theorem physicalGroundTaylorFee_nonneg (mass density joint rate value ν:ℝ) (m:1≤mass)
    (positive:0<rate) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) :
    0≤physicalGroundTaylorFee mass density joint rate value ν positive posν test slot J q := by
  have p:0≤groundParameterPrice rate value positive ν posν test slot (J+(q+1)) (q+1):=
    (ground_parameter_slot_prices rate value positive ν posν test slot _ _).choose_spec.1.le
  have fc:0≤materialTaylorOffsetFactor ν rate q:=by dsimp [materialTaylorOffsetFactor]; positivity
  have it:0≤∫y:Model,Real.exp (-(rate/16)*‖y‖^2):=integral_nonneg (fun _=>(Real.exp_pos _).le)
  dsimp only [physicalGroundTaylorFee]
  positivity

/-- The actual masked position at either physical bandwidth has one
bound per slot. Their constants use the early Gaussian floor and sheet
prices; their width factors distinguish each amplitude derivative. -/
theorem ReachedGaussianTarget.paid_masked_position (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u₀ u₁:Model) (J q:ℕ) (v w:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (mass density joint maskFee:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=ball c (width/2)
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let ν:=2*P.β/x
    let cost:=fun s:Fin 4=>physicalGroundTaylorFee mass density joint rate value ν positive
      (physical_band_radius P band).1 test (maskedMomentSlot u₀ u₁ s) J (q+4-maskedMomentDegree s)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound (J+(q+5)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice (J+(q+5)) v K joint) →
    (∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s) maskFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
    let d:=Real.sqrt (h₀^x)
    let field:=finiteWidthMaskedSlot G a row α u₀ u₁ d (h₀^P.β)-
      truncatedMaskedSlot G a row α u₀ u₁ (q+4) d
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field
      (∑s:Fin 4,d^(maskedMomentDegree s-maskedCutDerivativeCount s)*(d/(w:ℝ))^(maskedCutDerivativeCount s)*
        (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree s+1)*cost s))) := by
  intro G packet row c width O α ν cost hMass hDensity densityPrice gaussian weights h₀ hh admit d field
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have smoothα:ContDiff ℝ ∞ α:=((E₀.amplitude_data R).2.2.1 i).1
  apply fixed_width_masked_slot_price G a row α smoothα u₀ u₁ d (h₀^P.β) dd J q w v O O
    isOpen_ball Subset.rfl maskFee cost weights
  intro s k diff
  have degrees: J+(k+1)≤J+(q+5):=by dsimp only [k]; omega
  have density₁:WeightedJetBound (J+(k+1)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density :=
    ⟨densityPrice.1,fun t ht=>densityPrice.2 t (ht.trans degrees)⟩
  have gauss₁:∀K⊆packet.window,packet.JointCoefficientPrice (J+(k+1)) v K joint:=by
    intro K inside label count coefficient same l
    have paid:=gaussian K inside label count coefficient same l
    exact ⟨paid.1,fun t ht=>paid.2 t (ht.trans degrees)⟩
  obtain ⟨regular,bound⟩:=H₁.paid_integrated_source_from_center R E₀ order j C i a cut P band rate value positive
    early test (maskedMomentSlot u₀ u₁ s) J k v one mass density joint mpos hMass hDensity
    density₁ gauss₁ h₀ hh admit
  have cpos:0≤cost s:=physicalGroundTaylorFee_nonneg _ _ _ _ _ _ mpos positive _ _ _ _ _
  refine ⟨regular,mul_nonneg (pow_nonneg (div_nonneg dd.le v.property.le) _) cpos,?_⟩
  intro l enough z hz
  simpa only [cost,physicalGroundTaylorFee,mul_assoc] using bound z hz l enough

/-- Both physical bands carry the originally purchased normalized
amplitude, including its two differential terms. All four mask prices
are supplied by the same elected bumps on the original observation set. -/
theorem ReachedGaussianTarget.paid_physical_position (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u₀ u₁:Model) (J q:ℕ) (v w:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (within:(v:ℝ)≤w) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=ball c (width/2)
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let maskFee:=(max 1 (max ‖u₀‖ ‖u₁‖))^2*(2^J*ampFee*ampFee)
    let ν:=2*P.β/x
    let cost:=fun s:Fin 4=>physicalGroundTaylorFee mass density joint rate value ν positive
      (physical_band_radius P band).1 test (maskedMomentSlot u₀ u₁ s) J (q+4-maskedMomentDegree s)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound (J+(q+5)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice (J+(q+5)) v K joint) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
    let d:=Real.sqrt (h₀^x)
    let field:=finiteWidthMaskedSlot G a row α u₀ u₁ d (h₀^P.β)-
      truncatedMaskedSlot G a row α u₀ u₁ (q+4) d
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field
      (∑s:Fin 4,d^(maskedMomentDegree s-maskedCutDerivativeCount s)*(d/(w:ℝ))^(maskedCutDerivativeCount s)*
        (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree s+1)*cost s))) := by
  intro G packet row c width O α ampFee maskFee ν cost lawMass sheetMass weight raw
  have fits:O⊆(E₀.equation R i).domain:=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le))).trans
      ((E₀.buffer i.val).2.trans inter_subset_left)
  have mask:=E₀.selected_mask_prices R i w v bumps within siteSmall u₀ u₁ J
  exact H₁.paid_masked_position R E₀ order j C i a cut P band rate value positive early
    test u₀ u₁ J q v w one mass density joint maskFee mpos lawMass sheetMass weight raw
    (fun s=>⟨(mask s).1,fun l hl z hz=>(mask s).2 l hl z (fits hz)⟩)

/-- The preselected Gaussian exponent gives an integrable bound for
each actual offset, before the offset integral is taken. The same
exponent applies on the coarse and fine bands and to every stage. -/
theorem ReachedGaussianTarget.admitted_source_envelope (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate:ℝ) (ratePos:0<rate) (value:ℝ)
    (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    ∃B>0,Integrable (fun y:Model=>B*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      ∀z∈closedBall (R i.val).center (E₀.width i.val/2),∀ y:Model,
        let d:=Real.sqrt (h₀^x)
        ‖movingCutSlotSpatialJet G a row slot k d (h₀^P.β) z y-
          materialTaylorPolynomial q (movingSlotSpatialJet G a row slot k z y) d‖≤
          d^(q+1)*(B*Real.exp (-(rate/16)*‖y‖^2)) := by
  intro G row
  let ν:=2*P.β/x
  have allowed:=physical_band_radius P band
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν allowed.2.1
  have rawDamping:=(H₁.coefficient_original_parameters R E₀ order j C i a).2 rate value early
  have compactCenter:closedBall (R i.val).center (E₀.width i.val)⊆
      (H₁.coefficient R E₀ order j C i a).compactCenters:=
    ((E₀.buffer i.val).2.trans inter_subset_left).trans
      (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  obtain ⟨B,hB,int,price⟩:=power_spatial_jet_on_slab_at_floor G ν allowed.1 allowed.2.1 a row
    (R i.val).center (E₀.buffer i.val).1 W rate ratePos (fun θ hθ d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self ratePos.le) (sq_nonneg _)).trans
        ((rawDamping ⟨θ,hθ⟩ z (compactCenter hz) d).1 y)) test slot k q
  refine ⟨B,hB,int,?_⟩
  intro h₀ hh bought z hz y d
  have cap:=((E₀.admitsBand_iff R order P band hh i a).mp bought).1
  have bound:=price d ⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),cap⟩ z hz y
  have radius:d^ν=h₀^P.β:=((allowed.2.2 h₀ hh).1)
  rwa [radius] at bound

/-- For an amplitude meeting these four tests, the integrated original
positions have the full spatial Taylor accuracy for the original
signed stage. The derivative price is purchased before the amplitude. -/
theorem ReachedGaussianTarget.admitted_plan_rows_at_floor (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate:ℝ) (ratePos:0<rate)
    (value:ℝ) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let row':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 row
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let O:=ball (R i.val).center (E₀.width i.val/2)
    ∃B>0,∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let diff:=bandHermitianMean G P band a row α regular u v d-
        truncatedMaskedSlot G a row (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d
      (∀z∈O,Integrable (fun y:Model=>∫θ,materialPlanHermitianRead Q a row' α regular u v d z y θ ∂Q.law₀)) ∧
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G row ν Q row' α regular O
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν (physical_band_radius P band).2.1
  have rawDamping:=(H₁.coefficient_original_parameters R E₀ order j C i a).2 rate value early
  have compactCenter:closedBall (R i.val).center (E₀.width i.val)⊆
      (H₁.coefficient R E₀ order j C i a).compactCenters:=
    ((E₀.buffer i.val).2.trans inter_subset_left).trans
      (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  obtain ⟨B,hB,fee⟩:=physical_band_plan_rows_on_slab_at_floor G P band row (R i.val).center (E₀.buffer i.val).1
    ((E₀.buffer i.val).2.trans inter_subset_left) W rate ratePos (fun θ hθ d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self ratePos.le) (sq_nonneg _)).trans
        ((rawDamping ⟨θ,hθ⟩ z (compactCenter hz) d).1 y)) α regular ((E₀.amplitude_data R).2.2.1 i).1 u v test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh adm
  obtain ⟨localCap,nativeCap⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  exact fee h₀ hh localCap nativeCap

theorem ReachedGaussianTarget.admitted_plan_rows (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let row':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 row
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let O:=ball (R i.val).center (E₀.width i.val/2)
    ∃B>0,∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let diff:=bandHermitianMean G P band a row α regular u v d-
        truncatedMaskedSlot G a row (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d
      (∀z∈O,Integrable (fun y:Model=>∫θ,materialPlanHermitianRead Q a row' α regular u v d z y θ ∂Q.law₀)) ∧
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G row ν Q row' α regular O
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν (physical_band_radius P band).2.1
  obtain ⟨B,hB,fee⟩:=physical_band_plan_rows_on_slab G P band row (R i.val).center (E₀.buffer i.val).1
    ((E₀.buffer i.val).2.trans inter_subset_left) W α regular ((E₀.amplitude_data R).2.2.1 i).1 u v test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh adm
  obtain ⟨localCap,nativeCap⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  exact fee h₀ hh localCap nativeCap

/-- The in-room sum uses one amplitude for every original material label. -/
private theorem ReachedGaussianTarget.admitted_stage_rows (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let coeff:=H₁.coefficient R E₀ order j C i
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let c:=(R i.val).center
    let r:=E₀.width i.val
    ∃B>0,∀h₀:ℝ,0<h₀→(∀a,E₀.admitsBand R order P x h₀ i a)→
      let d:=Real.sqrt (h₀^x)
      let err:=fun z:Model=>(∑a,bandHermitianMean G P band a (coeff a) α regular u v d z)-
        ∑a,truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d z
      ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
        ‖iteratedFDeriv ℝ k err z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G coeff α regular c r
  choose b hb paid using fun a:Fin (R i.val).packet.count=>
    H₁.admitted_plan_rows R E₀ order j C i a P band u v test J q
  let B:=1+∑a,b a
  have nb:0≤∑a,b a:=Finset.sum_nonneg fun a _=>(hb a).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro h₀ hh adm d err
  let f (a:Fin (R i.val).packet.count) (z:Model):=bandHermitianMean G P band a (coeff a) α regular u v d z-
    truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d z
  have smoothAt (a:Fin (R i.val).packet.count):ContDiffOn ℝ J (f a) (ball c (r/2)) :=
    (paid a h₀ hh (adm a)).2.1
  have same : err=∑a,f a:=by
    funext z
    simp only [err,Finset.sum_apply,f,Finset.sum_sub_distrib]
  rw [same]
  refine ⟨?_,?_⟩
  · have s:ContDiffOn ℝ J (fun z=>∑a,f a z) (ball c (r/2)):=ContDiffOn.sum (fun a _=>smoothAt a)
    simpa only [Finset.sum_apply] using s
  intro z hz k hk
  rw [iteratedFDeriv_sum_apply (fun a _=>((smoothAt a).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun a _=>(paid a h₀ hh (adm a)).2.2 z hz k hk)).trans
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.rpow_nonneg hh.le _)


theorem ReachedGaussianPartition.admitted_shared_plan_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let coeff:=fun (i:↥E₀.labels) (j:Fin(p+1))=>(stages j.val).coefficient R E₀ order j.val C i
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤1→
      (∀i a,E₀.admitsBand R order P x h₀ i a)→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let d:=Real.sqrt (h₀^x)
      let u:=nativeSlotBasis n p₀
      let v:=nativeSlotBasis n p₁
      let α:=E₀.amplitude R i
      let e:=site.chart (owner i.val)
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let field:=fun z:Model=>∑j:Fin(p+1),d^j.val*
        ∑a,bandHermitianMean (G i) P band a (coeff i j a) α ((E₀.amplitude_data R).1 i).1 u v d z
      let target:=fun z:Model=>∑j:Fin(p+1),d^j.val*∑s∈Finset.range(q+4+1),d^s*
        chartTensorField e ((stages j.val).contribution R E₀ order j.val s C i).val z u v
      ContDiffOn ℝ J (field-target) O ∧ ∀z∈O,∀k≤J,
        ‖iteratedFDeriv ℝ k (field-target) z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages coeff J q
  have inside (i:↥E₀.labels) : closedBall (R i.val).center (E₀.width i.val)⊆(E₀.equation R i).domain:=
    (E₀.buffer i.val).2.trans inter_subset_left
  choose fee plus paid using fun (i:↥E₀.labels) (j:Fin(p+1)) (p₀ p₁:Fin n)=>
    (stages j.val).admitted_stage_rows R E₀ order j.val C i P band (nativeSlotBasis n p₀)
      (nativeSlotBasis n p₁) p₀ J q
  let roomFee (i:↥E₀.labels):=∑j:Fin(p+1),∑u:Fin n,∑v:Fin n,fee i j u v
  have rpos (i):0≤roomFee i:=Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun a _=>
    Finset.sum_nonneg fun b _=>(plus i j a b).le
  let B:=1+∑i,roomFee i
  have posTotal:0≤∑i,roomFee i:=Finset.sum_nonneg fun i _=>rpos i
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro h₀ hh hd admits i p₀ p₁ d u v α e O field target
  let partialErr (j:Fin(p+1)) (z:Model):=
    (∑a,bandHermitianMean (G i) P band a (coeff i j a) α ((E₀.amplitude_data R).1 i).1 u v d z)-
    ∑a,truncatedMaskedSlot (G i) a (coeff i j a) (materialChartPart e α) u v (q+4) d z
  let summand (j:Fin(p+1)) (z:Model):=d^j.val*partialErr j z
  have smoothErr (j:Fin(p+1)):ContDiffOn ℝ J (partialErr j) O:=(paid i j p₀ p₁ h₀ hh (admits i)).1
  have smoothSummand (j:Fin(p+1)):ContDiffOn ℝ J (summand j) O:=contDiffOn_const.mul (smoothErr j)
  have openO:IsOpen O:=isOpen_ball
  have agrees:EqOn (field-target) (∑j:Fin(p+1),summand j) O:=by
    intro z hz
    have full:z∈(E₀.equation R i).domain:=
      inside i (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
    simp only [Pi.sub_apply,field,target,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have taylor:=(stages j.val).truncated_contribution R E₀ order j.val (q+4) C d i ⟨z,full⟩ p₀ p₁
    dsimp only [summand,partialErr]
    rw [taylor,mul_sub]
  have reg:ContDiffOn ℝ J (∑j:Fin(p+1),summand j) O:=by
    have s:ContDiffOn ℝ J (fun z=>∑j:Fin(p+1),summand j z) O:=ContDiffOn.sum (fun j _=>smoothSummand j)
    simpa only [Finset.sum_apply] using s
  refine ⟨reg.congr agrees,?_⟩
  intro z hz k hk
  have near:(field-target)=ᶠ[𝓝 z] ∑j:Fin(p+1),summand j:=eventuallyEq_of_mem (openO.mem_nhds hz) agrees
  rw [(near.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_sum_apply
    (fun j _=>((smoothSummand j).contDiffAt (openO.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  have dpos:0≤d:=Real.sqrt_nonneg _
  have done:d≤1:=hd
  have fac:0≤h₀^(x*(q+5:ℕ)/2):=Real.rpow_nonneg hh.le _
  have each (j:Fin(p+1)): ‖iteratedFDeriv ℝ k (summand j) z‖≤fee i j p₀ p₁*h₀^(x*(q+5:ℕ)/2):=by
    change ‖iteratedFDeriv ℝ k (fun w=>(d^j.val) • (partialErr j w)) z‖≤_
    rw [iteratedFDeriv_const_smul_apply' (((smoothErr j).contDiffAt (openO.mem_nhds hz)).of_le
      (by exact_mod_cast hk)),norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg dpos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ dpos done)).trans
      ((paid i j p₀ p₁ h₀ hh (admits i)).2 z hz k hk)
  apply (Finset.sum_le_sum (fun j _=>each j)).trans
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ fac
  have room:∑j:Fin(p+1),fee i j p₀ p₁≤roomFee i:=Finset.sum_le_sum fun j _=>
    (material_fee_le_sum (fee i j p₀) (fun v=>(plus i j p₀ v).le) p₁).trans
      (material_fee_le_sum (fun a=>∑b,fee i j a b)
        (fun a=>Finset.sum_nonneg fun b _=>(plus i j a b).le) p₀)
  exact (room.trans (material_fee_le_sum roomFee rpos i)).trans (by dsimp [B]; linarith)

/-- At an admitted amplitude, the signed stages sum to the same real
positive Hermitian positions once per label. -/
theorem ReachedGaussianPartition.positiveBandMean_admitted (order p:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let strength:=E₀.actualStrength R order p C i a d
      (∀z∈K,0≤strength z)→∀z∈ball (R i.val).center (E₀.width i.val/2),∀(u v:Model) (test:Fin n),
        (∀y:Model,(Q.radius a d)•y∈tsupport (Q.menu a).cutoff→z-d•y∈K ∧
          max 0 (strength (z-d•y))=strength (z-d•y)) ∧
        E₀.positiveBandMean R order p C P band i a u v d z=
          ∑j:Fin(p+1),d^j.val*bandHermitianMean G P band a ((stages j.val).coefficient R E₀ order j.val C i a)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z := by
  classical
  intro G stages K Q
  let e:=site.chart (owner i.val)
  let ν:=2*P.β/x
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let coeff:=fun j:Fin(p+1)=>(stages j.val).coefficient R E₀ order j.val C i a
  let upg:=fun j:Fin(p+1)=>powerGaussianCoefficients G ν (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (coeff j)
  let unit:=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    (E₀.unitPacket R order i a)
  let c:=(R i.val).center
  let r₀:=E₀.width i.val
  have hr:0<r₀:=(E₀.buffer i.val).1
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  intro h₀ hh adm d strength funded z hz u v test
  have W:=(stages 0).coefficient_material_slab R E₀ order 0 C i a ν (physical_band_radius P band).2.1
  obtain ⟨trackWidth,legal⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have native:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,legal⟩
  have target:z∈e.target:=(E₀.equation R i).inside (inside
    (closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall hz)))
  have collar (y:Model) (hit:(Q.radius a d)•y∈tsupport (Q.menu a).cutoff):z-d•y∈K:=by
    have offset:‖d^ν • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ hit
    exact W.track d ⟨dd,trackWidth⟩ z (ball_subset_closedBall hz) y offset d ⟨dd.le,le_rfl⟩
  refine ⟨fun y hy=>⟨collar y hy,max_eq_right (funded _ (collar y hy))⟩,?_⟩
  let raw:=fun j:Fin(p+1)=>fun y:Model=>∫θ,materialPlanHermitianRead Q a (upg j) α sm u v d z y θ ∂Q.law₀
  let base:=fun y:Model=>∫θ,materialPlanHermitianRead Q a unit α sm u v d z y θ ∂Q.law₀
  have int (j:Fin(p+1)):Integrable (raw j):=by
    obtain ⟨_,_,data⟩:=(stages j.val).admitted_plan_rows R E₀ order j.val C i a P band u v test 0 0
    exact (data h₀ hh adm).1 z hz
  have bind (j:Fin(p+1)) (y:Model):raw j y=(stages j.val).densityRead R E₀ order j.val C i a (z-d•y)*base y:=by
    dsimp only [raw,base]
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ
    let val:=(stages j.val).densityRead R E₀ order j.val C i a (z-d•y)
    let wt:=(Q.menu a).mark θ (d,z-d•y)
    let read:=(materialAmplitudePrimary ((Q.plan a).family d (z-d•y)) α sm).chartMean e θ z u v
    change (((upg j).density (θ.val,(d,z-d•y)))*wt.weight)*read=val*((unit.density (θ.val,(d,z-d•y))*wt.weight)*read)
    have equal:(upg j).density (θ.val,(d,z-d•y))=val*unit.density (θ.val,(d,z-d•y)):=rfl
    rw [equal]
    ring
  have point (y:Model): (∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z y θ ∂Q.law₀)=
      ∑j:Fin(p+1),d^j.val*raw j y:=by
    simp_rw [reachedPositiveHermitianRead_scale]
    rw [integral_const_mul]
    change max 0 (strength (z-d•y))*base y=_
    simp_rw [bind,←mul_assoc]
    rw [←Finset.sum_mul]
    change max 0 (strength (z-d•y))*base y=strength (z-d•y)*base y
    by_cases hit:(Q.radius a d)•y∈tsupport (Q.menu a).cutoff
    · rw [max_eq_right (funded _ (collar y hit))]
    · have zero:base y=0:=by
        dsimp only [base]
        simp only [materialPlanHermitianRead_off Q a unit α sm test u v native z y target hit,integral_zero]
      rw [zero,mul_zero,mul_zero]
  change (∫y:Model,∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z y θ ∂Q.law₀)=_
  simp_rw [point]
  rw [integral_finsetSum _ (fun j _=>(int j).const_mul (d^j.val))]
  exact Finset.sum_congr rfl fun j _=>integral_const_mul _ _


/-- On the actual positive-width plan the two real position germs use the
same Gaussian phase and physical cutoff. The material mask is evaluated
at the observation point, and the positive intensity is evaluated at the
translated packet center. The formula also identifies the whole
Hermitian tensor there, including both derivatives of the material mask. -/
theorem ReachedGaussianPartition.positive_powered_positions_at_offset
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a) :
    let G:=E₀.gaussian R order i
    let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d:=Real.sqrt (h^x)
    let e:=site.chart (owner i.val)
    let α:=E₀.amplitude R i
    let smooth:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    (∀z:(E₀.equation R i).domain,(1/2:ℝ)≤∑k:Fin(p+1),
      d^k.val*(E₀.sharedTargets R order C k.val).intensities R E₀ k.val C i z
        (G.labels z a).1 (G.labels z a).2) →
    ∀z∈ball (R i.val).center (E₀.width i.val/2),
    ∀y:Model,(h^par.β)•y∈tsupport (Q.menu a).cutoff →
      let c:=z-d•y
      let V:=(Q.plan a).family d c
      let pair:=(materialAmplitudePrimary V α smooth).reweight (fun _=>max 0 (strength c))
      (1/2:ℝ)≤strength c ∧ ∀θ:(R i.val).packet.commonBody,
        let m:=(Q.menu a).mark θ (d,c)
        let A:=m.chartAmplitude (Q.menu a).cutoff (Q.menu a).coordinate
          (Q.menu a).grade (Q.menu a).multi true
        let ar:=A false (h^par.β)
        let ai:=A true (h^par.β)
        let re:=fun q=>Real.sqrt (strength c) • (α (e.symm q) • realPosition m.frequency ar ai c d q)
        let im:=fun q=>Real.sqrt (strength c) • (α (e.symm q) • imagPosition m.frequency ar ai c d q)
        (pair.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] re ∧
        (pair.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] im ∧
        (∀k:ℕ,iteratedFDeriv ℝ k (pair.realPosition θ ∘ (e.symm:Model→M)) z=iteratedFDeriv ℝ k re z ∧
          iteratedFDeriv ℝ k (pair.imagPosition θ ∘ (e.symm:Model→M)) z=iteratedFDeriv ℝ k im z) ∧
        ∀u v:Model,pair.chartMean e θ z u v=strength c*spatialAmplitudeKernel m.frequency ar ai
          d y (α (e.symm z)) (fderiv ℝ (α ∘ (e.symm:Model→M)) z) u v := by
  classical
  intro G Q d e α smooth strength floor z hz y hit c V pair
  let K:=closedBall (R i.val).center (E₀.width i.val)
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have zIn:z∈(E₀.equation R i).domain:=inside (closedBall_subset_closedBall
    (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have radius:Q.radius a d=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have occupied:Q.radius a d • y∈tsupport (Q.menu a).cutoff:=by rwa [radius]
  obtain ⟨track,nativeCap⟩:=(E₀.admitsBand_iff R order par band hp i a).mp admitted
  have trackData:=(E₀.sharedTargets R order C 0).coefficient_material_slab R E₀ order 0 C i a
    (2*par.β/x) (physical_band_radius par band).2.1
  have offset:‖d^(2*par.β/x) • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ occupied
  have hc:c∈K:=trackData.track d ⟨dd,track⟩ z (ball_subset_closedBall hz) y offset d ⟨dd.le,le_rfl⟩
  have cIn:c∈(E₀.equation R i).domain:=inside hc
  have floorAt:(1/2:ℝ)≤strength c:=by
    change _≤E₀.actualStrength R order p C i a d (⟨c,cIn⟩:(E₀.equation R i).domain).val
    rw [E₀.actualStrength_eq]
    exact floor ⟨c,cIn⟩
  have nn:0≤strength c:=(by norm_num : (0:ℝ)≤1/2).trans floorAt
  have cWindow:c∈(Q.plan a).tube.centerWindow:=(Q.plan a).tube.centers (subset_closure cIn)
  have evaluated:c+d•y=z:=sub_add_cancel _ _
  have target:c+d•y∈e.target:=by
    rw [evaluated]
    exact (E₀.equation R i).inside zIn
  refine ⟨floorAt,?_⟩
  intro θ m A ar ai re im
  obtain ⟨hr,hi⟩:=(Q.plan a).family_chart_germs ⟨dd,nativeCap⟩ cWindow θ target
  change (V.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 (c+d•y)]
    realPosition m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) c d at hr
  change (V.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 (c+d•y)]
    imagPosition m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) c d at hi
  rw [evaluated,radius] at hr hi
  have realNear:(pair.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] re:=by
    filter_upwards [hr] with q hq
    change Real.sqrt (max 0 (strength c)) • (α (e.symm q) • V.realPosition θ (e.symm q))=_
    rw [max_eq_right nn]
    exact congrArg (fun ξ:CriticalEmbedding.E (criticalDim n)=>Real.sqrt (strength c) • (α (e.symm q) • ξ)) hq
  have imagNear:(pair.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] im:=by
    filter_upwards [hi] with q hq
    change Real.sqrt (max 0 (strength c)) • (α (e.symm q) • V.imagPosition θ (e.symm q))=_
    rw [max_eq_right nn]
    exact congrArg (fun ξ:CriticalEmbedding.E (criticalDim n)=>Real.sqrt (strength c) • (α (e.symm q) • ξ)) hq
  refine ⟨realNear,imagNear,fun k=>⟨(realNear.iteratedFDeriv ℝ k).eq_of_nhds,
    (imagNear.iteratedFDeriv ℝ k).eq_of_nhds⟩,?_⟩
  intro u v
  have metricAt:=materialAmplitudePrimary_gaussian (Q.plan a) α smooth ⟨dd,nativeCap⟩ cWindow θ y u v target
  change (materialAmplitudePrimary V α smooth).chartMean e θ (c+d•y) u v=spatialAmplitudeKernel
    m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) d y
    (α (e.symm (c+d•y))) (fderiv ℝ (α ∘ (e.symm:Model→M)) (c+d•y)) u v at metricAt
  rw [evaluated,radius] at metricAt
  have rescale:=(materialAmplitudePrimary V α smooth).chartMean_reweight
    (fun _=>max 0 (strength c)) (fun _=>le_max_left _ _) e θ z
  change ((materialAmplitudePrimary V α smooth).reweight _).chartMean e θ z u v=_
  rw [rescale]
  change max 0 (strength c)*(materialAmplitudePrimary V α smooth).chartMean e θ z u v=_
  rw [max_eq_right nn,metricAt]


/-- At a fixed material center the motional observation scale is the
square of the packet width. Rescaling the observation variable costs
exactly one inverse width per spatial derivative of the offset profile. -/
private theorem fixed_center_observer_jet (f:Model→ℝ) (c y:Model) (d:ℝ) (hd:0<d) (k:ℕ) :
    (d^2)^k*‖iteratedFDeriv ℝ k (fun z:Model=>f (d⁻¹ • (z-c))) (c+d•y)‖=
      d^k*‖iteratedFDeriv ℝ k f y‖ := by
  let g:=fun z:Model=>f (d⁻¹ • (z-c))
  have same:(fun t:Model=>g ((c+d•y)+d•t))=(fun t:Model=>f (y+(1:ℝ)•t)):=by
    funext t
    dsimp only [g]
    rw [show c+d•y+d•t-c=d•(y+t) by rw [smul_add]; abel,smul_smul,inv_mul_cancel₀ hd.ne',one_smul,one_smul]
  have a:=norm_material_dilated_jet g (c+d•y) ⟨d,hd⟩ k
  have b:=norm_material_dilated_jet f y ⟨1,one_pos⟩ k
  change ‖iteratedFDeriv ℝ k (fun t:Model=>g ((c+d•y)+d•t)) 0‖=_ at a
  rw [same] at a
  simp only [one_pow,one_mul] at b
  have scale:d^k*‖iteratedFDeriv ℝ k g (c+d•y)‖=‖iteratedFDeriv ℝ k f y‖:=a.symm.trans b
  change _*(‖iteratedFDeriv ℝ k g (c+d•y)‖)=_
  rw [pow_two,mul_pow,mul_assoc,scale]

private theorem fixed_parameter_offset_jet {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f:X×Model→ℝ) (reg:ContDiff ℝ ∞ f) (p:X) (y:Model) (k:ℕ) :
    ‖iteratedFDeriv ℝ k (fun t:Model=>f (p,t)) y‖≤‖iteratedFDeriv ℝ k f (p,y)‖ := by
  let L:=ContinuousLinearMap.inr ℝ X Model
  let g:=fun z:X×Model=>f ((p,(0:Model))+z)
  have sm:ContDiff ℝ ∞ g:=reg.comp (contDiff_const.add contDiff_id)
  have eqn:g∘L=(fun t:Model=>f (p,t)):=by funext t; simp [g,L]
  have tr:iteratedFDeriv ℝ k g (L y)=iteratedFDeriv ℝ k f (p,y):=by
    simpa [g,L] using iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) k (p,(0:Model)) (L y)
  have jet:=L.iteratedFDerivWithin_comp_right (sm.contDiffOn (s:=univ)) uniqueDiffOn_univ
    (by simpa only [preimage_univ] using (uniqueDiffOn_univ:UniqueDiffOn ℝ (univ:Set Model)))
    (mem_univ (L y)) (i:=k) (by simp)
  simp only [preimage_univ,iteratedFDerivWithin_univ,eqn,tr] at jet
  rw [jet]
  apply ((iteratedFDeriv ℝ k f (p,y)).norm_compContinuousLinearMap_le (fun _:Fin k=>L)).trans
  have normL:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t=>by simp [L])
  have prodL:(∏_i:Fin k,‖L‖)≤1:=by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using pow_le_one₀ (norm_nonneg L) normL
  simpa only [mul_one] using mul_le_mul_of_nonneg_left prodL (norm_nonneg (iteratedFDeriv ℝ k f (p,y)))

/-- Every observer derivative at fixed center is a derivative in the offset
of the original normalized Gaussian. The same early parameter body pays
arbitrarily many such derivatives from the Gaussian value and damping
alone. The displayed estimate is at the true scale d squared. -/
theorem fixed_center_gaussian_observer_price {X:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate value:ℝ) (positive:0<rate)
    (cut:A.cutoff=(groundParameterMenu n rate value positive).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate value positive).coordinate)
    (levels:A.grade=(groundParameterMenu n rate value positive).grade)
    (powers:A.powers=(groundParameterMenu n rate value positive).powers)
    (ν:ℝ) (hν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N:ℕ)
    (a:X) (gain:ℝ) (hg:0<gain) (hw:|(A.mark a).width|≤1) (weight:|(A.mark a).weight|≤gain)
    (params:‖((A.mark a).frequency,((A.mark a).damping,((A.mark a).chirp,
      ((A.mark a).realCoeff 0,(A.mark a).imagCoeff 0))))‖≤value)
    (floor:∀u:Model,rate*‖u‖^2≤(A.mark a).damping u u)
    (d:ℝ) (hd:d∈Ioc (0:ℝ) 1) (c y:Model) (k:ℕ) (hk:k≤N) :
    let F:=fun z:Model=>cutTranslatedPacketSlot A slot (d^ν) (a,d⁻¹ • (z-c))
    (d^2)^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤d^k*
      (2*gain*groundParameterPrice rate value positive ν hν test slot N 0*
        Real.exp (-(rate/2)*‖y‖^2)) := by
  intro F
  let menu:=groundParameterMenu n rate value positive
  let p:=normalizedGroundParameter gain (A.mark a)
  let uncut:=translatedPacketSlot menu slot
  let field:=cutTranslatedPacketSlot menu slot (d^ν)
  have su:ContDiff ℝ ∞ uncut:=by
    rw [show uncut=cutTranslatedPacketSlot menu slot 0 from (cut_slot_at_zero menu test slot).symm]
    exact cutTranslatedPacketSlot_regular menu test slot 0
  have sc:ContDiff ℝ ∞ field:=cutTranslatedPacketSlot_regular menu test slot _
  have member:p∈menu.parameters:=normalizedGroundParameter_mem gain rate value (A.mark a) hg hw weight params floor
  have bought:=(ground_parameter_slot_prices rate value positive ν hν test slot N 0).choose_spec.2
    p member y k hk
  let B:=groundParameterPrice rate value positive ν hν test slot N 0*Real.exp (-(rate/2)*‖y‖^2)
  have full:‖iteratedFDeriv ℝ k uncut (p,y)‖≤B:=bought.1
  have diff:‖iteratedFDeriv ℝ k (field-uncut) (p,y)‖≤B:=by
    simpa only [pow_zero,one_mul] using bought.2 d hd
  rw [iteratedFDeriv_sub_apply (sc.contDiffAt.of_le (by simp)) (su.contDiffAt.of_le (by simp))] at diff
  have cf:‖iteratedFDeriv ℝ k field (p,y)‖≤B+B:=by
    let U₀:=iteratedFDeriv ℝ k uncut (p,y)
    let V₀:=iteratedFDeriv ℝ k field (p,y)
    calc
      ‖V₀‖=‖(V₀-U₀)+U₀‖:=by rw [sub_add_cancel]
      _≤‖V₀-U₀‖+‖U₀‖:=norm_add_le _ _
      _≤_:=add_le_add diff full
  have slicebd:‖iteratedFDeriv ℝ k (fun t:Model=>field (p,t)) y‖≤B+B:=
    (fixed_parameter_offset_jet field sc p y k).trans cf
  let f:=fun t:Model=>cutTranslatedPacketSlot A slot (d^ν) (a,t)
  have identity:f=gain • (fun t:Model=>field (p,t)):=by
    funext t
    exact ground_parameter_cut_slot A rate value positive gain hg cut coords levels powers test slot (d^ν) a t
  have smoothSlice:ContDiff ℝ ∞ (fun t:Model=>field (p,t)):=sc.comp (contDiff_const.prodMk contDiff_id)
  have priced:‖iteratedFDeriv ℝ k f y‖≤gain*(B+B):=by
    rw [identity,iteratedFDeriv_const_smul_apply' (smoothSlice.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_eq_abs,abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left slicebd hg.le
  change (d^2)^k*‖iteratedFDeriv ℝ k (fun z:Model=>f (d⁻¹ • (z-c))) (c+d•y)‖≤_
  rw [fixed_center_observer_jet f c y d hd.1 k]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd.1.le k)
  exact priced.trans_eq (by dsimp [B];ring)

/-- The four fixed-center slots of the elected physical pair use only
the value of the original unit-sheet density. No width, angular, or
center derivative of this density or its Gaussian parameters is
needed, for any observer order. -/
theorem ReachedGaussianPartition.unit_powered_offset_price
    (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (N:ℕ) :
    let P:=(R i.val).packet
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let menu:=originalPositionMenu Q a unit
    let d:=Real.sqrt (h^x)
    ∀c∈(E₀.equation R i).domain,∀θ:P.commonBody,∀y:Model,∀k≤N,
      let F:=fun z:Model=>cutTranslatedPacketSlot menu slot (h^par.β) ((θ.val,(d,c)),d⁻¹ • (z-c))
      d^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤
        2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive ν
          (physical_band_radius par band).1 test slot N 0 * Real.exp (-(rate/2)*‖y‖^2) := by
  classical
  intro P G ν Q unit menu d c hc θ y k hk F
  let stage₀:=E₀.sharedTargets R order 0 0
  let row:=stage₀.coefficient R E₀ order 0 0 i a
  let p:=(θ.val,(d,c))
  let gain:=max 1 (P.density a:ℝ)
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) 1:=⟨dd,admitted.1⟩
  have thick:c∈row.compactCenters:=interior_subset ((stage₀.thick R E₀ order 0 0 i a) (subset_closure hc))
  have values:=stage₀.coefficient_original_parameters R E₀ order 0 0 i a
  have raw:=(values.1 θ c thick d).eq_of_nhds
  have price:=values.2 rate value early θ c thick d
  have wid:(menu.mark p).width=d:=congrArg PolynomialMark.width raw
  have wt:(unit.raw p).weight=1:=congrArg PolynomialMark.weight raw
  have size:|(menu.mark p).weight|≤gain:=by
    change |(E₀.unitPacket R order i a).density p*(unit.raw p).weight|≤_
    rw [(E₀.unitPacket_cylinder R order i a).2,wt,mul_one,abs_of_nonneg (P.density a).property]
    exact le_max_right _ _
  have rad:d^ν=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have bound:=fixed_center_gaussian_observer_price menu rate value positive cut rfl rfl rfl
    ν (physical_band_radius par band).1 test slot N p gain gp (by rw [wid,abs_of_pos dd];exact legal.2)
    size (price.2 0) price.1 d legal c y k hk
  dsimp only at bound
  rw [rad,pow_two,mul_pow,mul_assoc] at bound
  exact (mul_le_mul_left (pow_pos dd k)).mp bound

/-- Full original Hermitian reading with the center held fixed. Observer
derivatives at the physical scale acquire a power of the packet width in
every order. The cost of each of the four amplitude terms comes from the
chosen physical bumps, including the two differentiated masks. -/
theorem ReachedGaussianPartition.fixed_center_positive_hermitian_price
    (order p:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n) (u v:Model)
    (N:ℕ) (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let maskFee:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*ampFee*ampFee)
    let price:=(∑s:Fin 4,2^N*maskFee*(2*max 1 (P.density a:ℝ)*
      groundParameterPrice rate value positive ν (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0))
    ∀ c∈(E₀.equation R i).domain,∀θ:P.commonBody,∀y:Model,c+d•y∈(E₀.equation R i).domain→
      let F:=fun z:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d z (d⁻¹ • (z-c)) θ
      ∀ k≤N,(h^x)^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤d^k*
        (max 0 (strength c)*price*Real.exp (-(rate/2)*‖y‖^2)) := by
  classical
  intro G P ν Q unit d α sm strength ampFee maskFee price c hc θ y zIn F
  let e:=site.chart (owner i.val)
  let z:=c+d•y
  let v₀:{s:ℝ//0<s}:=⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
  have dd:0<d:=v₀.property
  have one:d≤1:=admitted.1
  let scalar:=max 0 (strength c)
  let α₀:=materialChartPart e α
  let mul₀:=fun s:Fin 4=>scaledMaskedMultiplier α₀ (w:ℝ) u v s
  let menu:=originalPositionMenu Q a unit
  let prof:=fun (s:Fin 4) (q:Model)=>cutTranslatedPacketSlot menu (maskedMomentSlot u v s)
    (h^par.β) ((θ.val,(d,c)),d⁻¹ • (q-c))
  let pref:=fun s:Fin 4=>d^(maskedMomentDegree s-maskedCutDerivativeCount s)*
    (d/(w:ℝ))^(maskedCutDerivativeCount s)
  let term:=fun (s:Fin 4) (q:Model)=>pref s • (mul₀ s q • prof s q)
  let expY:=Real.exp (-(rate/2)*‖y‖^2)
  let val:=fun s:Fin 4=>2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive ν
    (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0
  have prefNN(s):0≤pref s:=mul_nonneg (pow_nonneg dd.le _) (pow_nonneg (div_nonneg dd.le w.property.le) _)
  have prefOne(s):pref s≤1:=mul_le_one₀ (pow_le_one₀ dd.le one)
    (pow_nonneg (div_nonneg dd.le w.property.le) _) (pow_le_one₀ (div_nonneg dd.le w.property.le)
      ((div_le_one w.property).mpr within))
  have scalarNN:0≤scalar:=le_max_left _ _
  have factor(s):pref s*(w:ℝ)^(maskedCutDerivativeCount s)=d^(maskedMomentDegree s):=by
    have cnt:maskedCutDerivativeCount s≤maskedMomentDegree s:=by fin_cases s <;> decide
    dsimp only [pref]
    rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne'),←pow_add,Nat.sub_add_cancel cnt]
  have posScale:Q.radius a d=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have center (q:Model):q-d•(d⁻¹ • (q-c))=c:=by
    rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul]
    abel
  have epos:z∈e.target:=(E₀.equation R i).inside zIn
  have same:F=ᶠ[𝓝 z] scalar • (fun q=>∑s:Fin 4,term s q):=by
    filter_upwards [e.open_target.mem_nhds epos] with q hq
    have hd:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    have buf:(d,c)∈unit.buffer:=by
      change (d,c)∈(E₀.unitPacket R order i a).buffer
      rw [(E₀.unitPacket_cylinder R order i a).1]
      exact hc
    have exactRows:=materialPlanHermitianRead_slots Q a unit α sm test u v hd q (d⁻¹ • (q-c))
      hq (fun _=>by rw [center];exact buf) θ
    dsimp only at exactRows
    rw [posScale,center] at exactRows
    change reachedPositiveHermitianRead Q a unit strength α sm u v d q (d⁻¹ • (q-c)) θ=scalar*_
    rw [reachedPositiveHermitianRead_scale,center,exactRows]
    apply congrArg (scalar*·)
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [term,mul₀,scaledMaskedMultiplier,prof,smul_eq_mul]
    rw [←factor s]
    ring
  have maskAll:=E₀.selected_mask_prices R i w v₀ bumps within siteSmall u v N
  have asmooth:ContDiff ℝ ∞ α₀:=((E₀.amplitude_data R).2.2.1 i).1
  have ms(s):ContDiff ℝ ∞ (mul₀ s):=contDiff_const.mul (maskedMultiplier_smooth α₀ asmooth u v s)
  have gs(s):ContDiff ℝ ∞ (prof s):=(cutTranslatedPacketSlot_regular menu test _ _).comp
    (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul _))
  have ts(s):ContDiff ℝ ∞ (term s):=((ms s).smul (gs s)).const_smul _
  have sumReg:ContDiff ℝ ∞ (fun q=>∑s:Fin 4,term s q):=ContDiff.sum (fun s _=>ts s)
  have single(s):WeightedJetBound N v₀ ({z}:Set Model) (term s) (2^N*maskFee*(val s*expY)):=by
    have raw:=E₀.unit_powered_offset_price R order i a cut rate value positive early par band hp
      admitted test (maskedMomentSlot u v s) N c hc θ y
    have gh:WeightedJetBound N v₀ ({z}:Set Model) (prof s) (val s*expY):=by
      refine ⟨(mul_nonneg (pow_nonneg dd.le 0) (norm_nonneg _)).trans (raw 0 (Nat.zero_le _)),?_⟩
      intro k hk t ht
      have eq:t=z:=Set.mem_singleton_iff.mp ht
      subst t
      exact raw k hk
    have mh:WeightedJetBound N v₀ ({z}:Set Model) (mul₀ s) maskFee:=
      ⟨(maskAll s).1,fun k hk t ht=>(maskAll s).2 k hk t (by
        rw [Set.mem_singleton_iff.mp ht];exact zIn)⟩
    have both:=weighted_jet_scalar_product (mul₀ s) (prof s) isOpen_univ (ms s).contDiffOn
      (gs s).contDiffOn (subset_univ ({z}:Set Model)) v₀ N mh gh
    have scaled:=weighted_jet_fixed_scalar (fun t=>mul₀ s t • prof s t) isOpen_univ
      ((ms s).smul (gs s)).contDiffOn (subset_univ ({z}:Set Model)) v₀ N both (pref s)
    have upper:|pref s|*(2^N*maskFee*(val s*expY))≤2^N*maskFee*(val s*expY):=by
      rw [abs_of_nonneg (prefNN s)]
      exact mul_le_of_le_one_left both.1 (prefOne s)
    exact ⟨scaled.1.trans upper,fun k hk t ht=>(scaled.2 k hk t ht).trans upper⟩
  intro k hk
  have sumEstimate:d^k*‖iteratedFDeriv ℝ k (fun q=>∑s:Fin 4,term s q) z‖≤price*expY:=by
    rw [iteratedFDeriv_sum_apply (fun s _=>(ts s).contDiffAt.of_le (by simp))]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg dd.le k)).trans
    rw [Finset.mul_sum]
    change _≤(∑s:Fin 4,2^N*maskFee*val s)*expY
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _=>((single s).2 k hk z (Set.mem_singleton z)).trans_eq (by ring)
  have intensity:0≤h^x:=Real.rpow_nonneg hp.le _
  have native:h^x=d^2:=(Real.sq_sqrt intensity).symm
  rw [native,pow_two,mul_pow,mul_assoc,(same.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (sumReg.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_nonneg scalarNN]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg dd.le k)
  calc
    _=scalar*(d^k*‖iteratedFDeriv ℝ k (fun q=>∑s:Fin 4,term s q) z‖):=by ring
    _≤scalar*(price*expY):=mul_le_mul_of_nonneg_left sumEstimate scalarNN
    _=_:=by ring

/-- All spatial observer jets of the full finite positive positions
are compared to the intrinsic shared Taylor stages at the supplied amplitude. -/
theorem ReachedGaussianPartition.admitted_positive_band_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤1→
      (∀i a,E₀.admitsBand R order P x h₀ i a)→
      (∀i a z,z∈K i→0≤E₀.actualStrength R order p C i a (Real.sqrt (h₀^x)) z)→
      ∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages K J q
  obtain ⟨B,positive,receipt⟩:=E₀.admitted_shared_plan_remainder R order p C P band J q
  refine ⟨B,positive,?_⟩
  intro h₀ hh hd adm strength i b₀ b₁ O diff
  let d:=Real.sqrt (h₀^x)
  let u:=nativeSlotBasis n b₀
  let v:=nativeSlotBasis n b₁
  let α:=E₀.amplitude R i
  let e:=site.chart (owner i.val)
  let sm:=((E₀.amplitude_data R).1 i).1
  let coeff:=fun (j:Fin(p+1))=>(stages j.val).coefficient R E₀ order j.val C i
  let term (j:Fin(p+1)) (a:Fin (R i.val).packet.count):=bandHermitianMean (G i) P band a (coeff j a) α sm u v d
  let target:=fun z:Model=>∑j:Fin(p+1),d^j.val*∑l∈Finset.range(q+4+1),d^l*
    chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
  let approximate:=fun z:Model=>(∑j:Fin(p+1),d^j.val*∑a,term j a z)-target z
  have same:EqOn diff approximate O:=by
    intro z hz
    change (∑a,E₀.positiveBandMean R order p C P band i a u v d z)-target z=_
    apply congrArg (·-target z)
    calc
      _ = ∑a,∑j:Fin(p+1),d^j.val*term j a z:=Finset.sum_congr rfl (fun a _=>
        (E₀.positiveBandMean_admitted R order p C P band i a h₀ hh (adm i a)
          (strength i a) z hz u v b₀).2)
      _ = _:=by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have paid:=receipt h₀ hh hd adm i b₀ b₁
  refine ⟨paid.1.congr same,?_⟩
  intro z hz k hk
  have germ:diff=ᶠ[𝓝 z] approximate:=eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) same
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact paid.2 z hz k hk




/-- Price both finite geometric tests. The same price serves both bands
and every Taylor stage in these fixed material rooms. -/

private def ReachedGaussianPartition.bandRoomPrice (order:ℕ)
    (key:Σi:↥E₀.labels,Fin (R i.val).packet.count) : ℝ :=
  let G:=E₀.gaussian R order key.1
  max (((G.plan key.2).tube.cap)⁻¹) ((2*materialCutoffBound G key.2)/(E₀.width key.1.val))

private def ReachedGaussianPartition.finiteBandPrices (order:ℕ) : Finset ℝ :=
  insert 1 (Finset.univ.image (E₀.bandRoomPrice R order))

def ReachedGaussianPartition.bandGeometryPrice (order:ℕ) : ℝ :=
  (E₀.finiteBandPrices R order).max' ⟨1,Finset.mem_insert_self _ _⟩

theorem ReachedGaussianPartition.bandGeometryPrice_le {order:ℕ} {budget:ℝ} (one:1≤budget)
    (caps:∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      (((E₀.gaussian R order i).plan a).tube.cap)⁻¹≤budget)
    (offsets:∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      (2*materialCutoffBound (E₀.gaussian R order i) a)/(E₀.width i.val)≤budget) :
    E₀.bandGeometryPrice R order≤budget := by
  apply Finset.max'_le
  intro cost has
  change cost∈insert 1 (Finset.univ.image (E₀.bandRoomPrice R order)) at has
  rcases Finset.mem_insert.mp has with h|h
  · rcases h with rfl
    exact one
  · obtain ⟨⟨i,a⟩,_,rfl⟩:=Finset.mem_image.mp h
    exact max_le (caps i a) (offsets i a)

theorem ReachedGaussianPartition.bandGeometryPrice_spec (order:ℕ) :
    0<E₀.bandGeometryPrice R order ∧ ∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      let G:=E₀.gaussian R order i
      ((G.plan a).tube.cap)⁻¹≤E₀.bandGeometryPrice R order ∧
        (2*materialCutoffBound G a)/(E₀.width i.val)≤E₀.bandGeometryPrice R order := by
  classical
  let total:=E₀.finiteBandPrices R order
  have low:1≤E₀.bandGeometryPrice R order:=Finset.le_max' total 1 (Finset.mem_insert_self _ _)
  refine ⟨zero_lt_one.trans_le low,?_⟩
  intro i a G
  let key:Σj:↥E₀.labels,Fin (R j.val).packet.count:=⟨i,a⟩
  have h:E₀.bandRoomPrice R order key≤E₀.bandGeometryPrice R order:=
    Finset.le_max' total _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ key)))
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩


/-- On the chosen finite partition the two geometric costs are at most
eight divided by the originally supplied source radius. All angular
labels share that estimate independently of their number. -/
theorem ReachedGaussianPartition.band_geometry_on_original_balls (order:ℕ)
    (kept:E₀.width=(fun x=>(R x).radius/2))
    (collars:∀i:↥E₀.labels,Metric.closedBall (R i.val).center (2*(R i.val).radius)
      ⊆CenteredGaussianMenu.sourceInterior site (owner i.val)) :
    let G:=E₀.gaussian R order
    ∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      ((G i).plan a).tube.cap=(R i.val).radius/8 ∧
      materialCutoffBound (G i) a≤2 ∧
      (2*materialCutoffBound (G i) a)/(E₀.width i.val)≤8/(R i.val).radius := by
  intro G i a
  let room:=R i.val
  have tube:=room.ground.plan_tube_cap (site:=site) (i:=owner i.val) room.positive room.source (collars i) a
  have cut:materialCutoffBound (G i) a≤2:=by
    apply materialCutoffBound_le (G i) a (by norm_num)
    intro v hv
    have full:=room.ground.cutSupport hv
    simpa only [Metric.mem_closedBall,dist_zero_right] using full
  refine ⟨tube,cut,?_⟩
  have w:E₀.width i.val=room.radius/2:=congrFun kept i.val
  rw [w]
  apply (div_le_div_iff₀ (half_pos room.positive) room.positive).mpr
  nlinarith only [mul_le_mul_of_nonneg_right cut room.positive.le]

/-- In an enlarged feedback room of radius at least
`b * h^(x/2-β-extra) / 4`, the original source threshold pays
`h^extra` once. The estimate is evaluated at the amplitude already
belonging to the state. -/
theorem ReachedGaussianPartition.admitsBand_on_feedback_balls (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x h₀ b extra:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (hb:0<b) (he:0<extra) (paid:h₀≤fixedSourceThreshold 32 extra b)
    (kept:E₀.width=(fun x=>(R x).radius/2))
    (collars:∀i:↥E₀.labels,closedBall (R i.val).center (2*(R i.val).radius)
      ⊆CenteredGaussianMenu.sourceInterior site (owner i.val))
    (roomFloor:∀i:↥E₀.labels,b*h₀^(x/2-P.β-extra)/4≤(R i.val).radius) :
    Real.sqrt (h₀^x)≤1 ∧ ∀i a,E₀.admitsBand R order P x h₀ i a := by
  have threshold:=fixedSourceThreshold_spec (by norm_num:0≤(32:ℝ)) he hb
  have hOne:h₀≤1:=paid.trans threshold.2.1.le
  have cash:h₀^extra*32≤b:=by
    simpa only [one_mul,pow_one] using threshold.2.2 h₀ 1 hh paid one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have flight:0<x/2-P.β:=by have :=P.growing_radius_exponent band; linarith
  have eqPow:h₀^(x/2-P.β-extra)*h₀^extra=h₀^(x/2-P.β):=by
    rw [←Real.rpow_add hh]
    congr 1
    ring
  have small:Real.sqrt (h₀^x)≤h₀^(x/2-P.β):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    apply Real.rpow_le_rpow_of_exponent_ge hh hOne
    linarith only [P.beta_pos]
  have done:=small.trans (Real.rpow_le_one hh.le hOne flight.le)
  refine ⟨done,?_⟩
  intro i a
  have radius:8*h₀^(x/2-P.β)≤(R i.val).radius:=by
    have price:=mul_le_mul_of_nonneg_left cash (Real.rpow_nonneg hh.le (x/2-P.β-extra))
    rw [←mul_assoc,eqPow] at price
    nlinarith only [price,roomFloor i]
  obtain ⟨tube,cut,_⟩:=E₀.band_geometry_on_original_balls R order kept collars i a
  have native:h₀^(x/2-P.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by rw [tube]; linarith only [radius]
  have offset:=mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg hh.le (x/2-P.β))
  have width:=congrFun kept i.val
  refine ⟨done,small.trans native,native,?_⟩
  rw [width]
  nlinarith only [offset,radius]

/-- A single original fixed-source threshold suffices for both physical
widths. A previously purchased upper bound may be used in place of the
attained price. -/
theorem ReachedGaussianPartition.admitsBand_of_fixed_threshold (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {budget h₀:ℝ} (hh:0<h₀)
    (upper:E₀.bandGeometryPrice R order≤budget)
    (paid:h₀≤fixedSourceThreshold budget (blockExponent stage/2-P.β) 1) :
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
      Real.sqrt (h₀^x)≤1 ∧ ∀i a,E₀.admitsBand R order P x h₀ i a := by
  let gain:=blockExponent stage/2-P.β
  have pos:0<gain:=by
    have gap:=P.growing_radius_exponent (Or.inl rfl:blockExponent stage=blockExponent stage ∨ blockExponent stage=blockExponent stage+2*P.β)
    dsimp [gain]
    linarith
  obtain ⟨cost,prices⟩:=E₀.bandGeometryPrice_spec R order
  have spec:=fixedSourceThreshold_spec (cost.le.trans upper) pos (by norm_num:0<(1:ℝ))
  have hOne:h₀≤1:=paid.trans spec.2.1.le
  have cash:h₀^gain*budget≤1:=by
    simpa only [one_mul,pow_one] using spec.2.2 h₀ 1 hh paid one_pos le_rfl 1 le_rfl budget (cost.le.trans upper) le_rfl
  intro x band
  have expo:blockExponent stage≤x:=by rcases band with rfl|rfl <;> linarith only [P.beta_pos]
  have rootEq:Real.sqrt (h₀^x)=h₀^(x/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have dsmall:Real.sqrt (h₀^x)≤h₀^gain:=by
    rw [rootEq]
    apply Real.rpow_le_rpow_of_exponent_ge hh hOne
    dsimp [gain]
    linarith only [expo,P.beta_pos]
  have dOne:=dsmall.trans (Real.rpow_le_one hh.le hOne pos.le)
  have rs:h₀^(x/2-P.β)≤h₀^gain:=
    Real.rpow_le_rpow_of_exponent_ge hh hOne (by dsimp [gain]; linarith only [expo])
  refine ⟨dOne,?_⟩
  intro i a
  let G:=E₀.gaussian R order i
  let tube:=(G.plan a).tube.cap
  let L:=materialCutoffBound G a
  let width:=E₀.width i.val
  have ht:0<tube:=(G.plan a).tube.positive
  have hw:0<width:=(E₀.buffer i.val).1
  have nonneg:0≤h₀^gain:=Real.rpow_nonneg hh.le _
  have scale:h₀^gain≤tube:=by
    have h:=((mul_le_mul_of_nonneg_left ((prices i a).1.trans upper) nonneg).trans cash)
    change h₀^gain*tube⁻¹≤1 at h
    rw [←div_eq_mul_inv] at h
    simpa only [one_mul] using (div_le_iff₀ ht).mp h
  have collar:h₀^gain*L≤width/2:=by
    have h:=((mul_le_mul_of_nonneg_left ((prices i a).2.trans upper) nonneg).trans cash)
    change h₀^gain*(2*L/width)≤1 at h
    rw [←mul_div_assoc] at h
    have value:=(div_le_iff₀ hw).mp h
    nlinarith only [value]
  exact ⟨dOne,dsmall.trans scale,rs.trans scale,
    (mul_le_mul_of_nonneg_right rs (zero_le_one.trans (materialCutoffBound_one G a))).trans collar⟩

/-- Original positions from both bands at the given amplitude, with all
observer derivatives and the shared material Taylor coefficients.
The two purchases are made for the installation geometry and for the
positive solved density on the same finite bodies. -/
theorem ReachedGaussianPartition.fixed_source_positive_band_remainder (order p stage J q:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    ∃B>0,∀(loss prior:Fin p→ℝ) (m L₀ s budget h₀:ℝ),0<m→0<L₀→0<s→0<h₀→(∀j,0≤prior j)→
      (∀j:Fin p,loss j+s≤((j.val+1:ℕ):ℝ)*blockExponent stage/2)→
      (∀i a (z:(E₀.equation R i).domain),z.val∈K i→m≤(stages 0).intensities R E₀ 0 C i z
        ((G i).labels z a).1 ((G i).labels z a).2)→
      (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀)→
      (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤prior j*h₀^(-loss j))→
      E₀.bandGeometryPrice R order≤budget→
      h₀≤min (fixedSourceThreshold budget (blockExponent stage/2-P.β) 1)
        (fixedSourceThreshold (L₀*∑j,prior j) s (m/2))→
      ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β,
      ∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G stages K
  obtain ⟨lo,lpos,low⟩:=E₀.admitted_positive_band_remainder R order p C P (Or.inl rfl) J q
  obtain ⟨hi,hpos,high⟩:=E₀.admitted_positive_band_remainder R order p C P (Or.inr rfl) J q
  refine ⟨max lo hi,lpos.trans_le (le_max_left _ _),?_⟩
  intro loss prior m L₀ s budget h₀ hm hL hs hh nn gap leading response history geometry entry x band
  obtain ⟨done,adm⟩:=E₀.admitsBand_of_fixed_threshold R order P hh geometry (entry.trans (min_le_left _ _)) x band
  have paid:=E₀.positive_at_fixed_source_threshold R order p stage C P loss prior hm hL hs hh nn gap leading
    response history (entry.trans (min_le_right _ _)) x band
  have strength (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:Model) (hz:z∈K i):
      0≤E₀.actualStrength R order p C i a (Real.sqrt (h₀^x)) z:=by
    let center:(E₀.equation R i).domain:=⟨z,((E₀.buffer i.val).2 hz).1⟩
    have lower:=paid (Real.sqrt (h₀^x)) ⟨Real.sqrt_nonneg _,le_rfl⟩ i a center hz
    rw [E₀.actualStrength_eq R order p C i a _ center]
    exact (half_pos hm).le.trans lower
  intro i p₀ p₁ O diff
  rcases band with ex|ex
  · subst x
    obtain ⟨reg,bd⟩:=low h₀ hh done adm strength i p₀ p₁
    exact ⟨reg,fun z hz k hk=>(bd z hz k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hh.le _))⟩
  · subst x
    obtain ⟨reg,bd⟩:=high h₀ hh done adm strength i p₀ p₁
    exact ⟨reg,fun z hz k hk=>(bd z hz k hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hh.le _))⟩

/-- Finitely many genuine labels admit a common positive cap. This
specialization recovers the qualitative interfaces from the fixed
width estimates, including when the set of material rooms is empty. -/
private theorem ReachedGaussianPartition.common_admitted_band (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let ν:=2*P.β/x
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) ν
      (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀i a,η≤((Q i).plan a).cap) ∧
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i a,E₀.admitsBand R order P x h₀ i a := by
  classical
  intro G ν Q
  let cap (i:↥E₀.labels) (a:Fin (R i.val).packet.count):=
    min (materialTrackCap (E₀.width i.val) (materialCutoffBound (G i) a) ν) ((Q i).plan a).cap
  have pos (i:↥E₀.labels) (a:Fin (R i.val).packet.count):0<cap i a:=
    lt_min (materialTrackCap_positive (E₀.buffer i.val).1 (zero_lt_one.trans_le (materialCutoffBound_one (G i) a)))
      ((Q i).plan a).positive
  have allCaps:∀ᶠ d:ℝ in 𝓝[>] 0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),d<cap i a:=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (pos i a)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,all⟩:=((self_mem_nhdsWithin:∀ᶠ d:ℝ in 𝓝[>] 0,0<d).and allCaps).exists
  let η:=min 1 δ
  have below (i:↥E₀.labels) (a:Fin (R i.val).packet.count):η≤cap i a:=(min_le_right _ _).trans (all i a).le
  refine ⟨η,lt_min one_pos hδ,min_le_left _ _,fun i a=>(below i a).trans (min_le_right _ _),?_⟩
  intro h₀ hh hd i a
  exact (E₀.admitsBand_iff R order P band hh i a).mpr (le_min_iff.mp (hd.trans (below i a)))

/-- Every retained room, Taylor stage and native matrix entry uses one
physical width. The estimate compares the integrated, amplitude-weighted
positions with the intrinsic tensor fields from the same global recursion.
The observation order is chosen after the common positive width threshold. -/
theorem ReachedGaussianPartition.sharedTargets_plan_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let coeff:=fun (i:↥E₀.labels) (j:Fin(p+1))=>(stages j.val).coefficient R E₀ order j.val C i
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) (2*P.β/x)
      (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀i a,η≤((Q i).plan a).cap) ∧
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let d:=Real.sqrt (h₀^x)
      let u:=nativeSlotBasis n p₀
      let v:=nativeSlotBasis n p₁
      let α:=E₀.amplitude R i
      let e:=site.chart (owner i.val)
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let field:=fun z:Model=>∑j:Fin(p+1),d^j.val*
        ∑a,bandHermitianMean (G i) P band a (coeff i j a) α ((E₀.amplitude_data R).1 i).1 u v d z
      let target:=fun z:Model=>∑j:Fin(p+1),d^j.val*∑s∈Finset.range(q+4+1),d^s*
        chartTensorField e ((stages j.val).contribution R E₀ order j.val s C i).val z u v
      ContDiffOn ℝ J (field-target) O ∧ ∀z∈O,∀k≤J,
        ‖iteratedFDeriv ℝ k (field-target) z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G stages coeff Q
  obtain ⟨η,positive,one,plans,admitted⟩:=E₀.common_admitted_band R order P band
  refine ⟨η,positive,one,plans,?_⟩
  intro J q
  obtain ⟨B,hB,price⟩:=E₀.admitted_shared_plan_remainder R order p C P band J q
  exact ⟨B,hB,fun h₀ hh hd=>price h₀ hh (hd.trans one) (admitted h₀ hh hd)⟩


/-- The signed stage integrals used in the Taylor proof equal the
mean of one physically placed position pair, weighted by the square
root of the total positive intensity. On the offset support the
translated center lies in the original collar and the positive part
equals the original solved intensity there. -/
theorem ReachedGaussianPartition.positiveBandMean_eq (order p:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤(Q.plan a).cap ∧ ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
      let d:=Real.sqrt (h₀^x)
      let strength:=E₀.actualStrength R order p C i a d
      (∀z∈K,0≤strength z)→∀z∈ball (R i.val).center (E₀.width i.val/2),∀(u v:Model) (test:Fin n),
        (∀y:Model,(Q.radius a d)•y∈tsupport (Q.menu a).cutoff→z-d•y∈K ∧
          max 0 (strength (z-d•y))=strength (z-d•y)) ∧
        E₀.positiveBandMean R order p C P band i a u v d z=
          ∑j:Fin(p+1),d^j.val*bandHermitianMean G P band a ((stages j.val).coefficient R E₀ order j.val C i a)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z := by
  intro G stages K Q
  obtain ⟨η,hη,_,native,admitted⟩:=E₀.common_admitted_band R order P band
  exact ⟨η,hη,native i a,fun h₀ hh hd=>E₀.positiveBandMean_admitted R order p C P band i a h₀ hh (admitted h₀ hh hd i a)⟩


/-- The solved positive amplitudes have the full observer Taylor
estimate once the original zeroth density is positive on the actual
collars. Equality with the signed calculation is established on an
open room before taking any spatial derivative. -/
theorem ReachedGaussianPartition.positive_band_observation_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→0<(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃η>0,η≤1 ∧ ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages K initial
  obtain ⟨v,hv,one,_,admitted⟩:=E₀.common_admitted_band R order P band
  obtain ⟨w,hw,_,_,funded⟩:=E₀.sharedTargets_positive_of_initial R order C initial p
  refine ⟨min v w,lt_min hv hw,(min_le_left _ _).trans one,?_⟩
  intro J q
  obtain ⟨B,pos,price⟩:=E₀.admitted_positive_band_remainder R order p C P band J q
  refine ⟨B,pos,?_⟩
  intro h₀ hh hd
  let d:=Real.sqrt (h₀^x)
  apply price h₀ hh (hd.trans ((min_le_left _ _).trans one)) (admitted h₀ hh (hd.trans (min_le_left _ _)))
  intro i a z hz
  let ξ:(E₀.equation R i).domain:=⟨z,((E₀.buffer i.val).2 hz).1⟩
  rw [E₀.actualStrength_eq R order p C i a d ξ]
  exact (funded d ⟨Real.sqrt_nonneg _,hd.trans (min_le_right _ _)⟩ i a ξ hz).le

end ReachedPhysicalCoefficients

#print axioms ReachedGaussianPartition.admitsBand_on_feedback_balls
#print axioms exists_reached_gaussian_partition_with_width
#print axioms ReachedGaussianPartition.fixed_source_positive_band_remainder
#print axioms ReachedGaussianPartition.admitsBand_of_fixed_threshold
#print axioms ReachedGaussianPartition.admitted_positive_band_remainder
#print axioms ReachedGaussianTarget.admitted_plan_rows
#print axioms ReachedGaussianTarget.admitted_plan_rows_at_floor
#print axioms ReachedGaussianTarget.coefficient_sheet_damping
#print axioms power_spatial_jet_on_slab_at_floor
#print axioms ReachedGaussianTarget.coefficient_material_slab
#print axioms ReachedGaussianPartition.band_plan_admission
#print axioms ReachedGaussianPartition.band_stage_offset_buffer
#print axioms ReachedGaussianTarget.coefficient_full_width_jet_price
#print axioms ReachedGaussianPartition.positive_band_observation_remainder
#print axioms ReachedGaussianPartition.positiveBandMean_eq
section PurchasedFlightSource
open scoped NNReal
open CriticalEmbedding.NewBatch09 Endpoint GaussianPrimary MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Upgrade
  Convergence Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare Model} {basis₀:Basis (Fin n) ℝ Model} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ Model} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation "preparedᶠ" i y start => alignNativeWindow ({start with t:=τ,eOld:=cap}:Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "fundedᶠ" i y start => workAt i (preparedᶠ i y start) (fun _=>fund) (fun _=>pulseWidth)
local notation "roomBaseᶠ" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "frameᶠ" a i w => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) (w).point
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)
local notation "stampᶠ" c e x => ((extChartAt IM c) x,centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x,
  nominalPulseRepresentative ((pulseWidth:ℝ)⁻¹*innerData.pulsePhase x))
local notation "kernelᶠ" e x => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
  (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,speed x)


/-- The unnormalised Haar mass of one purchased angular anchor. -/
def OriginalTerminalTemplates.Anchors.anchorSheetMass {i:«ι»} (key:anchors.Label i true) : ℝ :=
  let adr:=anchors.frozen key
  let sheet:=adr.haarSheet (registry:=book)
  let arity:=adr.haarArity (registry:=book)
  (laws i sheet arity).real (bodies i sheet arity)

/-- The bound is chosen before the active subset, its observations and all
band widths. It includes the inverse masses used in the unused factors of
the common product law. -/
def OriginalTerminalTemplates.Anchors.productMassBase : ℝ :=
  1+∑i:«ι»,∑l:anchors.Label i true,max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹

def OriginalTerminalTemplates.Anchors.productMassFee : ℝ :=
  anchors.productMassBase^(∑i:«ι»,Fintype.card (anchors.Label i true))

theorem OriginalTerminalTemplates.Anchors.productMassBase_spec :
    1≤anchors.productMassBase ∧ ∀i,∀l:anchors.Label i true,
      anchors.anchorSheetMass l≤anchors.productMassBase ∧ (anchors.anchorSheetMass l)⁻¹≤anchors.productMassBase := by
  classical
  let weight:=fun (i:«ι») (l:anchors.Label i true)=>max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹
  have nn (i:«ι») (l:anchors.Label i true) : 0≤weight i l :=
    (ENNReal.toReal_nonneg : 0≤anchors.anchorSheetMass l).trans (le_max_left _ _)
  have each (i:«ι») : 0≤∑l,weight i l := Finset.sum_nonneg (fun l _=>nn i l)
  have total:0≤∑i:«ι»,∑l,weight i l:=Finset.sum_nonneg (fun i _=>each i)
  have cap:anchors.productMassBase=1+∑i:«ι»,∑l,weight i l:=rfl
  rw [cap]
  refine ⟨by linarith,?_⟩
  intro i l
  have one:=Finset.single_le_sum (f:=weight i) (fun l _=>nn i l) (Finset.mem_univ l)
  have two:=Finset.single_le_sum (f:=fun i=>∑l,weight i l) (fun i _=>each i) (Finset.mem_univ i)
  have bd:weight i l≤1+∑i:«ι»,∑l,weight i l:=by linarith
  exact ⟨(le_max_left _ _).trans bd,(le_max_right _ _).trans bd⟩

theorem OriginalTerminalTemplates.Anchors.productMassFee_one : 1≤anchors.productMassFee :=
  one_le_pow₀ anchors.productMassBase_spec.1 _

/-- Both the law used by the physical offset integral and the scalar
multiplying the selected intensity are controlled by the same finite book. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source)
    (stamp:HeldChartMark Model (n/20)) (ker:Set (Old x))
    (frame:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
    {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {y:Model}
    {N:NormalMeanChart Vg qFrame F e σ} {packet:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp ker frame packet)
    (haar:∀j,(laws i (packet.sheet j) (packet.arity j)).IsAddHaarMeasure)
    (compact:∀j,IsCompact (bodies i (packet.sheet j) (packet.arity j))) :
    (compactMaterialHaar packet.commonBody packet.commonHaar).real univ≤anchors.productMassFee ∧
      ∀j,(packet.density j:ℝ)≤anchors.productMassFee := by
  classical
  let mass:=fun j:Fin packet.count=>(laws i (packet.sheet j) (packet.arity j)).real
    (bodies i (packet.sheet j) (packet.arity j))
  have equal (j:Fin packet.count) : mass j=anchors.anchorSheetMass (menu.index j).val:=by
    dsimp only [mass,OriginalTerminalTemplates.Anchors.anchorSheetMass]
    rw [menu.sheet_eq j,menu.arity_eq j]
  let base:=anchors.productMassBase
  have cap:=anchors.productMassBase_spec
  have bf (s:Finset (Fin packet.count)) (f:Fin packet.count→ℝ) (pos:∀j,0≤f j) (bd:∀j,f j≤base) :
      ∏j∈s,f j≤anchors.productMassFee:=by
    calc
      _ ≤ ∏_j∈s,base := Finset.prod_le_prod (fun j _=>pos j) (fun j _=>bd j)
      _ = base^s.card := by simp
      _ ≤ _ := pow_le_pow_right₀ cap.1 ((Finset.card_le_univ s).trans (by
        simpa only [Fintype.card_fin] using menu.count_uniform anchors hx stamp ker frame))
  obtain ⟨whole,scales⟩:=packet.product_masses haar compact
  refine ⟨whole.le.trans (bf Finset.univ mass (fun _=>ENNReal.toReal_nonneg) (fun j=>?_)),?_⟩
  · exact (equal j).le.trans (cap.2 i (menu.index j).val).1
  · intro j
    apply (scales j).le.trans (bf (Finset.univ.erase j) (fun k=>(mass k)⁻¹)
      (fun _=>inv_nonneg.mpr ENNReal.toReal_nonneg) (fun k=>?_))
    rw [equal k]
    exact (cap.2 i (menu.index k).val).2

include hh rawSmooth in
/-- Buy one source program at the coarser flight radius. Its original
chart, full Haar menu, low-order kernel and spatial estimates serve
both physical wavelengths. The amplitude ceiling and the raw jet fee
are fixed before the incoming state or any material label is given. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_flight_program (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (keepFloor:Bool:=false) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:stateᶠ) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m₁ returns) state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      state.amplitude≤entry →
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
      let w₀ := fundedᶠ i (centers i) start
      let V := w₀.point ⁻¹' roomBaseᶠ a
      let w := workingShapeWindow w₀ V V
      let frame := frameᶠ a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ xm:M,∀ hx:xm∈(extChartAt IM (chart i)).source,
      centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target →
      (extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm →
      OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
        (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
        (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) →
      let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ i a (centers i) y
      let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
      _root_.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
      let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (laws i) (bodies i) r xm,
        R.center=y ∧ R.radius=t/4 ∧ R.packet.window=Metric.ball y t ∧
        R.normal.row y=field y ∧ fderiv ℝ R.normal.row y=fderiv ℝ field y ∧
        Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site i ∧
        (∀ (x:ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          8*state.amplitude^(x/2-par.β)≤R.radius) ∧
        ∃ menu:anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
          (kernelᶠ terminalWidth xm : Set (Old xm)) (seeds.basis a) R.packet,
          Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
          ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
            (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
          W.domain=R.packet.window ∧ (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
            WeightedJetBound J bslow Z (R.packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
          R.packet.PolynomialGaussianBounds r rate gaussianValue ∧
          (∀ (bslow:{u:ℝ//0<u}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
            R.packet.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
              (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) ∧
          ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀l,(R.packet.density l:ℝ)≤anchors.productMassFee) ∧
          R.active⊆site.obs i ∧ ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
            R.packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
              ⟨Real.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              scalar (unit:ℝ) (keepFloor:=keepFloor)) ∧ R.ground.cut=physicalGroundCutoff n := by
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,chooseRaw⟩:=anchors.first_gaussian_material_and_coefficient_prices (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,hpJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,use⟩:=
    chooseRaw stage m₁ K δread tol η b hη ηle hb enough hhalf hread bought
  have thresh:=fixedSourceThreshold_spec (by norm_num:0≤(32:ℝ)) par.eta_pos hb
  refine ⟨pJ,hpJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow
  refine ⟨oneSlow,unit,min entry (fixedSourceThreshold 32 par.η b),lt_min he thresh.1,?_⟩
  intro a ha centers start small state low standard highOrder exp paid i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast near phase wavelength site t source
  have budget:=le_min_iff.mp paid
  let coarse:=blockExponent stage
  obtain ⟨ht,N,aff,stress,metN,val,der,P,window,original,graph,menu,receipt,W,observed,same,sign,rawJet,damping,joint,pricePlan⟩:=
    use a ha centers start small state low standard highOrder exp budget.1 columns normals y hy
      xm hx atChart atPoint nodes near par coarse par.η (Or.inl rfl) par.eta_pos.le (by linarith only [par.eta_pos])
  have size:(1+b)*Real.sqrt (state.amplitude^(coarse-2*par.β-2*par.η))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  rw [size] at ht window observed rawJet joint
  have chartBack:(site.chart i).symm y=xm:=by
    change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y)=xm
    exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y)) (charts i)).trans atPoint
  have sourceBall:Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
    observed_flight_ball_source site chart charts buy i ht observed
  let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
    menu.radius original (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window sourceBall
    (fun z hz=>sign z (by rwa [same]))
  have cash:state.amplitude^par.η*32≤b:=by
    simpa only [one_mul,pow_one] using
      thresh.2.2 state.amplitude 1 state.positive budget.2 one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have prices (x:ℝ) (band:x=coarse ∨ x=coarse+2*par.β):8*state.amplitude^(x/2-par.β)≤t/4:=by
    have cmp:coarse≤x:=by rcases band with h|h <;> rw [h] <;> linarith only [par.beta_pos]
    have smaller:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show coarse/2-par.β≤x/2-par.β by linarith)
    have prod:state.amplitude^(coarse/2-par.β-par.η)*state.amplitude^par.η=state.amplitude^(coarse/2-par.β):=by
      rw [←Real.rpow_add state.positive]
      congr 1
      ring
    have scaled:=mul_le_mul_of_nonneg_left cash
      (Real.rpow_nonneg state.positive.le (coarse/2-par.β-par.η))
    rw [←mul_assoc,prod] at scaled
    change 8*state.amplitude^(x/2-par.β)≤(1+b)*state.amplitude^(coarse/2-par.β-par.η)/4
    nlinarith only [scaled,smaller,Real.rpow_nonneg state.positive.le (coarse/2-par.β-par.η)]
  have collar:Metric.closedBall y (2*(t/4))⊆CenteredGaussianMenu.sourceInterior site i:=by
    rwa [show 2*(t/4)=t/2 by ring]
  have activeObs:room.active⊆site.obs i:=by
    intro z hz
    have inside:z∈Metric.closedBall y (2*t):=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
    exact (observed inside).1
  have earlyAt : P.PolynomialGaussianBounds r rate gaussianValue :=
    (congrArg (fun radius=>P.PolynomialGaussianBounds radius rate gaussianValue) menu.radius).mp damping
  exact ⟨room,rfl,rfl,window,val,der,collar,prices,menu,receipt,W,same,rawJet,earlyAt,joint,
    menu.product_mass_bounds anchors hx _ _ _ room.haar room.compact,activeObs,
    pricePlan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wavelength,rfl⟩

include hh rawSmooth in
/-- On the reached measured run, choose all original rooms once and form
one finite square partition. Every angular label of both frequency bands
uses that partition, and every retained template keeps its spatial fee. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_partition (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (keepFloor:Bool:=false) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
      (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot:M→M,(∀ xm,slot xm∈rooms.centers) ∧ ∀ centers:«ι»→Model,
      ∃ small:(terminalWidth:ℝ)≤1,∃ caps:ℕ→ℝ,
      (∀k,0<caps k ∧ caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state:stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
        ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
        let own:=fun xm:M=>rooms.chart (slot xm)
        ∃ centersOn:M→Model,∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun xm=>(R xm).radius/2) ∧
          E₀.PhysicalBumps R (t/128) ∧
          (∀J₀ o,∃positive:0<t/128,∀i:↥E₀.labels,
            WeightedJetBound J₀ (⟨t/128,positive⟩:{s:ℝ//0<s}) (site.obs o)
              ((E₀.amplitude R i) ∘ ((site.chart o).symm:Model→M))
              (materialNativeAmplitudePrice atlas geometry J₀)) ∧
          (∀ (H₁:ReachedGaussianTarget R E₀) (order k:ℕ) (scalar₀:ℝ) (i:↥E₀.labels)
              (v:{s:ℝ//0<s}),(v:ℝ)≤2*t → ∀Z⊆(E₀.equation R i).domain,∀ targetFee:ℝ,
              WeightedJetBound J v Z (H₁.chartRead i) targetFee → ∀l:Fin (R i.val).packet.count,
              WeightedJetBound J v Z (H₁.densityRead R E₀ order k scalar₀ i l)
                (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ Vg) n
                   (∑j:«ι»,Fintype.card (anchors.Label j true))
                   (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1)
                   (γ/2) (half_pos hγ) J*slow^J)*max ‖if k=0 then scalar₀ else 0‖ targetFee)) ∧
          (∀ xm,(R xm).center=centersOn xm ∧ (R xm).radius=t/4 ∧ (R xm).packet.window=Metric.ball (centersOn xm) t ∧
              (R xm).ground.cut=physicalGroundCutoff n) ∧
          (∀(order:ℕ) (x:ℝ),(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            Real.sqrt (state.amplitude^x)≤1 ∧ ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
          (((blocks.block stage).grade=Checks.outputGrade (blockExponent stage)) →
            ∀ (order:ℕ) (i:↥E₀.labels),let N:=E₀.equation R i;let A:=E₀.cover R i;let G:=E₀.gaussian R order i
              let v:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              ForcingJet J v N.domain (N.domain∩site.obs (own i.val))
                (N.materialMeanDifference A (E₀.table R order i) site.demand scalar 0) (unit:ℝ) ∧
              ∀ (a:Fin (R i.val).packet.count) (z:N.domain),
                0<(E₀.sharedTargets R order scalar 0).intensities R E₀ 0 scalar i z
                  (G.labels z a).1 (G.labels z a).2) ∧
          ∀xm:M,let a:=slot xm;let i:=own xm;let y:=centersOn xm
            let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names)
              (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a (centers i) y
            let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
              (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
            ∃ hx:xm∈(extChartAt IM (chart i)).source,
              ∃ menu:anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
                (kernelᶠ terminalWidth xm:Set (Old xm)) (seeds.basis a) (R xm).packet,
                Nonempty (menu.WindowReceipt anchors hx _ _ _
                  (integerFeedbackStressRead j₀ ∘ chartTensorField (site.chart i) site.demand.val)) ∧
                ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                  (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                W.domain=(R xm).packet.window ∧ (∀ bslow:{u:ℝ//0<u},(bslow:ℝ)≤2*t →
                  ∀ Z⊆W.domain,WeightedJetBound J bslow Z
                    ((R xm).packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                (R xm).packet.PolynomialGaussianBounds r rate gaussianValue ∧
                (∀ (bslow:{u:ℝ//0<u}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  (R xm).packet.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
                    (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) ∧
                ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
                  ∀l,((R xm).packet.density l:ℝ)≤anchors.productMassFee) ∧
                (R xm).active⊆site.obs i ∧ ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
                  (R xm).packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
                    ⟨Real.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                    scalar (unit:ℝ) (keepFloor:=keepFloor)) := by
  classical
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,chooseFirst⟩:=anchors.first_spatial_flight_program (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices geometry buy slopePos slopeOne
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each⟩:=
    chooseFirst stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  refine ⟨pJ,posJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow
  let exponent:=blockExponent stage/2-par.β-par.η
  have exponentPos:0<exponent:=by
    have coarse:=gaussian_flight_exponent par (x:=blockExponent stage) (loss:=par.η) (Or.inl rfl)
      (by linarith only [par.eta_pos] : par.η≤2*par.η)
    dsimp [exponent]
    linarith only [coarse,blockExponent_pos stage]
  have guardFee:=fixedSourceThreshold_spec (by positivity : 0≤1+b) exponentPos (by norm_num:0<(128:ℝ))
  refine ⟨oneSlow,unit,min entry (fixedSourceThreshold (1+b) exponent 128),lt_min he guardFee.1,?_⟩
  intro starts request guard hg initials signed
  obtain ⟨slot,hslot,states⟩:=signed
  refine ⟨slot,fun xm=>(hslot xm).1,?_⟩
  intro centers
  obtain ⟨small,caps,capsPos,capsZero,firstBudget,reference,points⟩:=states centers
  refine ⟨small,caps,capsPos,capsZero,firstBudget,reference,?_⟩
  intro state standard amplitude withinBudget low highOrder exp paid phase wavelength site t own
  have under:state.amplitude≤entry:=paid.trans (min_le_left _ _)
  have tpos:0<t:=mul_pos (by positivity) (Real.rpow_pos_of_pos state.positive _)
  have t_le:t≤128:=by
    have limit:=guardFee.2.2 state.amplitude 1 state.positive (paid.trans (min_le_right _ _))
      one_pos le_rfl 1 le_rfl (1+b) (by positivity) le_rfl
    change (1+b)*state.amplitude^exponent≤128
    simpa only [pow_one,one_mul,mul_one,mul_comm] using limit
  choose y coord hx reached using points
  let get (xm:M) :=
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(hslot xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner:centers i+(terminalWidth:ℝ) • y xm∈roomBaseᶠ a:=by
      rw [coord xm]
      exact (hslot xm).2
    have info:=reached xm stage state standard amplitude withinBudget low
    have cols:=initials a member (centers i)
    each a member centers (starts i (centers i)) small state guard standard highOrder exp under
      cols.2 cols.1 (y xm) inner xm (hx xm) target back info.2.1.2 info.2.2 phase wavelength
  let R:=fun xm:M=>(get xm).choose
  have report (xm:M):=(get xm).choose_spec
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R (t/128)
    (by positivity) (by linarith only [t_le]) (fun x=>by rw [(report x).2.1]; ring)
  refine ⟨y,R,E₀,kept,bumps,?_,?_,?_,?_,?_,?_⟩
  · intro J₀ o
    exact E₀.physical_amplitude_observer R (t/128) bumps small J₀ o (site.obs o)
      (observed_inside_physical_source site chart charts buy o)
  · intro H₁ order k scalar₀ i v fits Z inRoom targetFee target
    obtain ⟨_,_,_,_,_,_,_,menu,_,W,equals,rawPrice,_,_,_,_,_,_⟩:=report i.val
    let slots:=menu.slots anchors (hx i.val) _ _ _
    have legal:(E₀.equation R i).domain⊆W.domain:=by rw [equals]; exact (R i.val).subset
    have count: Fintype.card menu.active≤∑j:«ι»,Fintype.card (anchors.Label j true):=by
      have eqn:Fintype.card (Fin (Fintype.card ↥menu.active))=Fintype.card (Fin (R i.val).packet.count):=
        Fintype.card_congr slots
      simp only [Fintype.card_fin] at eqn
      exact eqn.le.trans (menu.count_uniform anchors (hx i.val) _ _ _)
    exact H₁.densityRead_paid R E₀ order k scalar₀ i slots _ count _ (γ/2) (half_pos hγ) J v Z
      inRoom slow targetFee oneSlow (fun z hz=>W.cost z (legal hz))
      (fun z hz a u hu=>W.margin z (legal hz) a u hu) (rawPrice v fits Z (inRoom.trans legal)) target
  · intro xm
    obtain ⟨center,rad,win,_,_,_,_,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report xm
    exact ⟨center,rad,win,cut⟩
  · intro order x band
    have lower:0<x:=by rcases band with h|h <;> rw [h] <;> linarith only [blockExponent_pos stage,par.beta_pos]
    have done:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    refine ⟨done,?_⟩
    intro i a
    have full:∀j:↥E₀.labels,Metric.closedBall (R j.val).center (2*(R j.val).radius)⊆
        CenteredGaussianMenu.sourceInterior site (own j.val):=fun j=>(report j.val).2.2.2.2.2.1
    obtain ⟨capEq,cut,_⟩:=E₀.band_geometry_on_original_balls R order kept full i a
    have price:=((report i.val).2.2.2.2.2.2.1) x band
    have dLe:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      apply Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      linarith only [par.beta_pos]
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨done,dLe.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro grade order i N A G v
    obtain ⟨center,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report i.val
    let part:=materialChartPart (site.chart (own i.val)) (E₀.part i)
    have strictPrice:(R i.val).packet.PhysicalMeanPrice (menu.slots anchors (hx i.val) _ _ _) site (own i.val) J v scalar (unit:ℝ):=by
      have bought:=pricePlan grade
      cases keepFloor with
      | false => exact bought
      | true =>
        intro h N' eqN subset labels _ _ _ _ _ obs A' G' pol' matched
        obtain ⟨f,c,fee'⟩:=bought h N' eqN subset labels obs A' G' pol' matched
        exact ⟨f,fun z hz a hs=>zero_lt_one.trans_le (c z hz a hs),fee'⟩
    have actual:=(R i.val).divided_material_price part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (menu.slots anchors (hx i.val) _ _ _) order J v scalar (unit:ℝ) strictPrice
    refine ⟨actual.1,?_⟩
    intro a z
    change 0<(A z).selected 0 scalar (N.readGlobalMeanTensor (E₀.sharedTargets R order scalar 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact actual.2.1 z (obs z.property) a rfl
  · intro xm a i yy old fast
    obtain ⟨center,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report xm
    exact ⟨hx xm,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan⟩

include hh rawSmooth in
/-- Buy one stage price and a positive entry amplitude before any
realized state. The resulting atlas, physical tensor targets, and
positive intensity polynomials use the same Haar menus for both bands. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_positive_stages (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (ratePos:0<rate) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      let count:=∑j:«ι»,Fintype.card (anchors.Label j true)
      let bound:=max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1
      let joint:=(J.factorial:ℝ)*jointFee*(1+((J:ℝ)+1)*
        max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J
      ∃ tensorPrice≥0,
      let fee:=physicalSolvedSourcePrices atlas geometry j₀ J count
        (‖integerFeedbackStressRead j₀‖*tensorPrice) anchors.productMassFee joint rate gaussianValue
        bound (γ/2) slow scalar ratePos (half_pos hγ)
      ∃ entry>0,∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
      (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot:M→M,(∀ xm,slot xm∈rooms.centers) ∧ ∀ centers:«ι»→Model,
      ∃ small:(terminalWidth:ℝ)≤1,∃ caps:ℕ→ℝ,
      (∀k,0<caps k ∧ caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state:stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
        ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
        let own:=fun xm:M=>rooms.chart (slot xm)
        ∃ centersOn:M→Model,∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met
          (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun xm=>(R xm).radius/2) ∧
          E₀.PhysicalBumps R (t/128) ∧ (∀xm,(R xm).center=centersOn xm ∧ (R xm).radius=t/4) ∧
          (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
          ∃ wpos:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,wpos⟩
          ∀order:ℕ,let targets:=E₀.sharedTargets R order scalar
          let G:=E₀.gaussian R order
          (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
            WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (targets k).chartRead i z) (fee k).1 ∧
            ∀a,WeightedJetBound (J-k) w O
              (fun z=>(w:ℝ)^k • (targets k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
          ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
            ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
            (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(targets k.val).intensities R E₀ k.val scalar i z
              ((G i).labels z a).1 ((G i).labels z a).2) := by
  classical
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,program⟩:=
    anchors.first_spatial_partition (keepFloor:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
      hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
      hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
      geometry buy slopePos slopeOne
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each⟩:=
    program stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  refine ⟨pJ,posJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow count bound joint
  obtain ⟨tensorPrice,tp,tensorLaw⟩:=exists_physicalMixedSite_demand_forcingJet_bound
    (κ:=ℕ⊕ℕ) atlas (blocks.block stage).grade J
  refine ⟨tensorPrice,tp,?_⟩
  intro fee
  have finances:=physicalObserverEntry_spec par b atlas.radius hb.le atlas.radius_pos
  have pde:=physicalSharedDensityEntry_spec par b atlas.radius fee J hb.le atlas.radius_pos
  refine ⟨min entry (physicalSharedDensityEntry par b atlas.radius fee J),
    lt_min he pde.1,?_⟩
  intro starts request guard hg initial run
  obtain ⟨slot,member,centersLaw⟩:=each starts request guard hg initial run
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨small,caps,cp,cz,amount,reference,states⟩:=centersLaw centers
  refine ⟨small,caps,cp,cz,amount,reference,?_⟩
  intro state standard amp exit low high exp inEntry phase wavelength site t own
  have oldEntry:=inEntry.trans (min_le_left _ _)
  have inPDE:state.amplitude≤physicalSharedDensityEntry par b atlas.radius fee J:=inEntry.trans (min_le_right _ _)
  have obsEntry:=(pde.2 _ state.positive inPDE).1
  have tailEntry:=inPDE.trans (min_le_right _ _)
  obtain ⟨y,R,E₀,kept,bumps,amplitude,sheets,geometry₀,admit,strict,phys⟩:=
    states state standard amp exit low high exp oldEntry phase wavelength
  refine ⟨y,R,E₀,kept,bumps,fun xm=>⟨(geometry₀ xm).1,(geometry₀ xm).2.1⟩,
    fun order x band=>(admit order x band).2,bumps.choose,?_⟩
  intro w order stages G
  let hx:=fun xm:M=>(phys xm).choose
  let menu:=fun xm:M=>(phys xm).choose_spec.choose
  let W:=fun xm:M=>(phys xm).choose_spec.choose_spec.2.choose
  have wr (xm:M):=(phys xm).choose_spec.choose_spec.2.choose_spec
  let slots:=fun i:↥E₀.labels=>(menu i.val).slots anchors (hx i.val) _ _ _
  let mN:=fun i:↥E₀.labels=>Fintype.card ↥((menu i.val).active)
  let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
  have within:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [bumps.choose]
  have wOne:(w:ℝ)≤1:=bumps.choose_spec.1
  have inWindow (i:↥E₀.labels):O i⊆(R i.val).packet.window:=(R i.val).subset
  have legal (i:↥E₀.labels):O i⊆(W i.val).domain:=by rw [(wr i.val).1]; exact inWindow i
  have nBound (i:↥E₀.labels):mN i≤count:=by
    have c:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at c
    exact c.le.trans ((menu i.val).count_uniform anchors (hx i.val) _ _ _)
  have report (i:↥E₀.labels):=(wr i.val).2
  have arms:=finances.2 state.amplitude state.positive state.small.le obsEntry state.incomingExponent
    (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have source:∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice:=
    tensorLaw geometry centers terminalWidth small (blocks.block stage) rfl g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wavelength standard.1 arms.2 w arms.1
  have observed (i:↥E₀.labels):O i⊆site.obs (own i.val):=(report i).2.2.2.2.1
  have leading:=E₀.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have computed:=E₀.paid_shared_source_jets R order J scalar (‖integerFeedbackStressRead j₀‖*tensorPrice)
    w w le_rfl wOne bumps small count rate gaussianValue anchors.productMassFee joint bound (γ/2) slow
    ratePos anchors.productMassFee_one (half_pos hγ) oneSlow mN slots nBound
    (fun i=>(geometry₀ i.val).2.2.2) (fun i=>(report i).2.1)
    (fun i=>(report i).2.2.2.1.1) (fun i=>(report i).2.2.2.1.2)
    (fun i z hz=>(W i.val).cost z (legal i hz))
    (fun i z hz a u hu=>(W i.val).margin z (legal i hz) a u hu)
    (fun i=>(report i).1 w within (O i) (legal i))
    (fun i Z subset=>(report i).2.2.1 w within wOne Z (by rw [(wr i.val).1]; exact subset)) leading
  have paid:∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (stages k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i) (fun z=>(w:ℝ)^k •
        (stages k).densityRead R E₀ order k scalar i a z) (fee k).2:=computed
  refine ⟨paid,?_⟩
  intro grade p plen
  have floorOne (i:↥E₀.labels) a (z:(E₀.equation R i).domain):
      1≤(stages 0).intensities R E₀ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2:=by
    let part:=materialChartPart (site.chart (own i.val)) (E₀.part i)
    have primitive:=(R i.val).divided_material_price_with_floor part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (slots i) order J _ scalar (unit:ℝ) ((report i).2.2.2.2.2 grade)
    let N:=E₀.equation R i
    let A:=E₀.cover R i
    change 1≤(A z).selected 0 scalar (N.readGlobalMeanTensor (stages 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E₀.fixed_positive_density_from_paid_jets R order p stage scalar 1 one_pos par b hb.le w
    state.amplitude state.positive rfl (fun s=>J-(s.val+1)) (fun s=>(fee (s.val+1)).2)
    (physicalSharedTailPrice J fee) (physicalSharedTailPrice_prefix J fee plen)
    floorOne (fun s i a=>(paid _ ((Nat.succ_le_of_lt s.isLt).trans plen) i).2 a) tailEntry

end PurchasedFlightSource

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
#print axioms ReachedGaussianPartition.physical_amplitude_observer
#print axioms exists_reached_gaussian_partition_on_flight
#print axioms ReachedGaussianTarget.densityRead_in_moving_coordinates
#print axioms ReachedGaussianTarget.densityRead_paid_in_moving_coordinates
#print axioms ReachedGaussianTarget.densityRead_paid
#print axioms fixed_width_masked_slot_price
#print axioms ReachedGaussianPartition.selected_mask_prices
#print axioms physicalDemandJetFee_at_entry
#print axioms ReachedGaussianPartition.shared_density_at_prepaid_entry
#print axioms physicalSharedDensityEntry_spec
#print axioms ReachedGaussianPartition.paid_shared_source_jets
#print axioms ReachedGaussianTarget.normalized_sheet_price
#print axioms ReachedGaussianPartition.feedback_from_native_densities
#print axioms ReachedGaussianPartition.feedback_from_observed_rows
#print axioms ReachedGaussianTarget.paid_native_tensor
#print axioms ReachedGaussianTarget.paid_physical_position
#print axioms ReachedGaussianTarget.paid_contribution_slot
#print axioms ReachedGaussianTarget.paid_taylor_row
#print axioms ReachedGaussianTarget.paid_masked_position
#print axioms ReachedGaussianTarget.paid_integrated_source_from_center
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_positive_stages
#print axioms ReachedGaussianPartition.fixed_positive_density_from_paid_jets
#print axioms ReachedGaussianPartition.initial_from_physical_demand
#print axioms physicalObserverEntry_spec
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_partition
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_flight_program

#print axioms ReachedGaussianPartition.attained_fixed_density_threshold
#print axioms ReachedGaussianPartition.positive_at_fixed_source_threshold
#print axioms ReachedGaussianPartition.attained_previous_prices
#print axioms ReachedGaussianPartition.intensity_polynomial_response
#print axioms ReachedGaussianPartition.sharedTargets_plan_remainder
#print axioms physical_band_room_hermitian_regular
#print axioms ReachedGaussianTarget.truncated_contribution
#print axioms material_table_masked_coefficient
#print axioms material_table_gram_coefficient
#print axioms materialPlanHermitianRead_slots
#print axioms physical_band_plan_hermitian_remainder
#print axioms power_masked_hermitian_remainder
#print axioms power_integrated_observation_remainder
#print axioms physical_band_observation_remainder
#print axioms power_spatial_jet_full_remainder
#print axioms power_cut_packet_mixed
#print axioms cutTranslatedPacketSlot_masked
#print axioms power_integrated_spatial_remainder
#print axioms physical_band_integrated_remainder
#print axioms powerGaussian_table_operator
#print axioms physical_band_cutoff_fits
#print axioms physical_band_growing_material
#print axioms ReachedGaussianPartition.sharedTargets_positive_of_initial
#print axioms ReachedGaussianPartition.sharedTargets_band_positions
#print axioms cutTranslatedPacketSlot_tail
#print axioms original_spatial_full_offset_remainder
#print axioms original_integrated_spatial_remainder
#print axioms positive_original_material_tube
#print axioms positive_original_slot_price
#print axioms original_spatial_taylor_on_cutoff
#print axioms gaussian_amplitude_observer_jets
#print axioms ReachedGaussianPartition.sharedTargets_observations

#print axioms nativePositionCoefficient_moving_read

#print axioms positionMassRead_moving_coefficient
#print axioms moving_native_coefficient
#print axioms ReachedGaussianPartition.place_common_tensor
#print axioms ReachedGaussianPartition.sharedTargets_positive
#print axioms ReachedGaussianPartition.sharedTargets_primaries
#print axioms ReachedGaussianPartition.sharedTargets_zero
#print axioms ReachedGaussianPartition.sharedTargets_succ
#print axioms ReachedGaussianTarget.paid_ground_slot
#print axioms ground_parameter_slot_prices
#print axioms OriginalSpatialSiteRoom.gaussian_unit_with_prices
#print axioms ReachedGaussianTarget.coefficient_original_parameters
#print axioms ReachedGaussianTarget.paid_integrated_source
#print axioms ReachedGaussianTarget.admitted_source_envelope
#print axioms ReachedGaussianPartition.sharedTargets_placed
#print axioms ReachedGaussianTarget.contribution_slot
#print axioms materialPatchTensor_regular
#print axioms materialAmplitudeCorrection_regular
#print axioms sampledPositionMoment_regular
#print axioms positionMassRead_masked_slot
#print axioms positionMassDensity_price
#print axioms positionMassDensity_offset
#print axioms materialAmplitudePrimary_gaussian
#print axioms spatialAmplitudeKernel_remainder
#print axioms mixed_divided_strain_observer
#print axioms OriginalSpatialSiteRoom.divided_template_readings
#print axioms OriginalSpatialSiteRoom.divided_table_reads
#print axioms OriginalSpatialSiteRoom.divided_stage_coefficients
#print axioms OriginalSpatialSiteRoom.recursive_intensities
#print axioms OriginalSpatialSiteRoom.positive_grade_price
#print axioms OriginalSpatialSiteRoom.initialCoefficient
#print axioms OriginalSpatialSiteRoom.geometry_prices
#print axioms OriginalSpatialSiteRoom.positive_intensity
#print axioms OriginalSpatialSiteRoom.gaussian_unit
#print axioms exists_reached_gaussian_partition
#print axioms ReachedGaussianPartition.amplitude_data
#print axioms ReachedGaussianPartition.place_tables
#print axioms ReachedGaussianPartition.place_positive_tables
#print axioms ReachedGaussianPartition.occupied_material_cells
#print axioms OriginalNormalMeanIteration.reached_spatial_program
#print axioms exists_original_mixed_price_geometry
#print axioms OriginalNormalMeanState.original_spatial_tables
#print axioms MaterialHaarRoom.elected_spatial_tables
#print axioms MaterialHaarRoom.spatial_table_selected_field
#print axioms MaterialHaarRoom.spatial_table_placed
#print axioms MaterialHaarRoom.spatialEnergy

#print axioms materialProductLaw_project
#print axioms MaterialHaarRoom.common_column

section FirstPhysicalPurchases

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary

/-- Only the positive-order density entries through the paid order occur in
the physical tail. Bounds on other entries of either table are unnecessary. -/
theorem physicalSharedTailPrice_of_majorant (J:ℕ) (late early:ℕ→ℝ×ℝ)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|) :
    physicalSharedTailPrice J late≤physicalSharedTailPrice J early := by
  unfold physicalSharedTailPrice
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro s _
  exact majorant (s.val+1) (Nat.succ_pos _) ((Nat.succ_le_of_lt s.isLt).trans (Nat.le_of_lt_succ p.isLt))

/-- For the actual formula used in the two physical bands, a larger positive
tail costs a smaller first amplitude. This compares the explicit thresholds
themselves, so the earlier purchase can be passed unchanged to the later
positive-stage return. -/
theorem physicalSharedDensityEntry_of_majorant {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (late early:ℕ→ℝ×ℝ) (J:ℕ)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|) :
    physicalSharedDensityEntry P flight radius early J≤physicalSharedDensityEntry P flight radius late J := by
  have base:1≤physicalSharedTailPrice J late:=by
    simpa using physicalSharedTailPrice_prefix J late (p:=0) (Nat.zero_le _)
  have cost:128*physicalSharedTailPrice J late ≤ 128*physicalSharedTailPrice J early :=
    mul_le_mul_of_nonneg_left (physicalSharedTailPrice_of_majorant J late early majorant) (by norm_num)
  let target:ℝ:=min 1 ((1:ℝ)/2)
  have targetNN:0≤target:=by norm_num [target]
  have low:0<128*physicalSharedTailPrice J late+1:=by linarith only [base]
  have high:0<128*physicalSharedTailPrice J early+1:=low.trans_le (add_le_add_right cost _)
  have ratio:target/(128*physicalSharedTailPrice J early+1)≤target/(128*physicalSharedTailPrice J late+1):=
    div_le_div_of_nonneg_left targetNN low (add_le_add_right cost _)
  unfold physicalSharedDensityEntry fixedSourceThreshold
  apply min_le_min le_rfl
  apply min_le_min le_rfl
  exact Real.rpow_le_rpow (div_nonneg targetNN high.le) ratio
    (inv_nonneg.mpr (add_pos P.beta_pos P.eta_pos).le)

/-- Spend the same first amplitude on the actual attained table and every
finite density polynomial, even when a later choice of estimates changes the
positive-order fee within the early majorant. -/
theorem physicalSharedDensityEntry_prefix_of_majorant {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (late early:ℕ→ℝ×ℝ) (J:ℕ) (hf:0≤flight) (hr:0<radius)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|)
    (h:ℝ) (pos:0<h) (small:h≤physicalSharedDensityEntry P flight radius early J) :
    h≤physicalSharedDensityEntry P flight radius late J ∧ h≤physicalObserverEntry stage flight radius ∧
      ∀ p≤J,128*(1+∑s:Fin p,|(late (s.val+1)).2|)*h^(P.β+P.η)≤1/2 := by
  have entry:=small.trans (physicalSharedDensityEntry_of_majorant P flight radius late early J majorant)
  obtain ⟨observer,full⟩:=(physicalSharedDensityEntry_spec P flight radius late J hf hr).2 h pos entry
  refine ⟨entry,observer,?_⟩
  intro p degree
  have bounded:=mul_le_mul_of_nonneg_left (physicalSharedTailPrice_prefix J late degree) (by norm_num:0≤(128:ℝ))
  exact (mul_le_mul_of_nonneg_right bounded (Real.rpow_nonneg pos.le _)).trans full

/-- Buy the affine flight and the physical two-band density cap on the original
atlas before the metric tolerance, the requested entries and the held strength.
The positive-order fee here is the one built from the common solved source
and sheet prices. The reference and its whole quartic run are those returned
by the same purchase. -/
theorem elect_first_quartic_flight_and_density
    {V₀:Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (tensor₀:V₀≃ₗ[ℝ] SymmetricSquare Model) (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      ∀ bill valueCost firstCost K limit motion flight:ℝ,0≤bill → 0≤valueCost → 0≤firstCost → 0≤K →
      0<limit → 0<motion → 0<flight →
      ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,∃ geometricEntry>0,
      geometricEntry≤1 ∧ (∀ aPos:0<α,∀ fPos:0<1+flight,
        geometricEntry≤firstRelativeFrameEntry n (criticalDim n) L α Λ (1+flight) aPos fPos) ∧
      rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit
        motion (1+flight) geometricEntry ∧
      InitialAffineFlightPrices (atlas:=atlas) (tensor:=tensor₀) (qFrame:=qFrame)
        (chosen.block 0).grade (J+513) L α bill room 1 valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ ∧
      ∀ (par:PhysicalFeedbackParameters n 0) (geometry:MixedPriceGeometry atlas) (count:ℕ),
      ∀ tensorPrice mass joint rate value bound γ slow scalar:ℝ,∀ ratePos:0<rate,∀ marginPos:0<γ,
      let sheetFees:=physicalSolvedSourcePrices atlas geometry tensor₀ J count
        (‖integerFeedbackStressRead tensor₀‖*tensorPrice) mass joint rate value bound (γ/2) slow scalar ratePos (half_pos marginPos)
      let pdeEntry:=physicalSharedDensityEntry par flight atlas.radius sheetFees J
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude → amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧ amplitude≤physicalObserverEntry 0 flight atlas.radius ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2 ∧
              (31≤flight → ∀ x:ℝ, x=blockExponent 0 ∨ x=blockExponent 0+2*par.β →
                8*amplitude^(x/2-par.β)≤(1+flight)*amplitude^(blockExponent 0/2-par.β-par.η)/4)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    buy room positive within comparison velocity
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro J bill valueCost firstCost K limit motion flight billNN valueNN firstNN KNN limitPos motionPos flightPos
  obtain ⟨r₁,hr₁,r₂,hr₂,f₁,hf₁,f₂,hf₂,Λ,hΛ,geometricEntry,hgeo,geoOne,relative,geometryPaid,fieldsPaid⟩:=
    rooms.initial_affine_flight_purchase (g:=g) (j₀:=tensor₀) (qFrame:=qFrame)
      (chosen.block 0).grade J L α bill room 1 valueCost firstCost K limit motion (1+flight)
      hα billNN positive.le zero_le_one valueNN firstNN KNN limitPos motionPos (by linarith only [flightPos])
  refine ⟨r₁,hr₁,r₂,hr₂,f₁,hf₁,f₂,hf₂,Λ,hΛ,geometricEntry,hgeo,geoOne,(fun _ _=>relative),geometryPaid,fieldsPaid,?_⟩
  intro par geometry count tensorPrice mass joint rate value bound γ slow scalar ratePos marginPos sheetFees pdeEntry
  have band:=physicalSharedDensityEntry_spec par flight atlas.radius sheetFees J flightPos.le atlas.radius_pos
  obtain ⟨mc,mcPos,mcGeo,mcBand,metric,respond⟩:=purchase geometricEntry pdeEntry hgeo band.1
  refine ⟨mc,mcPos,mcGeo,mcBand,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨⟨hpos,requested,geometric,density,forBudget⟩,history⟩:=respond request req
  refine ⟨⟨hpos,requested,geometric,density,?_⟩,history⟩
  intro budget sameZero
  obtain ⟨fixed,atState⟩:=forBudget budget sameZero
  refine ⟨fixed,?_⟩
  intro amplitude pos small
  have used:=atState amplitude small
  have charged:=band.2 amplitude pos used.2
  refine ⟨used.1,used.2,charged.1,charged.2,?_⟩
  intro wide x which
  have oneAmp:amplitude≤1:=used.1.trans geoOne
  have coarse:blockExponent 0≤x:=by
    rcases which with hx|hx
    · exact hx.ge
    · rw [hx]
      linarith only [par.beta_pos]
  have power:=Real.rpow_le_rpow_of_exponent_ge pos oneAmp
    (show blockExponent 0/2-par.β-par.η≤x/2-par.β by linarith only [coarse,par.eta_pos])
  calc
    8*amplitude^(x/2-par.β) ≤ 8*amplitude^(blockExponent 0/2-par.β-par.η) :=
      mul_le_mul_of_nonneg_left power (by norm_num)
    _ ≤ _ := by
      apply (le_div_iff₀ (by norm_num:0<(4:ℝ))).mpr
      calc
        8*amplitude^(blockExponent 0/2-par.β-par.η)*4 =
            32*amplitude^(blockExponent 0/2-par.β-par.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [wide] : (32:ℝ)≤1+flight)
          (Real.rpow_nonneg pos.le _)


end FirstPhysicalPurchases

#print axioms elect_first_quartic_flight_and_density

section InitialDensityPurchase

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare Model} {basis₀:Basis (Fin n) ℝ Model} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ Model} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  {A₀:book.Anchors δ₁ δpos δsmall}

/-- The density fees of the selected weak sampling template. The first tensor
uses the fixed kernel grade at stage zero and the stored scalar is used at
every degree of the shared recursion. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.solvedSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) : ℕ→ℝ×ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max A₀.stemBudget (max H H)) 2
  let count:=∑j:«ι»,Fintype.card (A₀.Label j true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*H)^J)) 1)
  let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2))^J
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas 0 J) A₀.productMassFee joint
    quote.λ quote.gaussianValue bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ extra : ℕ, ∃ quote:A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade+extra),
      A.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      ∀ ceiling : ℝ,0<ceiling →
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨_,_,_,book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,Mraw,
    _,allStages,quotes⟩:=sample
  obtain ⟨geometry,cover⟩:=exists_original_mixed_price_geometry (atlas:=atlas) chart charts
  obtain ⟨cap₂,capPos,capOne,smoothing⟩:=exists_original_two_column_smoothing (q:=qFrame) g atlas j₀ tol tolPos
  refine ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,cap₂,capPos,capOne,smoothing,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,Lpos,αpos,rpos,rle,install⟩:=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L,α,min radius cap₂,Lpos,αpos,lt_min rpos capPos,(min_le_left _ _).trans rle,min_le_right _ _,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,observed,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    install room positive (within.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,observed,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro extra
  obtain ⟨quote,same⟩:=quotes ((chosen.block 1).grade+extra)
  refine ⟨quote,(by rw [same]; exact allStages),?_⟩
  intro J sheetFees par bill billNN ceiling ceilingPos pdeEntry
  obtain ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt⟩:=quote.initial_entries (rooms:=rooms)
    (chosen.block 0).grade L α bill room 32 αpos billNN positive.le tolPos (by norm_num)
  have density:=physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J (by norm_num) atlas.radius_pos
  obtain ⟨mc,mcPos,mcRoom,mcDensity,metric,respond⟩:=purchase entry pdeEntry entryPos (lt_min density.1 ceilingPos)
  refine ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt,mc,mcPos,mcRoom,mcDensity,metric,?_⟩
  intro request req initial hp₀ G h₀
  obtain ⟨⟨firstPos,requested,geometryPaid,sourcePaid,budgets⟩,history⟩:=respond request req
  refine ⟨⟨firstPos,requested,geometryPaid,sourcePaid,?_⟩,history⟩
  intro budget sameZero
  obtain ⟨fixed,state⟩:=budgets budget sameZero
  refine ⟨fixed,?_⟩
  intro amplitude ampPos reached
  have paid:=state amplitude reached
  exact ⟨paid.1,paid.2,(density.2 amplitude ampPos (paid.2.trans (min_le_left _ _))).2⟩

include hh rawSmooth in
/-- Apply the scalar law of the marked source to the chosen first quote and every subsequent correction block. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:A.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      A.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,
    cap₂,capPos,capOne,smoothing,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
      (hh:=hh) (rawSmooth:=rawSmooth) (seed:=seed) (core:=core) (copies:=copies)
      sample tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer
      firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,
    cap₂,capPos,capOne,smoothing,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,hrOne,hrSmooth,install⟩:=program shapeOrder
  refine ⟨L,α,radius,hL,hα,hr,hrOne,hrSmooth,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,pick⟩:=
    install room positive within comparison velocity
  obtain ⟨quote,allStages,enter⟩:=pick 0
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro J sheetFees par bill billNN pdeEntry
  have pos:0<pdeEntry:=(physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J
    (by norm_num) atlas.radius_pos).1
  have hmin : min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) pdeEntry=pdeEntry :=
    min_self pdeEntry
  simpa only [hmin] using enter par bill billNN pdeEntry pos

include hh rawSmooth in
/-- Purchase a quartic history from the original weak sampling book.
The scalar and physical coordinate margin precede every held strength.
The selected block of index one specifies the return order, and the
installed block of index zero specifies the actual smoothing kernel. -/
theorem OriginalWeakGaussianSamplingAt.initial_quartic_history
    {tol:ℝ} (sample:OriginalWeakGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:A.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  have ready:=OriginalWeakGaussianSamplingAt.with_all_stage_material_quotes
    (rawSmooth:=rawSmooth) tolPos charts fields.1 hd hsf hds solved.2.1 compact sample
  obtain ⟨book,δ₁,hδ,small,A,_,_,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,_,_,_,_,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) ready tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,A,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,smallR,_,respond⟩:=program shapeOrder
  refine ⟨L,α,radius,hL,hα,hr,smallR,?_⟩
  intro room positive fits comparison velocity
  obtain ⟨chosen,observed,source,grade,collar,rooms,charge,pos,quote,_,history⟩:=
    respond room positive fits comparison velocity
  exact ⟨chosen,observed,source,grade,collar,rooms,charge,pos,quote,history⟩

include hh rawSmooth in
/-- Use the pre-request curvature price on the already selected collar to
install a quartic trajectory with both first-stage caps and the original
Gaussian source at every later stage. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∃ early>0,∀ par:PhysicalFeedbackParameters n 0,
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
            quote.QuarticWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
      regular ranged hsf hds hd outer layer firsts hn hz solved prices
  have sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    ⟨sample.1,sample.2.1,sample.2.2.1,book,δ₁,hδ,small,bank,fit,cash⟩
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,install⟩:=program shapeOrder
  refine ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,?_⟩
  intro guard hg fits comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,enter⟩:=
    install guard hg fits comparison velocity
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro J sheetFees
  have fullPositive:1≤fullOrder:=by
    exact (show 1≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  obtain ⟨needed,neededOne,early,hEarly,terminal⟩:=
    original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
      j₀ basis₀ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
      fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  refine ⟨early,hEarly,?_⟩
  intro par pdeEntry
  obtain ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=enter par early hEarly.le
  refine ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨num,minimum,hmin,historyAt⟩:=respond request req
  refine ⟨num,max minimum needed,hmin.trans (le_max_left _ _),?_⟩
  intro held hheld
  have oldMin:minimum≤held:=(le_max_left _ _).trans hheld
  have newMin:needed≤held:=(le_max_right _ _).trans hheld
  obtain ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hb,buy⟩:=
    historyAt held oldMin
  have gradePaid:max 1 (J+513)+1≤G:=by
    have exactGrade:J+513+1≤G:=physical_first_curvature_grade (blocks:=chosen) ordinary shapeOrder
    omega
  obtain ⟨H,hH,priced⟩:=terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain ⟨maxμ,hμ,firstBand⟩:=fieldAt H hH.le
  refine ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,maxμ,hμ,firstBand,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax,fee,hfee,pick⟩:=
    priced ratioCap hr (min amplitudeCap (min 1 maxμ)) (lt_min ha (lt_min zero_lt_one hμ))
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_⟩
  intro amplitude ha
  obtain ⟨η,hη,u,pl,receipt⟩:=pick amplitude ha
  have ratioPos:0<totalRatio τ t:=mul_pos hτ.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have ampCap:amplitude≤min 1 maxμ:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have μpos:=mul_pos ha.1 ratioPos
  have μle:=mul_le_of_le_one_right ha.1.le ratioOne
  have μone:amplitude*totalRatio τ t≤1:=μle.trans (ampCap.trans (min_le_left _ _))
  have μmax:amplitude*totalRatio τ t≤maxμ:=μle.trans (ampCap.trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.windows_of_priced_history (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L α hα metricPos isHaar compact mass cash tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early Λ entry H maxμ entryOne bufferAt firstBand
    μpos μone μmax num.2.2.1 sampling cap₂ (fits.trans roomSmooth) smoothColumns grade receipt

include hh rawSmooth in
/-- Buy the full spatial observation order, Taylor depth and Gaussian
reader jets on the first quote. The remainder constant and tolerance can
depend on this quote. The fixed Taylor ceiling is spent before choosing the
initial amplitude, terminal history, spatial partition or spatial width. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_quartic_windows
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ par:PhysicalFeedbackParameters n 0,∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∃ taylorEntry>0,taylorEntry≤1 ∧
        (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
          let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
            quote.QuarticWindowsWithOrders (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
      regular ranged hsf hds hd outer layer firsts hn hz solved prices
  have sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    ⟨sample.1,sample.2.1,sample.2.2.1,book,δ₁,hδ,small,bank,fit,cash⟩
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,install⟩:=program shapeOrder
  refine ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,?_⟩
  intro guard hg fits comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,selectQuote⟩:=
    install guard hg fits comparison velocity
  obtain ⟨quote,allStages,enter⟩:=selectQuote (nativeGridFeedbackDepth n 0-520+3)
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro depth p N J sheetFees
  have orders:=
    (PaidMaterialGrades.fixedFlight n).orders 0 (chosen.block 1).grade
  have firstBound:1≤J:=orders.1
  have rawBound:J+514≤quarticFeedbackOrder (chosen.block 1).grade depth:=orders.2
  have roomBound:max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth:=by omega
  refine ⟨?_,roomBound,?_⟩
  · change (chosen.block 1).grade+2*(depth+1)+p+5≤
      (chosen.block 1).grade+p+3+2*(depth+1)+3
    omega
  have fullPositive:1≤fullOrder:=by
    exact (show 1≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  obtain ⟨needed,neededOne,early,hEarly,terminal⟩:=
    original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
      j₀ basis₀ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
      fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  refine ⟨early,hEarly,?_⟩
  intro par K tolerance cost nonzero
  have returns:4<((depth:ℝ)+1)*(32*blockExponent 0/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n 0).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain ⟨taylorEntry,taylorPos,taylorOne,remainder⟩:=
    exists_fixed_flight_taylor_entry (blockExponent_pos 0) (blockExponent_le 0) depth returns
      K (128/33) tolerance cost (by norm_num) nonzero
  refine ⟨taylorEntry,taylorPos,taylorOne,?_,?_⟩
  · intro h hh used x band w
    have lower:blockExponent 0≤x:=by
      rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have positiveWidth:0<w:=by dsimp only [w]; positivity
    have hz:Real.sqrt (h^x)=h^(x/2):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (β:=par.β) hh (used.trans taylorOne) lower).1
    rw [show (blockExponent 0-2*(blockExponent 0/640))/2=
      blockExponent 0/2-blockExponent 0/640 by ring] at ratio
    apply remainder h hh used (Real.sqrt (h^x)/w) (div_nonneg (Real.sqrt_nonneg _) positiveWidth.le)
    rw [hz]
    calc
      h^(x/2)/w=(128/33:ℝ)*(h^(x/2)/h^(blockExponent 0/2-blockExponent 0/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent 0/2-blockExponent 0/640)).ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  intro pdeEntry
  obtain ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=
    enter par early hEarly.le taylorEntry taylorPos
  refine ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨num,minimum,hmin,historyAt⟩:=respond request req
  refine ⟨num,max minimum needed,hmin.trans (le_max_left _ _),?_⟩
  intro held hheld
  have oldMin:minimum≤held:=(le_max_left _ _).trans hheld
  have newMin:needed≤held:=(le_max_right _ _).trans hheld
  obtain ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hb,buy⟩:=
    historyAt held oldMin
  have gradePaid:max 1 (J+513)+1≤G:=by
    have actual:quarticFeedbackOrder (chosen.block 1).grade depth≤fullOrder:=by
      apply le_trans _ (le_max_right _ _)
      rw [(ordinary.prices 1).1]
      exact Nat.le_succ _
    exact (roomBound.trans actual).trans ((Nat.le_succ _).trans (le_max_left _ _))
  obtain ⟨H,hH,priced⟩:=terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain ⟨maxμ,hμ,firstBand⟩:=fieldAt H hH.le
  refine ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,maxμ,hμ,firstBand,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax,fee,hfee,pick⟩:=
    priced ratioCap hr (min amplitudeCap (min 1 maxμ)) (lt_min ha (lt_min zero_lt_one hμ))
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_⟩
  intro amplitude ha
  obtain ⟨η,hη,u,pl,receipt⟩:=pick amplitude ha
  have ratioPos:0<totalRatio τ t:=mul_pos hτ.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have ampCap:amplitude≤min 1 maxμ:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have μpos:=mul_pos ha.1 ratioPos
  have μle:=mul_le_of_le_one_right ha.1.le ratioOne
  have μone:amplitude*totalRatio τ t≤1:=μle.trans (ampCap.trans (min_le_left _ _))
  have μmax:amplitude*totalRatio τ t≤maxμ:=μle.trans (ampCap.trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.windows_of_priced_history_with_orders (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L α hα metricPos isHaar compact mass cash tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early Λ entry H maxμ entryOne bufferAt firstBand
    μpos μone μmax num.2.2.1 sampling cap₂ (fits.trans roomSmooth) smoothColumns grade receipt

end InitialDensityPurchase

#print axioms OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows
#print axioms OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history
#print axioms OriginalWeakGaussianSamplingAt.initial_quartic_history

section FirstReachedDensity

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare Model} {basis₀:Basis (Fin n) ℝ Model} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ Model} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation "roomBaseᶠ" a => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)

include hh rawSmooth in
/-- Use the same early quote on one chosen flight exponent for both physical
bands. The actual correction order is kept independent of the order used to
buy the quote. -/
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_flight (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (par:PhysicalFeedbackParameters n 0) (loss:ℝ) (wide:par.η≤loss)
    (sampled:sampledFeedbackBand true par (blockExponent 0-2*par.β-2*loss))
    (actualOrder:ℕ) (orderPaid:max 1
      (quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3+513)+1≤actualOrder)
    (bill guard Λ entry H maxμ:ℝ) (hg:0<guard)
    (entryOne:entry≤1) (bufferAt:∀a w:ℝ,0<a→a≤entry→0<w→w≤1→
      2*(w*a^(blockExponent 0/2048))≤atlas.radius)
    (slopePos:0<αt) (slopeOne:αt≤1) (slopeBought:αt≤maxμ)
    (grade:(blocks.block 0).grade=Checks.outputGrade (blockExponent 0))
    (exp:(blocks.block 0).ε=blockExponent 0/2048) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fee:=quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      (blocks.block 0).grade J L α₀ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+32) Λ entry H maxμ →
    InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
    ∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ),
    installedQuarticAmplitude atlas blocks request guard hg≤entry →
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry par 32 atlas.radius fee J →
    (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀state:stateᶠ,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) 0 state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg 0 →
      ‖state.low atlas centers terminalWidth‖≤guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
        actualOrder state →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout αt slopePos slopeOne 0 par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
          let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
            max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z joint) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro J fee field regular starts request geoCap sourceCap normals run
  let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max anchors.stemBudget (max hostPrice hostPrice)) 2
  let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*hostPrice)^J)) 1)
  let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  obtain ⟨_,_,_,_,_,_,_,_,ratePos,_⟩:=quote.numbers
  have purchase:=anchors.first_weak_material_at_sampled_exponent
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass quote (blocks.block 0).grade
    32 bill guard Λ entry H maxμ (by norm_num) entryOne bufferAt field regular slopePos slopeBought rfl
  obtain ⟨slot,slots,states⟩:=run
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,caps,cp,cz,first,reference,points⟩:=states centers
  refine ⟨small,caps,cp,cz,first,reference,?_⟩
  intro state standard initial exit low high phase wave site t own
  have geo:=initial.trans geoCap
  have pde:=initial.trans sourceCap
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block 0).ε exp state.width_le_one (standard.feedback_margin exp)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block 0).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent 0-2*par.β-2*loss) sampled.floor
    change Real.sqrt (state.amplitude^(blockExponent 0-2*par.β-2*loss))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent 0/2-par.β-loss)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent 0/2-par.β-loss≤blockExponent 0/2-par.β-par.η by linarith only [wide])
    change (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block 0).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent 0),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) slow ∧
        R.packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z joint) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (quote.unit:ℝ) true := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner:centers i+(terminalWidth:ℝ) • y xm∈roomBaseᶠ a:=by rw [coord xm]; exact (slots xm).2
    have info:=reached xm 0 state standard initial exit low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
       equals,signed,rawJet,damping,jointPrice,plan⟩:=
      purchase a member centers (starts i (centers i)) small state guard _ standard high low orderPaid
        exp geo (normals a member (centers i)) (y xm) inner xm (hx xm) target back
        info.2.1.2 info.2.2 par (blockExponent 0-2*par.β-2*loss) sampled
        (by linarith only [par.beta_pos,par.eta_pos,wide])
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent 0-2*par.β-2*loss))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawJet jointPrice
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
      menu.radius forcing (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window physicalBall
      (fun z hz=>signed z (by rwa [equals]))
    have active:room.active⊆W.domain:=by rw [equals]; exact room.subset
    have obs:room.active⊆site.obs i:=by
      intro z hz
      have outer:z∈Metric.closedBall (y xm) (2*t):=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
      exact (observed outer).1
    let f:=menu.slots anchors (hx xm) _ _ _
    have eqn:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at eqn
    refine ⟨room,rfl,?_,rfl,obs,_,f,eqn.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      fun z h=>W.cost z (active h),fun z h=>W.margin z (active h),rawJet w short room.active active,
      (congrArg (fun rad=>P.PolynomialGaussianBounds rad quote.λ quote.gaussianValue) menu.radius).mp damping,
      fun Z sub=>jointPrice w short wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave grade⟩
    change Metric.closedBall (y xm) (2*(t/4))⊆_
    rwa [show 2*(t/4)=t/2 by ring]
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  refine ⟨R,E₀,kept,bumps,?_,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent 0≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos 0) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent 0/2-par.β-loss≤x/2-par.β by linarith only [ex,par.eta_pos,wide])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent 0/2-par.β-loss)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent 0/2-par.β-loss)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro v
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent 0)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block 0) grade g Fout smoothFout αt slopePos slopeOne
      0 par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order 0 J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.λ quote.gaussianValue anchors.productMassFee joint
      bound γ slow scalar ratePos anchors.productMassFee_one quote.margin_pos
      ((le_max_right _ _).trans (le_max_right _ _)) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (quote.unit:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

include hh rawSmooth in
/-- Read the initial polynomial on the square partition of the reached state.
The same installed amplitude fits the two previously purchased entries, and
each angular label keeps the initial MTJ quote's strictly positive density. -/
theorem OriginalTerminalTemplates.Anchors.first_quoted_density_on_run (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (par:PhysicalFeedbackParameters n 0) (bill guard Λ entry H maxμ:ℝ) (hg:0<guard)
    (entryOne:entry≤1) (bufferAt:∀a w:ℝ,0<a→a≤entry→0<w→w≤1→
      2*(w*a^(blockExponent 0/2048))≤atlas.radius)
    (slopePos:0<αt) (slopeOne:αt≤1) (slopeBought:αt≤maxμ)
    (grade:(blocks.block 0).grade=Checks.outputGrade (blockExponent 0))
    (exp:(blocks.block 0).ε=blockExponent 0/2048) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fee:=quote.solvedSourceFees geometry
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      (blocks.block 0).grade J L α₀ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+32) Λ entry H maxμ →
    InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
    ∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ),
    installedQuarticAmplitude atlas blocks request guard hg≤entry →
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry par 32 atlas.radius fee J →
    (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀state:stateᶠ,
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) 0 state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg 0 →
      ‖state.low atlas centers terminalWidth‖≤guard →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
        (quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0)) state →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block 0) g Fout
        smoothFout αt slopePos slopeOne 0 par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          let hostPrice:=max 1 (tol+quote.Kfast+quote.η)
          let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
            max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max hostPrice hostPrice)) 2))^J
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z joint) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  have orderPaid:max 1 (J+513)+1≤quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0):=by
    obtain ⟨a,b⟩:=native_quartic_moment_orders n 0 m₁
    change 1≤J at a
    change J+514≤_ at b
    omega
  exact anchors.first_quoted_density_on_flight (hh:=hh) (rawSmooth:=rawSmooth) (seed:=seed)
    (spray:=spray) (q:=q) (U:=U) (names:=names) (rooms:=rooms) (width:=width)
    (pulseWidth:=pulseWidth) (place:=place) (seeds:=seeds) (doors:=doors) (core:=core)
    (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
    isHaar compact mass quote geometry cover par par.η le_rfl
    (gaussian_flight_exponent par (Or.inl rfl) (by linarith only [par.eta_pos]))
    (quarticFeedbackOrder m₁ (nativeGridFeedbackDepth n 0)) orderPaid
    bill guard Λ entry H maxμ hg entryOne bufferAt slopePos slopeOne slopeBought grade exp

/-- The primitive budget for a positive block uses its own canonical grade,
the priced spatial derivatives on that block, and the same scalar as the first block. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.stageSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (stage J:ℕ) (slow joint:ℝ) : ℕ→ℝ×ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas stage J) anchors.productMassFee joint
    quote.λ quote.gaussianValue bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

/-- The finite partition and its positive density fields on the actual
installed map and on a single reference budget. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStagesWithOrders
    (grades:PaidMaterialGrades n)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStages
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry ∧
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_with_orders
    (grades:PaidMaterialGrades n) (interpolation:Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro orders initialEntry
  obtain ⟨slow,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states⟩:=run
  let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroCost:costs 0=quote.solvedSourceFees geometry:=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  refine ⟨slow,jointCost,zeroCost,?_⟩
  intro ceiling ceilingPos
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,old,oldPaid,oldZero,_,oldTable,points⟩:=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:ℕ=>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:ℕ):0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:ℕ):caps k≤old k:=by
    by_cases z:k=0
    · simp [caps,z]
    · simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:ℕ):0<caps k ∧ caps k≤request k:=by
    refine ⟨?_,(below k).trans (oldPaid k).2⟩
    by_cases z:k=0
    · simpa only [caps,if_pos z] using (oldPaid k).1
    · simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine ⟨small,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_⟩
  · intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))≤ceiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude≤entry stage:=by
    by_cases z:stage=0
    · subst stage
      change _≤physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroCost]
      exact initial.trans initialEntry
    · have smallAt:caps stage≤entry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block stage).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.β-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.β-lossAt stage≤blockExponent stage/2-par.β-par.η by linarith only [wide stage])
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) ∧
        R.packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:ℝ) true := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawJet,damping,jointPrice,plan⟩:=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawJet jointPrice
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
      menu.radius forcing (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window physicalBall
      (fun z hz=>signed z (by rwa [equals]))
    have active:room.active⊆W.domain:=by rw [equals]; exact room.subset
    have obs:room.active⊆site.obs i:=by
      intro z hz
      have outer:z∈Metric.closedBall (y xm) (2*t):=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
      exact (observed outer).1
    let f:=menu.slots anchors (hx xm) _ _ _
    have eqn:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at eqn
    refine ⟨room,rfl,?_,rfl,obs,_,f,eqn.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      fun z h=>W.cost z (active h),fun z h=>W.margin z (active h),rawJet w short room.active active,
      (congrArg (fun rad=>P.PolynomialGaussianBounds rad quote.λ quote.gaussianValue) menu.radius).mp damping,
      fun Z sub=>jointPrice w short wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave⟩
    change Metric.closedBall (y xm) (2*(t/4))⊆_
    rwa [show 2*(t/4)=t/2 by ring]
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  refine ⟨R,E₀,kept,bumps,?_,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent stage≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.β-lossAt stage≤x/2-par.β by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro v
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.λ quote.gaussianValue anchors.productMassFee (jointCost stage)
      bound γ (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry ∧
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.λ quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro orders initialEntry
  obtain ⟨slow,jointCost,zeroCost,pick⟩:=quote.all_reached_densities_with_orders
    (grades:=PaidMaterialGrades.blockGrades n) (interpolation:=false)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover
    L α₀ guard hg request starts slopePos slopeOne parAt (fun k=>(parAt k).η) (fun _=>le_rfl)
    (fun k=>by change (parAt k).η≤2*(parAt k).η; linarith only [(parAt k).eta_pos])
    comparison velocity ordinary run initialEntry
  obtain ⟨slot,slots,states⟩:=pick (fun _=>1) (fun _=>zero_lt_one)
  refine ⟨slow,jointCost,zeroCost,slot,slots,?_⟩
  intro centers
  obtain ⟨small,caps,paid,same,first,_,table,reached⟩:=states centers
  exact ⟨small,caps,paid,same,first,table,reached⟩

section DensityStageWindows

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09
open scoped NNReal

local notation "runOrd" t => (fun k : Fin bCount => prefixRatio t k.castSucc)
local notation "runPulse" t => prefixRatio t (Fin.last bCount)
local notation "runDebit" t => Hdebit ε (runOrd t) (runPulse t) (totalRatio τ t) strength

variable (charge : ℝ) (schedule : Fin (bCount+1)→ℝ)
  (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((runDebit schedule).family A) A price η u)
  (chosenSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names)
local notation "runColumns" => actualGraphColumns innerData f u physicalHeight s pl.immersive pl.door weak member₄
local notation "runTrajectory" => realize (n:=n) innerData runColumns initial width
  (fun k => A*prefixRatio schedule k.castSucc) pulseWidth (A*(runPulse schedule))
local notation "runLocal" => Window (Register n) (physicalTerminalLabels (runDebit schedule))
  (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityRun
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.DensityStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityWindows
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.DensityRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps


/-- Keep the doors and normal columns selected by the quartic history while
passing its constant flight of size 32 to the density recursion. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_windows
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (source:quote.QuarticWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.DensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  exact quote.all_reached_densities (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap₁)
    (τ:=τ) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    charts compact isHaar heightOk.1 geometry cover L α₀ guard hg request starts μpos μone
    parAt comparison velocity ordinary (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityRunWithOrders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.DensityStagesWithOrders (grades:=grades) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt lossAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityWindowsWithOrders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.DensityRunWithOrders (grades:=grades) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt lossAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps


/-- Keep the doors and normal columns selected by the quartic history while
passing its constant flight of size 32 to the density recursion. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_windows_with_orders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss true (parAt stage) (blockExponent stage) (lossAt stage))
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (source:quote.QuarticWindowsWithOrders (grades:=grades) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.DensityWindowsWithOrders (grades:=grades) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund)
      geometry parAt lossAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  exact quote.all_reached_densities_with_orders (grades:=grades) (interpolation:=true) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap₁)
    (τ:=τ) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    charts compact isHaar heightOk.1 geometry cover L α₀ guard hg request starts μpos μone
    parAt lossAt wide sampled comparison velocity ordinary (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid

end DensityStageWindows

/-- A single labelled Gaussian family supplies all correction stages on the
funded metric history. Each state uses its own finite partition for both bands. -/
def OriginalTwoBandDensityInstallation {tol:ℝ} (samplingRadius:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∃ early>0,∀ parAt:(∀stage,PhysicalFeedbackParameters n stage),
      let par:=parAt 0
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
            quote.DensityWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalTwoBandDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,?_⟩
  intro parAt par entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=entries par
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.density_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices numeric.2.2.2.1 windows


include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_two_band_density
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalTwoBandDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices


/-- The shared physical Gaussian table with the full observation grade,
the preselected Taylor cutoff and the uniform exponent for both bands. -/
def OriginalFixedFlightDensityInstallation {tol:ℝ} (samplingRadius:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ parAt:∀stage,PhysicalFeedbackParameters n stage,
      let par:=parAt 0
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∃ taylorEntry>0,taylorEntry≤1 ∧
        (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
          let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
            quote.DensityWindowsWithOrders (grades:=PaidMaterialGrades.fixedFlight n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt (fun k=>blockExponent k/640-(parAt k).β) μpos μone initial hp room positive
                L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

theorem physical_fixed_flight_loss {stage:ℕ} (par:PhysicalFeedbackParameters n stage) :
    let loss:=blockExponent stage/640-par.β
    par.η≤loss ∧ materialWindowLoss true par (blockExponent stage) loss ∧
      blockExponent stage/2-par.β-loss=blockExponent stage/2-blockExponent stage/640 := by
  intro loss
  have nβ:0≤2*(n:ℝ)*par.β:=mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le
  have det:=par.determinant_loss
  dsimp only [physicalFeedbackMargin] at det
  refine ⟨?_,?_,?_⟩
  · dsimp only [loss]
    linarith only [det,nβ,par.fine_width,blockExponent_pos stage]
  · change blockExponent stage-blockExponent stage/256≤blockExponent stage-2*par.β-2*loss
    dsimp only [loss]
    linarith only [blockExponent_pos stage]
  · dsimp only [loss]
    ring

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalFixedFlightDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt par K eps hK heps
  obtain ⟨taylor,hTaylor,taylorOne,ratios,first⟩:=entries par K eps hK heps
  refine ⟨taylor,hTaylor,taylorOne,ratios,?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=first
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.density_windows_with_orders (grades:=PaidMaterialGrades.fixedFlight n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _)) windows

include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_fixed_flight_density
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalFixedFlightDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer firsts hn hz prices program
  have outer (i:Site):tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer firsts hn hz solve prices

end FirstReachedDensity

#print axioms PreferredMeasuredGaussianProgram.installed_fixed_flight_density
#print axioms PreferredMeasuredGaussianProgram.installed_two_band_density
#print axioms OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation
#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities
#print axioms OriginalTerminalTemplates.Anchors.first_quoted_density_on_run

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
