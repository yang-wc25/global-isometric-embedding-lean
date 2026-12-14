import CriticalEmbedding.Coefficients.NativeOriginalInstalledCorrection
import CriticalEmbedding.Feedback.MeasuredInstallationAccuracy

/-!
# Two actual residual tolerances on the original installed graph

Choose the copy charge and the metric allowance before the blocks.
The fine request only serves to obtain one actual graph. Reuse its
doors, collars, invoices and all prefix readings at the coarser outer
amplitude. The same graph supplies both the complete raw tensor and
the smaller value required for the first measured execution.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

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
private local instance measuredOrigRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance measuredOrigSqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance measuredOrigCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) measuredOrigInstalledFormNorm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    SeminormedAddCommGroup (ChartForm Z) := inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

section
open Installation.PolarGap
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance measuredOrigOldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance measuredOrigOldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance measuredOrigOldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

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
private abbrev measuredOrigInstalledRawDecode :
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
  seed orderₚ radius₁ B spray (measuredOrigInstalledRawDecode (n := n) q) pulse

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

private abbrev measuredOrigInstalledWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => measuredOrigInstalledWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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

private local instance measuredOrigNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
private abbrev measuredOrigInstalledChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => measuredOrigInstalledChartPull atlas i
open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j, 0 < analytic j)
  (guard : ℝ) (hg : 0 < guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev measuredOrigInstalledFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "grade" => measuredOrigInstalledFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (entrySpec).1 (entrySpec).2.1
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => measuredOrigInstalledWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

@[reducible] private local instance (priority := 2500) measuredRowsRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- Use the prescribed metric itself for the height test. -/
def measuredOriginalDistance (metric : Reference.Draft.Metric n M) : M → M → ℝ :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨metric.toRiemannianMetric⟩
  fun x y ↦ (riemannianEDist IM x y).toReal

/-- Both tensor estimates and the height margin are read on one specified map.
Keeping this map explicit avoids unfolding the full history in each projection. -/
def MeasuredTerminalReadout (ag : BufferedScalarAtlas «ι» n M)
    (metric : Reference.Draft.Metric n M) (large : 7 ≤ n) (ch dh : ℝ)
    (e : Installation.FiniteInstallationFamily.Scale) (μ : ℝ) (F : M → Target)
    (lastOrder : ℕ) (target amp : ℝ) : Prop :=
  0 < μ ∧ μ ≤ 1 ∧
  Reference.Draft.heightMargins (criticalHeightReadout n large ∘ F)
    (measuredOriginalDistance metric) (ch/2) (dh/2) ∧
  (∀ (centers : «ι» → Model) i y, y ∈ ag.observationSet centers e i →
    ‖chartHistoryTensor metric ((e:ℝ)*μ) F
      (ag.nativeCharts centers e i) y‖ ≤ target*amp) ∧
  ∀ (centers : «ι» → Model) i y, y ∈ ag.observationSet centers e i →
    ∀ k ≤ lastOrder, ‖iteratedFDeriv ℝ k
      (chartTensorField (ag.nativeCharts centers e i)
        (originalTransferDemand metric F ((e:ℝ)*μ) amp).val) y‖ ≤
          min target (amp^(33/32:ℝ))

private theorem measured_terminal_from_height (ag : BufferedScalarAtlas «ι» n M)
    (metric : Reference.Draft.Metric n M) (large : 7 ≤ n) (ch dh : ℝ)
    (e : Installation.FiniteInstallationFamily.Scale) (μ : ℝ) (F : M → Target)
    (_smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (lastOrder : ℕ) (target amp : ℝ) (posμ : 0 < μ) (oneμ : μ ≤ 1)
    (read : measuredOriginalDistance metric = measuredOriginalDistance metric →
      Reference.Draft.heightMargins (criticalHeightReadout n large ∘ F)
        (measuredOriginalDistance metric) (ch/2) (dh/2) ∧ Topology.IsClosedEmbedding F)
    (value : ∀ (centers : «ι» → Model) i y, y ∈ ag.observationSet centers e i →
      ‖chartHistoryTensor metric ((e:ℝ)*μ) F
        (ag.nativeCharts centers e i) y‖ ≤ target*amp)
    (demand : ∀ (centers : «ι» → Model) i y, y ∈ ag.observationSet centers e i →
      ∀ k ≤ lastOrder, ‖iteratedFDeriv ℝ k
        (chartTensorField (ag.nativeCharts centers e i)
          (originalTransferDemand metric F ((e:ℝ)*μ) amp).val) y‖ ≤
            min target (amp^(33/32:ℝ))) :
    MeasuredTerminalReadout ag metric large ch dh e μ F lastOrder target amp :=
  ⟨posμ,oneμ,(read rfl).1,value,demand⟩

/-- The readout uses the actual installed height and original metric.
The target is computed from the original measured entrance. -/
def OriginalMeasuredTerminal (order₀ : ℕ) (tolerance : {v:ℝ // 0 < v}) : Prop :=
  let target := (firstDemandPrice atlas (blocks.block 1).grade tolerance ⟨entry,(entrySpec).1⟩ : ℝ)
  MeasuredTerminalReadout atlas g h₇ cb db terminalWidth αt Fout order₀ target entry

/-- Preserve every paid component and the complete positive reference
table when returning from the finer tolerance. -/
def OriginalMeasuredHistory (order₀ : ℕ) (tolerance : {v:ℝ // 0 < v}) (initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) bank₀ (criticalF u) grade t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAtOrder (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) order₀ ∧
        OriginalMeasuredTerminal (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) order₀ tolerance ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            G ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) bank₀ (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- Obtain the measured entrance from the original installation. The
first two grades are both covered at the same width for every center.
No reference, failed state or selected first edge enters the request. -/
theorem elect_original_measured_rows_before_blocks
    (rawOrder : ℕ → ℕ) (cover : ∀ G, G ≤ rawOrder G) (shapeOrder : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s (measuredOriginalDistance g) cb db lim χ weight weak fields) :
    ∃ U : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),
      (∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=measuredOrigInstalledRawDecode (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge) ∧

      ∃ metricCap>(0:ℝ), WeightMetricAllowance g atlas metricCap ∧
      ∀ blocks : PhysicalTransferBlocks atlas,
        let order₀ := max (shapeOrder+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
        let G := rawOrder order₀
        ∀ (request common : ℕ → ℝ) (req : ∀ i, 0 < request i) (posCommon : ∀ i, 0 < common i)
          (size : ℝ) (positiveSize : 0 < size) (tolerance : {v:ℝ // 0 < v}),
        ∃ (input : ℕ → ℝ) (live : ∀ i, 0 < input i),
        (∀ i, input i ≤ request i) ∧ (∀ i, 0 < i → input i = request i) ∧
        input 0≤metricCap ∧ input 0≤measuredExitCap atlas blocks 0 ∧
        let budget := nativeFirstGridBudget atlas blocks input common size positiveSize
        let budgetLive := fun i ↦
          (nativeFirstGridBudget_bounds atlas blocks input common live posCommon size positiveSize i).1
        ∃ minimum≥(1:ℝ),∀ held≥minimum,
        ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
        ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
        ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
          ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
          ∃ pl : OriginalGraphAt g₀ g h₇ height s (measuredOriginalDistance g) cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
              (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=budget) (hα:=budgetLive)
              (guard:=size) (hg:=positiveSize) U order₀ tolerance initialPrice shapeOrder G charge fund upper lower stages column bill hist fees held τ t A fee η u pl := by

  classical
  obtain ⟨U,charge,hcharge,invoices,elect⟩ := elect_original_components_before_blocks
    (atlas:=atlas) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    rawOrder cover shapeOrder refSmooth refImm regular ranged hsf hds hd outer layer
    (@firsts) hn hz solved prices
  obtain ⟨mc,mp,metric,choose⟩ := measured_first_allowance g atlas
  refine ⟨U,charge,hcharge,invoices,mc,mp,metric,?_⟩
  intro blocks order₀ G request common req posCommon size positiveSize tolerance
  obtain ⟨input,live,below,keep,atZero,exitCap⟩ := choose blocks request req
  refine ⟨input,live,below,keep,atZero,exitCap,?_⟩
  intro budget budgetLive
  have gradeFits : (blocks.block 0).grade ≤ order₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨fine,finePos,_,_,small,tle,_,pay⟩ :=
    measured_installation_accuracy atlas blocks input common live posCommon size positiveSize tolerance
  obtain ⟨minimum,hmin,buy⟩ :=
    elect blocks order₀ gradeFits le_rfl fine finePos size positiveSize mc metric (small.trans atZero)
  refine ⟨minimum,hmin,?_⟩
  intro held hheld
  obtain ⟨initialPrice,hip,upper,lower,hlo,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,rates⟩ :=
    buy held hheld
  refine ⟨initialPrice,hip,upper,lower,hlo,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,τCap,t,ht,maxA,hmax,under,fee,hfee,pick⟩ :=
    rates ratioCap hr (min amplitudeCap 1) (lt_min ha zero_lt_one)
  refine ⟨τ,hτ,τCap,t,ht,maxA,hmax,under.trans (min_le_left _ _),fee,hfee,?_⟩
  intro A hA
  have ratioPos : 0 < totalRatio τ t :=
    mul_pos hτ.1 (Finset.prod_pos fun j _ ↦ (ht j).1)
  have ratioOne : totalRatio τ t ≤ 1 :=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _ ↦ (ht j).1.le) (fun j _ ↦ (ht j).2))).trans hτ.2
  have slopePos := mul_pos hA.1 ratioPos
  have slopeOne := (mul_le_of_le_one_right hA.1.le ratioOne).trans
    (hA.2.le.trans (under.trans (min_le_right _ _)))
  obtain ⟨η,hη,u,pl,history⟩ := pick A hA
  refine ⟨η,hη,u,pl,?_⟩
  intro bound hb
  obtain ⟨base,boundBase,unitBase,rawTables,width,p,e,finePaid,doors,fineEntry,geometry,allRows,
    err,initialRows,fineFixed,cap,fineBound,reads,starts,components⟩ := history bound hb
  have quarter := div_le_div_of_nonneg_right tle (show (0:ℝ) ≤ 4 by norm_num)
  have tables := raw_horizontal_at_outer_accuracy rawTables tle
  have payment := finePaid.at_outer_accuracy quarter
  have fixed := fineFixed.at_outer_accuracy quarter
  have capBound := fineBound.trans (prefix_cap_at_outer_accuracy quarter)
  have spec := installedQuarticAmplitude_spec atlas blocks budget budgetLive size positiveSize
  refine ⟨base,boundBase,unitBase,tables,width,p,e,payment,doors,?_,?_,geometry,allRows,err,
    initialRows,fixed,cap,capBound,reads,starts,components⟩
  · intro centers
    obtain ⟨narrow,jets,_,elliptic,fineZero,fineLow⟩ := fineEntry centers
    have actual := pay order₀ gradeFits g _ geometry.1 centers e narrow (A*totalRatio τ t) jets
    have outerZero := PhysicalIterationState.first_low atlas centers e _ spec.1 spec.2.1
    refine ⟨narrow,actual.2.1,actual.1,elliptic,outerZero,?_⟩
    rw [outerZero.trans fineZero.symm]
    exact fineLow
  · let amp := installedQuarticAmplitude atlas blocks budget size positiveSize
    let target := (firstDemandPrice atlas (blocks.block 1).grade tolerance ⟨amp,spec.1⟩ : ℝ)
    -- Infer the map from this very installation before matching the outer
    -- conclusion, whose terminal map is written with different local abbreviations.
    have package := measured_terminal_from_height atlas g h₇ cb db e (A*totalRatio τ t)
      _ geometry.1 order₀ target amp slopePos slopeOne geometry.2.2
    refine package ?_ ?_
    · intro centers
      obtain ⟨narrow,jets,_⟩ := fineEntry centers
      exact (pay order₀ gradeFits g _ geometry.1 centers e narrow (A*totalRatio τ t) jets).2.2.1
    · intro centers
      obtain ⟨narrow,jets,_⟩ := fineEntry centers
      exact (pay order₀ gradeFits g _ geometry.1 centers e narrow (A*totalRatio τ t) jets).2.2.2

#print axioms elect_original_measured_rows_before_blocks

end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
