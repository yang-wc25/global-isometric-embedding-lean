import CriticalEmbedding.Coefficients.NativeBufferedGraphEntry
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance
import CriticalEmbedding.Coefficients.NativeElectedMetricHistory
import CriticalEmbedding.Coefficients.NativeCriticalHistoryTransport
import CriticalEmbedding.Coefficients.NativeSignedGraphElection
import CriticalEmbedding.Endpoint.NativeInstallationEntry

/-! The first correction state uses the paid integer fields, one
reference rotation, the literal critical-target prefix, and the
complete funded last map. Its slow table is chosen before the absolute
widths. The remaining estimates are the actual preterminal Gram price
and the terminal-window residuals. -/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option profiler true
set_option profiler.threshold 500
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  let : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)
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
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i

open SliceCoordinates (electedSliceColumn electedFourierTable)
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference
  Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=H₁.family a x v w)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "validCols" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j ≤ «D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
  let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s place.immersive place.door weak
    (fun i x _ => fields.2.2.2.1 i x)
  let st₀ := realize (n := n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (st₀ j).F (st₀ (j+1)).F)
local notation "rows" => historyDebit (n := n) innerData columns initial width α pulseWidth αp
local notation "slope" => historySlope α αp
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp validCols doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior validCols carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "table" => Th time
local notation "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((table).residualGram H₁ A x v w) +
  ∑ i ∈ (H₁).axes, formalTrigMean ((table).masterGram H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (st j).F)
local notation "errs" => ActualMetricHistory.stageError moves rows slope

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

theorem original_critical_prefix_book (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) (x : M) (v w : TangentSpace IM x) :
    ((table).install H₁).family A x v w -
      (∑ j∈Finset.range (bCount+1),historyDebit (n := n) innerData paid physical width α pulseWidth αp j x v w) =
      zeroValue x v w := by
  have closed := (electedInnerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength orderₚ B spray (materialRawDecode q) time hn hz).2.1
  have eqs : (∑ j∈Finset.range (bCount+1),historyDebit (n := n) innerData paid physical width α pulseWidth αp j x v w)=
      ∑ j∈Finset.range (bCount+1),rows j x v w := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [critical_history_debit «D» h₇ innerData columns u height s width α pulseWidth αp j]
  rw [closed,eqs]
  exact original_elected_terminal_means (hh := hh) (place := place) (seed := seed)
    (spray := spray) (q := q) width pulseWidth doors hn hz x v w

/-- The map used by the endpoint is the funded map previously evaluated
on the displayed moving normal frame, including the full three-piece
terminal displacement. -/
theorem original_critical_terminal_map :
    Fout=terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
      (fun i x => terminalNamedAxis (lastLift x) i) invoice (moves (bCount+1)) terminalWidth αt strength := by
  have stages : pre=moves (bCount+1) := critical_history_map «D» h₇ innerData columns u height s width α pulseWidth αp _
  rw [stages]

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) (blocks : PhysicalTransferBlocks atlas)
  (analytic : ℕ → ℝ) (hα : ∀ i,0<analytic i) (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "grade" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (entrySpec).1 (entrySpec).2.1
local notation "observed" => (fun i => tsupport (atlas.cutoff i))

include hα in
/-- With the initially chosen rotation, the exact entrance amplitude
fixes the H2 accuracy. All orders and later caps see one placement,
and each radius is chosen before the ordinary/pulse widths. -/
theorem fixed_rotation_at_correction_amplitude
    (full : FixedRotationGraphProgram (hh := hh) (seed := seed) (spray := spray) (q := q)
      (chart := atlas.chart) (K := observed) (g := g) (g₀ := g₀) (h₇ := h₇)
      (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
      (χ := χ) (weight := weight) (weak := weak) (fields := fields))
    (positive : 0<strength) :
    ∃ L a₀ fee : ℝ,0<L ∧ 0<a₀ ∧ 0<fee ∧
      (∀ A : ℝ,Phase1.IsSmoothSymmetricTensor ((H₁).family (n := n) A) ∧
        ∀ (τ : M → Time) x v,|(Th τ).meanValue H₁ A x v v|≤L*A^2*g.inner x v v) ∧
      ∀ A∈Ioo 0 a₀,0<rt → ∃ η> (0:ℝ),∃ u : M → Amb,
        ∃ place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((H₁).family A) A fee η u,
          PlacedHistoryReadings (hh := hh) (B := B) (seed := seed) (spray := spray) (q := q) (μ := A*rt)
            (ratios := ratios) (rp := rp) (rt := rt) (strength := strength) place ∧
          ∀ (J : ℕ) (cap : ℝ), 0<cap → ∃ r : Installation.FiniteInstallationFamily.Scale,(r:ℝ)≤cap ∧ (r:ℝ)≤1 ∧
            RawHorizontalNativeTables atlas g₀ ((H₁).family A) u (A*rt) entry J r := by
  obtain ⟨L,a₀,fee,hL,ha,hf,price,buy⟩ := full ratios rp rt strength positive
  refine ⟨L,a₀,fee,hL,ha,hf,price,?_⟩
  intro A hA ht
  obtain ⟨η,hη,u,placed,jets,history⟩ := buy A hA (A*rt) (entry/2) (mul_pos hA.1 ht) (half_pos (entrySpec).1)
  refine ⟨η,hη,u,placed,history,?_⟩
  intro J cap hp
  obtain ⟨r,rc,unit,tables,_⟩ := placed.buffered_tables atlas jets J cap hp
  exact ⟨r,rc,unit,tables⟩

local notation "Prefix" a:arg => nativePrefixGramError innerData paid physical width α pulseWidth αp (atlas.chart a)
local notation "Local" => Window (Register n) (_root_.CriticalEmbedding.Endpoint.physicalTerminalLabels H₁) (Fin «D».beforePulse) (Fin 2)
  n (criticalDim n) (criticalDim n)

/-- The remaining working windows and their original Gram prices are
read from this very realization. All slow data, the two-slot identity,
both phase families, the Fourier separation and the raw graph come from
the original material election. -/
theorem original_installed_correction_entry
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap)
    (slopePos : 0<αt) (unit : αt≤1) (down : (terminalWidth:ℝ)≤pulseWidth)
    (small : (terminalWidth:ℝ)≤1) (centers : «ι» → Model)
    (oldSmooth : ContMDiff IM 𝓘(ℝ,Target) ∞ pre) (smoothLast : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (slowRadius : ℝ) (within : (terminalWidth:ℝ)≤slowRadius)
    (tables : RawHorizontalNativeTables atlas g₀ ((H₁).family A) u αt entry grade slowRadius)
    (U : «ι» → Set Model) (cost : ℝ) (opened : ∀ a,IsOpen (U a)) (low : cost≤entry/4)
    (early : ∀ a,JetBudget grade pulseWidth (U a) (U a) (Prefix a) (cost*αt^2))
    (windows : ∀ a y,y∈atlas.observationSet centers terminalWidth a →
      centers a+(terminalWidth:ℝ) • y∈U a ∧ ∃ (w : Local) (offset : Target) (tail : ℝ),
        w.scale=terminalWidth ∧ w.μ=αt ∧ IsOpen w.domain ∧ w.observations⊆w.domain ∧
        MapsTo w.point w.domain (atlas.chart a).target ∧
        terminalObservation w.center w.scale (centers a) terminalWidth y∈w.observations ∧
        EqOn (nativePosition (pre ∘ ((atlas.chart a).symm : Model → M)) w.center w.scale) w.old w.domain ∧
        EqOn (nativePosition (Fout ∘ ((atlas.chart a).symm : Model → M)) w.center w.scale)
          (fun z => (w.old+w.Z) z-offset) w.domain ∧
        JetBudget grade nativeScale w.domain w.observations w.residual tail ∧
        (∀ z∈w.domain,∀ v v', w.μ^2*w.main.mean (w.point z) v v' =
          terminalDebit (terminalFourierChartData table ((atlas.chart a).symm : Model → M))
            (terminalDebitChartData H₁ ((atlas.chart a).symm : Model → M)) A (w.point z) v v') ∧ tail≤entry/4) :
    (∀ a y,y∈atlas.observationSet centers terminalWidth a → ∀ j≤grade,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout (atlas.nativeCharts centers terminalWidth a)) y‖≤entry) ∧
    BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt))
      PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
      (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
    CurrentPhysicalEllipticity g Fout ∧ (start₀).low atlas centers terminalWidth=0 ∧ ‖(start₀).low atlas centers terminalWidth‖<guard := by
  have rd := electedInnerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength orderₚ B spray (materialRawDecode q) time hn hz
  have timed : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have hs := contMDiff_pi_module_iff.mp solved.2.1
  have actualTables : RawHorizontalNativeTables atlas g₀ (((table).install H₁).family A) u αt entry grade slowRadius := by
    rw [rd.2.1]
    exact tables
  exact native_installed_correction_entry atlas blocks g g₀ metricCap geom analytic hα first guard hg
    table H₁ rd.1 timed innerData paid physical width α pulseWidth terminalWidth u αp A αt strength
    slopePos unit down small centers (fun i => hs i.castSucc) (hs (Fin.last bCount))
    (original_critical_prefix_book (hh := hh) (seed := seed) (spray := spray) (q := q)
      (place := place) width pulseWidth doors hn hz)
    place.graph_smooth place.tensor lastLift id invoice oldSmooth smoothLast slowRadius within actualTables
    U cost opened low early windows

#print axioms original_critical_prefix_book
#print axioms fixed_rotation_at_correction_amplitude
#print axioms original_installed_correction_entry
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
