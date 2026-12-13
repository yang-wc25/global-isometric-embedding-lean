import CriticalEmbedding.Endpoint.RegisteredReturnCovectors
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Correction.Phase1.OccupationDivisionChecks
import CriticalEmbedding.Correction.Phase1.HermiteTensorSpan
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase
import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaIncidence
import CriticalEmbedding.NewBatch07.Sublevel.UniformRadialSublevel
import CriticalEmbedding.NewBatch07.Sublevel.AffineDensity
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
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
local instance shapeElectionRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
local instance shapeElectionSqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
local instance shapeElectionCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

theorem registeredAddressBounds {A X Y : Type*}
    [PseudoMetricSpace A] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (v w : A × X × Y) {r : ℝ} (h : _root_.Dist.dist v w < r) :
    _root_.Dist.dist v.1 w.1 ≤ r ∧ ‖v.2.1 - w.2.1‖ ≤ r ∧ ‖v.2.2 - w.2.2‖ ≤ r := by
  change max (_root_.Dist.dist v.1 w.1) (max (_root_.Dist.dist v.2.1 w.2.1) (_root_.Dist.dist v.2.2 w.2.2)) < r at h
  rw [dist_eq_norm v.2.1 w.2.1, dist_eq_norm v.2.2 w.2.2] at h
  exact ⟨(max_le_iff.mp h.le).1, max_le_iff.mp (max_le_iff.mp h.le).2⟩

theorem election_active_mono {A I X Y : Type*} [Fintype A]
    (back : I → X → Y) (y : Y) {s t : A → I} {K H : A → Set X}
    (same : ∀ a, s a = t a) (sub : ∀ a, K a ⊆ H a) :
    ((Finset.univ.filter (fun a => y ∈ back (s a) '' K a)).card : ℝ) ≤
      ((Finset.univ.filter (fun a => y ∈ back (t a) '' H a)).card : ℝ) := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hu, h⟩ := Finset.mem_filter.mp ha
  rw [same a] at h
  exact Finset.mem_filter.mpr ⟨hu, Set.image_mono (sub a) h⟩

theorem outer_support_of_two_layers {I₁ X₁ : Type*} [TopologicalSpace X₁]
    {a₁ a₂ a₃ : I₁ → X₁ → ℝ}
    (chain : ∀ i, tsupport (a₁ i) ⊆ interior {x | a₂ i x = 1} ∧
      tsupport (a₂ i) ⊆ interior {x | a₃ i x = 1}) :
    ∀ i, tsupport (a₁ i) ⊆ interior {x | a₃ i x = 1} := by
  intro i x hx
  have h₂ : a₂ i x = 1 := interior_subset ((chain i).1 hx)
  exact (chain i).2 (subset_tsupport (a₂ i) (show a₂ i x ≠ 0 by
    simpa only [h₂] using (one_ne_zero : (1:ℝ)≠0)))

theorem election_grid_jac (k : ℕ) {h t d β : ℝ} (hh : 0 < h) (hd : 0 < d)
    (stepEq : t = d * h^β) : (t / d)^k = h^((k:ℝ) * β) := by
  have hq : t / d = h^β := (div_eq_iff hd.ne').2 (stepEq.trans (mul_comm _ _))
  rw [hq, ← Real.rpow_natCast (h^β) k, ← Real.rpow_mul hh.le, mul_comm β (k:ℝ)]

theorem registeredTracePart {b : Bool} {A B C «D» : Prop}
    (h : MaterialEstimateWithRows b A (B ∧ C)) (n : «D») : MaterialEstimateWithRows b «D» B := by
  cases b
  · exact n
  · exact ⟨n,h.2.1⟩

/-- The optional receipts belong to the room and width already selected for the stage. -/
def radialStageEvidence (keep : Bool) (one receipts prices : Prop) : Prop :=
  match keep with
  | false => prices
  | true => one ∧ receipts ∧ prices

theorem radialStageEvidence_intro (keep : Bool) {one receipts prices : Prop}
    (lower : one) (witnesses : receipts) (paid : prices) :
    radialStageEvidence keep one receipts prices := by
  cases keep
  · exact paid
  · exact ⟨lower, witnesses, paid⟩

theorem radialStageEvidence_forget {one receipts prices : Prop}
    (evidence : radialStageEvidence true one receipts prices) :
    radialStageEvidence false one receipts prices := by
  exact evidence.2.2

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
local instance shapeElectionOldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
local instance shapeElectionOldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
local instance shapeElectionOldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
local instance shapeElectionSprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
open SliceCoordinates DirectedMasterFunding Endpoint.InvoicePrimitives CriticalEmbedding.ThirdBatch07.TerminalMixedGram
abbrev electionRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm
local notation "ℓₑ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (electionRawDecode (n := n) q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Qₑ" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (electionRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)) (u : M → (ReferenceAmbient n))

local notation "H₁ₑ" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((H₁ₑ).family (n := n) A) A price η u
local notation "physicalₑ" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ₑ ∧ (Th τ).install H₁ₑ=H₁ₑ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ₑ a x v w=(H₁ₑ).family a x v w)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : (OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u))

abbrev electionWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => electionWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialₑ" => referenceGraph u physicalHeight s
local notation "columnsₑ" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "validₑ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1


local notation "αₑ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "stₑ" => realize (n := n) innerData columnsₑ initialₑ width αₑ pulseWidth αp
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
local notation "rowsₑ" => historyDebit (n := n) innerData columnsₑ initialₑ width αₑ pulseWidth αp
local notation "slopeₑ" => historySlope αₑ αp
local notation "carryₑ" => realize_carries innerData columnsₑ initialₑ width αₑ pulseWidth αp validₑ doors bCount
local notation "priorₑ" => stₑ bCount
local notation "speedₑ" => incomingPulseMark innerData columnsₑ initialₑ priorₑ validₑ carryₑ pulseWidth
local notation "timeₑ" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speedₑ x))
local notation "tableₑ" => Th timeₑ
local notation:max "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((tableₑ).residualGram H₁ₑ A x v w) +
  ∑ i∈(H₁ₑ).axes,formalTrigMean ((tableₑ).masterGram H₁ₑ A i x v w))
local notation "movesₑ" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (stₑ j).F)
local notation "errsₑ" => ActualMetricHistory.stageError movesₑ rowsₑ slopeₑ

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width αₑ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψₑ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => (speedₑ x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ₑ z m raw rawSmooth ε ψₑ
  tableₑ lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paidₑ" => criticalHistoryColumns «D» h₇ columnsₑ
local notation "preₑ" => historyMap (n := n) innerData paidₑ physicalₑ width αₑ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap tableₑ H₁ₑ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice preₑ terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local instance shapeElectionElectionNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁ₑ
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation:max "pullₑ" i:arg => ((atlas.chart i).symm : Model → M)
local notation:max "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pullₑ i) ε ψₑ
  (terminalDebitChartData H₁ₑ (pullₑ i))
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ₑ z m raw ε ψₑ
  (pullₑ i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData tableₑ (pullₑ i)) (terminalDebitChartData H₁ₑ (pullₑ i))
    (fun y => lastLift ((pullₑ i) y)) id id (fun j => paidPhase j ∘ (pullₑ i)) (fun j => paidStrength j ∘ (pullₑ i))
    (preₑ ∘ (pullₑ i)) (startAt i win fund rad))

variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entryₑ" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "gradeₑ" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entryₑ (entrySpec).1 (entrySpec).2.1
local notation:max "Prefix" a:arg => nativePrefixGramError innerData paidₑ physicalₑ width αₑ pulseWidth αp (atlas.chart a)
local notation:max "receiptₑ" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := electionRawDecode (n := n) q)
    (atlas := atlas) i gradeₑ U (fun _ => charge) hist c₀ c₁ held

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation:max "ordₑ" t:arg => (fun i : Fin bCount => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t


local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ordₑ t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => electionWindowRecipe («D» := «D») (raw := raw) (z := z)
  (m := m) (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation:max "colₑ" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation:max "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φₑ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε


open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation:max "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names
local notation "fractionₑ" => fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j)
local notation:max "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation:max "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)


open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

/-- Keep the extreme widths and funded centers together with the
first-table estimate and the joint demand/shape state at every block. -/
def OriginalSmoothedShapeHistory (radius L₀ α₀ : ℝ) (shapeOrder G : ℕ) (charge fund bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u pl,∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entryₑ gradeₑ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (colₑ held u pl)
      let run := realize (n:=n) (recipe held) (colₑ held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) gradeₑ t τ (entryₑ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ordₑ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ordₑ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ordₑ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entryₑ ∧
        ∃ cap : ℝ,cap≤τ^2*(entryₑ/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ordₑ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalRefinedShapeStates (names:=names) (rooms:=rooms)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
              (ratios:=ordₑ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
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
  exact original_refined_shape_states (width:=width) (pulseWidth:=p) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=pl) (seeds:=seeds) (doors:=doors) (seed:=seed) (spray:=spray)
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
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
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
      hsf hds hd outer layer (@firsts) hn hz solved prices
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
  [FiniteDimensional ℝ Fibre] (tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation:max "signedShell" basis₀:arg chart:arg i:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) tensor g (originalCutoffBody atlas chart i)


section NormalMeanConsumer

local notation "Stateₙ" => PhysicalIterationState (n:=n) (M:=M)

variable (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)
variable (fund cap τ : ℝ)

local notation:max "measuredRow" a₀:arg c₀:arg w₀:arg small₀:arg j₀:arg p₀:arg =>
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
    ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u
        (A*totalRatio τ t) entryₑ gradeₑ base ∧
      ∃ (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),(∀ k,(width k:ℝ)≤base) ∧
        (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
        let trajectory := realize (n:=n) (recipe held) (colₑ held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F e (A*totalRatio τ t) ∧
          OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entryₑ ∧
          ∃ savedCap : ℝ,savedCap≤τ^2*(entryₑ/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι»→Model→Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (∀ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalSignedIteration (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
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
      ∃ (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),(∀ k,(width k:ℝ)≤bound) ∧
        (p:ℝ)≤bound ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
        let trajectory := realize (n:=n) (recipe held) (colₑ held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F e (A*totalRatio τ t) ∧
          ∃ savedCap : ℝ,savedCap≤τ^2*(entryₑ/4)/((bCount:ℝ)+2) ∧
          ∃ starts : «ι»→Model→Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (∀ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
            OriginalNormalMeanIteration (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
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
    (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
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
    (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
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
    (ratios:=ordₑ t) (rp:=pulseR t) (rt:=totalRatio τ t) (strength:=held)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (spray:=spray) (g:=g)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
        ∀ (centers : «ι»→Model) (scale : Installation.FiniteInstallationFamily.Scale) (small : (scale:ℝ)≤1)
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
    (height₀ : M→CriticalEmbedding.E Qₑ) (cb₀ db₀ : ℝ) (positiveCb : 0<cb₀) (positiveDb : 0<db₀) :
    ∃ reserve : ℝ,0<reserve ∧ (‖criticalHeightReadout n h₇‖*price₀)*reserve<cb₀/2 ∧
      2*((‖criticalHeightReadout n h₇‖*price₀)*reserve)<db₀/2 ∧
      ∀ comparison velocity : ℕ→ℝ≥0,∀ chosen : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices chosen comparison velocity →
        ∀ (room : ℝ) (roomPos : 0<room),room≤reserve →
        ∀ (initial : ℕ→ℝ) (initialPos : ∀ j,0<initial j) (β : ℕ→ℝ),
          (∀ j,0≤β j) → (∀ j,2*β j≤blockExponent j/4096) →
        ∀ (F : M→Target) (scale : Installation.FiniteInstallationFamily.Scale) (amplitude : ℝ),0<amplitude → amplitude≤1 →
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

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
