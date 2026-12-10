import CriticalEmbedding.Coefficients.NativePolarHistoryRegularity
import CriticalEmbedding.Coefficients.NativeFundedWindowPosition
import CriticalEmbedding.Coefficients.NativeElectedInitialCharge

/-! The original H2 graph and all its realized ordinary and pulse
stages are smooth immersions at their literal critical dimension.
On the same terminal window the actual funded correction has its
two-slot debit and its correct material-center offset. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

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
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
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
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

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
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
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
  seed orderₚ radius₁ B spray (materialRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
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
  let recipe₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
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
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.TerminalMetricBudget.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

include hh doors in
/-- The signed solution supplies both sets of phases of the native
recipe. The immersion of each successor is paid by its true polar door. -/
theorem original_prefix_smooth_immersions
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) :
    ∀ j≤bCount+1,
      let F := historyMap (n := n) innerData paid physical width α pulseWidth αp j
      ContMDiff IM 𝓘(ℝ,Target) ∞ F ∧ ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x) := by
  have realDoors := (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp).mpr doors
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have axes := actualHeightColumns_vertical_contMDiff (inventory_target_size (M := M) (n := n) (pos := pos) «D») innerData f u physicalHeight s
    place.smooth (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  have moved (i : Fin 4) : ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => (innerData).weight i x • (paid).weak i x) :=
    contMDiffOn_univ.mp (actualHeightColumns_weighted_weak_contMDiffOn (inventory_target_size (M := M) (n := n) (pos := pos) «D»)
      innerData f u physicalHeight s refSmooth refImm place.smooth place.immersive place.door weak member₄
      univ i (fields.2.2.2.2.2 i).contMDiffOn)
  have amp (i : Fin bCount) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((innerData).amplitude i) :=
    physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs i.castSucc
  have smooth := realized_history_maps_smooth innerData paid physical width α pulseWidth αp
    place.graph_smooth place.graph_immersive realDoors amp (fun i => φ i.castSucc) axes.1 axes.2
    fields.1 moved contMDiff_const (φ (Fin.last bCount))
  have inj := realized_history_immersions innerData paid physical width α pulseWidth αp place.graph_immersive realDoors
  exact fun j hj => ⟨smooth j hj,inj j hj⟩

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) (a : «ι»)
local notation "oldChart" => atlas.chart a
local notation "pull" => ((oldChart).symm : Model → M)
local notation "Hchart" => terminalDebitChartData H₁ pull
local notation "plan" => nativeInvoicePlan (N := criticalDim n) «D» z m raw pull ε ψ Hchart
local notation "Local" => Window (Register n) (physicalTerminalLabels H₁) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels H₁) (criticalDim n)
local notation "seedWindow" win:arg funds:arg paints:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  pull win funds paints
local notation "realWindow" win:arg funds:arg paints:arg => withNativeTangentLift (carriedTerminalWindow (terminalFourierChartData table pull)
  Hchart (fun y => lastLift (pull y)) id id (fun i => paidPhase i ∘ pull) (fun i => paidStrength i ∘ pull)
  (pre ∘ pull) (seedWindow win funds paints))
local notation "fixedReceipt" J:arg U:arg init:arg hist:arg k₀:arg kc:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := materialRawDecode (n := n) q)
    (atlas := atlas) a J U init hist k₀ kc strength

/-- This is the literal last registered window with its own native
lift, all funded copies and the same ratios as the prefix. The old map
is a proved smooth immersion, and the cash and metric equalities hold
on the entire working domain. -/
theorem original_working_window_readings
    (window : Local) (fund : (plan).Entry → ℝ) (paint : (plan).Entry → Installation.TerminalMetricBudget.Scale)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1) (hs : 0<strength)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (J : ℕ) (U : Set Model) (openU : IsOpen U) (target : U⊆(oldChart).target) (init : Ev → ℝ)
    (hist : HistoryPrices) (lead late : ℝ) (pricing : fixedReceipt J U init hist lead late)
    (widthEq : window.scale=terminalWidth) (ampEq : window.μ=αt) (holdEq : window.C=strength) :
    let w := realWindow window fund paint
    w.Valid J (tsupport (atlas.cutoff a)) U init → hist.Covers w →
    ContMDiff IM 𝓘(ℝ,Target) ∞ pre ∧
    (∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) pre x)) ∧
    w.old=nativePosition (pre ∘ pull) w.center w.scale ∧
    (∀ y∈w.domain,(Fout-pre) (pull (w.point y))=(w.scale:ℝ) • w.Z y) ∧
    EqOn (nativePosition (Fout ∘ pull) w.center w.scale)
      (fun y => (w.old+w.Z) y-(w.scale:ℝ)⁻¹ • (Fout-pre) (pull w.center)) w.domain ∧
    JetBudget J nativeScale w.domain w.observations w.residual (lead/strength^2+late*(w.eOld+w.t+w.μ)) ∧
    ∀ y∈w.domain,∀ v v',w.μ^2*w.main.mean (w.point y) v v'=
      terminalDebit (terminalFourierChartData table pull) Hchart A (w.point y) v v' := by
  intro w good covered
  have orig := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solve (bCount+1) le_rfl
  have hΦ := contMDiff_pi_module_iff.mp solve.2.1
  have phases (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase i) := by
    refine Fin.lastCases (motive := fun j => ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase j)) ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using hΦ (Fin.last bCount)
    · simpa only [Fin.lastCases_castSucc] using hΦ j.castSucc
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have position := funded_window_position («D» := «D») (raw := raw) (z := z) (m := m) (ε := ε)
    H₁ table rawSmooth lastLift paidPhase paidStrength ψ pre oldChart window fund paint
    (atlas.smoothChart a) U openU target orig.1 orig.2 slow phases terminalWidth αt strength widthEq ampEq holdEq
    good.openDomain good.material
  refine ⟨orig.1,orig.2,position.1,position.2.1,position.2.2,?_⟩
  exact pricing ratios rp rt strength time A lastLift paidPhase paidStrength w rfl rfl rfl
    holdEq ampEq good covered

#print axioms original_prefix_smooth_immersions
#print axioms original_working_window_readings
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
