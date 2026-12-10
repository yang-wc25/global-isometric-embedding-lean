import CriticalEmbedding.Coefficients.NativeElectedInitialCharge
import CriticalEmbedding.Coefficients.NativeFundedWindowPosition
import CriticalEmbedding.Coefficients.NativeElectedSliceRegularity
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import CriticalEmbedding.Coefficients.NativeElectedWorkingWindow

/-! Smoothness for the last map installed on the original inventory
graph, with the same paid copies, marked Fourier coefficients and
post-pulse transport. All four harmonic vectors come from the
elected family at its actual varying pulse speed. -/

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

section WorkingAtlas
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

#print axioms original_working_window_readings
end WorkingAtlas

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "pull" i:arg => ((atlas.chart i).symm : Model → M)
local notation "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

/-- The manifold map of the registered invoice, the strong and
tangential corrections and the uncentered main displacement are
smooth in the original critical target. Each positive width uses
the same selected phase, pulse field, partition and column. -/
theorem original_funded_terminal_map_smooth
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (nn : 0≤αt) (short : αt≤1)
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target)
    (initialCharge : «ι» → Ev → ℝ) (mainPrice : «ι» → PacketPrices Cells) (tangentPrice : «ι» → PacketPrices Ev)
    (columnPrice : «ι» → ℝ) :
    let main := terminalMainPhysical table H₁ (fun x => terminalWeakReader (lastLift x))
      (fun i x => terminalNamedAxis (lastLift x) i) terminalWidth αt
    let strong := terminalStrongPosition invoice terminalWidth αt strength
    let tangential := terminalTangentPosition invoice pre terminalWidth αt
    ContMDiff IM 𝓘(ℝ,Target) ∞ main ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ strong ∧
    ContMDiff IM 𝓘(ℝ,Target) ∞ tangential ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ Fout ∧
    Fout-pre=main+strong+tangential ∧
    ∃ K≥(0:ℝ),∀ {L : Type*} (patch : L → «ι») (start : L → Local) (grade : L → ℕ)
      (fund : ∀ l,(chartBill (patch l)).Entry → ℝ) (rad : ∀ l,(chartBill (patch l)).Entry → Installation.TerminalMetricBudget.Scale),
      let w := fun l => workAt (patch l) (start l) (fund l) (rad l)
      (∀ l,(w l).Valid (grade l) (tsupport (atlas.cutoff (patch l))) (U (patch l)) (initialCharge (patch l))) →
      (∀ l,(start l).scale=terminalWidth ∧ (start l).μ=αt ∧ (start l).C=strength) →
      (∀ l,sameTerminalSlotPrices (start l).mainPrices (mainPrice (patch l)) ∧
        sameTerminalSlotPrices (start l).tangentPrices (tangentPrice (patch l)) ∧
        ∀ j,(start l).columnPrice j≤columnPrice (patch l)) →
      (∀ x : M,∃ l y,y∈(w l).observations ∧ (pull (patch l)) ((w l).point y)=x) →
      (∀ x,‖(Fout-pre) x‖≤(terminalWidth:ℝ)*αt*K) ∧
      ∀ l y,y∈(w l).observations →
        ‖fderiv ℝ ((Fout-pre) ∘ (pull (patch l))) ((w l).point y)‖≤αt*K := by
  intro main strong tangential
  have hF := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solved (bCount+1) le_rfl
  obtain ⟨named,pair⟩ := original_carried_harmonics_smooth (seed := seed) (q := q) (spray := spray)
    (hh := hh) (place := place) width pulseWidth doors refSmooth refImm regular ranged hs solved
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have ph (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase i) := by
    refine Fin.lastCases (motive := fun j => ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase j)) ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using φ (Fin.last bCount)
    · simpa only [Fin.lastCases_castSucc] using φ j.castSucc
  have amp (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidStrength i) := by
    refine Fin.lastCases (motive := fun j => ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidStrength j)) ?_ (fun j => ?_) i
    · simpa only [paidHistoryStrength,Fin.lastCases_last] using
        incomingPulseMark_smooth innerData columns initial prior valid carry fields.1 (φ (Fin.last bCount)) pulseWidth
    · simpa only [paidHistoryStrength,Fin.lastCases_castSucc] using
        physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs j.castSucc
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  let pieces := (ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies).choose
  have cosOK : ∀ j∈(H₁).residual,∀ a : Fin 2,ContMDiff IM 𝓘(ℝ,Target) ∞
      (fun x => (H₁).residualMask j x • terminalWeakReader (lastLift x) ((table).cosAccel j x a)) :=
    fun j _ a => (installedOptionalMask_smooth «D» sf ds hsf hds j).smul (pair j a).1
  have sinOK : ∀ j∈(H₁).residual,∀ a : Fin 2,ContMDiff IM 𝓘(ℝ,Target) ∞
      (fun x => (H₁).residualMask j x • terminalWeakReader (lastLift x) ((table).sinAccel j x a)) :=
    fun j _ a => (installedOptionalMask_smooth «D» sf ds hsf hds j).smul (pair j a).2
  obtain ⟨K,kn,buy⟩ := terminal_installed_map_on_priced_atlas (m := bCount) (N := criticalDim n)
    (Donor := Fin bCount) (Copy := Fin 2) table H₁ atlas.chart atlas.smoothChart
    (fun a => tsupport (atlas.cutoff a)) U atlas.compactCutoff opened seen target
    initialCharge mainPrice tangentPrice columnPrice slow
  have actual := buy lastLift id id paidPhase paidStrength
    (nativeFundedScheme (N := criticalDim n) «D» H₁ z m ε)
    (nativeFundedPartition (N := criticalDim n) «D» H₁ ψ)
    (nativeFundedShift (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    (nativeFundedStep (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    pre terminalWidth αt strength ph
    (native_funded_partition_smooth (N := criticalDim n) «D» H₁ _ pieces)
    (native_funded_shift_smooth (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    (native_funded_step_smooth (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    hF.1 hF.2 cosOK sinOK named (fun _ _ j _ => hd j) (fun i _ j _ => (hd j).mul (amp i)) nn short
  obtain ⟨hm,hs₁,ht,hsum,eqn,pay⟩ := actual
  refine ⟨hm,hs₁,ht,hsum,eqn,K,kn,?_⟩
  intro L patch start grade fund rad w good scales prices covered
  let registered (l : L) := withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
    (pull (patch l)) (start l) (fund l) (rad l)
  have entries (l : L) := native_invoice_global_entries (N := criticalDim n) «D» H₁ z m raw ε ψ (pull (patch l))
  have firsts (l : L) (o : Ev) (c : Fin 2) (x : Model) :=
    native_funded_private_read (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ (pull (patch l)) o c x
  exact (pay L patch registered grade good scales prices (fun l => (entries l).1)
    (fun l o c x _ => congrFun ((entries l).2 o c) x)
    (fun l o c x _ => (firsts l o c x).1) (fun l o c x _ => (firsts l o c x).2) covered).2

#print axioms original_funded_terminal_map_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
