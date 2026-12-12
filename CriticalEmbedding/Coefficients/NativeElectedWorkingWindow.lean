import CriticalEmbedding.Coefficients.NativePolarHistoryRegularity
import CriticalEmbedding.Coefficients.NativeFundedWindowPosition
import CriticalEmbedding.Coefficients.NativeElectedInitialCharge
import CriticalEmbedding.Coefficients.OriginalHeldPencil
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import Mathlib.Geometry.Manifold.Instances.Icc

/-! The original H2 graph and all its realized ordinary and pulse
stages are smooth immersions at their literal critical dimension.
On the same terminal window the actual funded correction has its
two-slot debit and its correct material-center offset. -/

noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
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
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section RegisteredRows
open Installation.TerminalMetricBudget.InstalledPacket
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

/-- Project the three fields before specializing to the realized graph.
Changing the tangent lift preserves each of the main and receiver rows. -/
theorem registeredWindow_rows
    {n m N : ℕ} {Reg Ord Res Mode Site Copy : Type*} [Fintype Reg] [Fintype Copy]
    {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [∀ x, CompleteSpace (W x)]
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (phase size : Fin (m+1) → Eu n → ℝ) (F : Eu n → Eu N)
    (base : Window Reg (Label H) (Fin m) Copy n N N) :
    let w := jetWithNativeTangentLift (receiptCarriedWindow T H L id id phase size F base)
    let axes := fun i x => fundedTerminalNamedAxis (L x) i
    w.main = packet T H (fun x => fundedTerminalWeakReader (L x)) axes ∧
    w.receiverSize = receivingScale H axes size ∧
    w.receiverFirst = receivingFirst H (fun i => fderiv ℝ (phase i)) := by
  exact ⟨rfl,rfl,rfl⟩

end RegisteredRows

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
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev workingRawDecode :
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
  seed orderₚ radius₁ B spray (workingRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (workingRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "ThEnergy" t:arg => TreadEnergy B energySpray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable {energySpray}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev workingWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => workingWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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
local notation "tableEnergy" => ThEnergy time
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)

include hh doors in
/-- The signed solution supplies both sets of phases of the native
recipe. The immersion of each successor is paid by its true polar door. -/
theorem original_prefix_smooth_immersions
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    ∀ j≤bCount+1,
      let F := historyMap (n := n) innerData paid physical width α pulseWidth αp j
      ContMDiff IM 𝓘(ℝ,Target) ∞ F ∧ ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x) := by
  exact HistoryCoordinates.prefix_smooth_immersions (hh:=hh) (place:=place) width pulseWidth doors
    refSmooth refImm regular ranged hs solved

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
local notation "invoiceEnergy" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  tableEnergy lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "FoutEnergy" => terminalInstalledMap tableEnergy H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoiceEnergy pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) (a : «ι»)
local notation "oldChart" => atlas.chart a
private abbrev workingChartInverse (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" => workingChartInverse atlas a
local notation "Hchart" => terminalDebitChartData H₁ pull
local notation "plan" => nativeInvoicePlan (N := criticalDim n) «D» z m raw pull ε ψ Hchart
local notation "Local" => Window (Register n) (physicalTerminalLabels H₁) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels H₁) (criticalDim n)
local notation "fixedReceipt" J:arg U:arg init:arg hist:arg k₀:arg kc:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := workingRawDecode (n := n) q)
    (atlas := atlas) a J U init hist k₀ kc strength
local notation "fixedReceiptEnergy" J:arg U:arg init:arg hist:arg k₀:arg kc:arg =>
  ElectedTerminalReceiptAtOfEnergy («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (energySpray := energySpray) (q := workingRawDecode (n := n) q)
    (atlas := atlas) a J U init hist k₀ kc strength

set_option maxRecDepth 4096 in
/-- This is the literal last registered window with its own native
lift, all funded copies and the same ratios as the prefix. The old map
is a proved smooth immersion, and the cash and metric equalities hold
on the entire working domain. -/
theorem original_working_window_readings
    (window : Local) (fund : (plan).Entry → ℝ) (paint : (plan).Entry → Installation.FiniteInstallationFamily.Scale)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (J : ℕ) (U : Set Model) (openU : IsOpen U) (target : U⊆(oldChart).target) (init : Ev → ℝ)
    (hist : HistoryPrices) (lead late : ℝ) (pricing : fixedReceipt J U init hist lead late)
    (widthEq : window.scale=terminalWidth) (ampEq : window.μ=αt) (holdEq : window.C=strength) :
    let registered := withRegisteredNativeInvoice (N:=criticalDim n) «D» H₁ z m raw ε ψ pull window fund paint
    let w := jetWithNativeTangentLift (receiptCarriedWindow (terminalFourierChartData table pull)
      Hchart (fun y => lastLift (pull y)) id id (fun i => paidPhase i ∘ pull) (fun i => paidStrength i ∘ pull)
      (pre ∘ pull) registered)
    let previous := pre
    let installed := Fout
    w.Valid J (tsupport (atlas.cutoff a)) U init → hist.Covers w →
    ContMDiff IM 𝓘(ℝ,Target) ∞ previous ∧
    (∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) previous x)) ∧
    w.old=nativePosition (previous ∘ pull) w.center w.scale ∧
    (∀ y∈w.domain,(installed-previous) (pull (w.point y))=(w.scale:ℝ) • w.Z y) ∧
    EqOn (nativePosition (installed ∘ pull) w.center w.scale)
      (fun y => (w.old+w.Z) y-(w.scale:ℝ)⁻¹ • (installed-previous) (pull w.center)) w.domain ∧
    JetBudget J nativeScale w.domain w.observations w.residual (lead/strength^2+late*(w.eOld+w.t+w.μ)) ∧
    ∀ y∈w.domain,∀ v v',w.μ^2*w.main.mean (w.point y) v v'=
      terminalDebit (terminalFourierChartData table pull) Hchart A (w.point y) v v' := by
  intro registered w previous installed good covered
  have orig := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solve (bCount+1) le_rfl
  have hΦ := contMDiff_pi_module_iff.mp solve.2.1
  have phases (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      exact hΦ (Fin.last bCount)
    · simp only [Fin.lastCases_castSucc]
      exact hΦ j.castSucc
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have position := funded_window_position (N := criticalDim n) (W := fun x : M => Nrm x) («D» := «D») (raw := raw) (z := z) (m := m) (ε := ε)
    H₁ table rawSmooth lastLift paidPhase paidStrength ψ pre oldChart window fund paint
    (atlas.smoothChart a) U openU target orig.1 orig.2 slow phases terminalWidth αt strength widthEq ampEq holdEq
    good.openDomain good.material
  have rows := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
    (terminalFourierChartData table pull) Hchart (fun y => lastLift (pull y))
    (fun i => paidPhase i ∘ pull) (fun i => paidStrength i ∘ pull) (pre ∘ pull) registered
  have purchase := pricing ratios rp rt strength time A lastLift paidPhase paidStrength w
    rows.1 rows.2.1 rows.2.2 holdEq ampEq good covered
  exact ⟨orig.1,orig.2,position.1,position.2.1,position.2.2,purchase.1,purchase.2⟩

set_option maxRecDepth 4096 in
/-- This is the literal last registered window with its own native
lift, all funded copies and the same ratios as the prefix. The old map
is a proved smooth immersion, and the cash and metric equalities hold
on the entire working domain. -/
theorem original_working_window_readingsOfEnergy
    (window : Local) (fund : (plan).Entry → ℝ) (paint : (plan).Entry → Installation.FiniteInstallationFamily.Scale)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (J : ℕ) (U : Set Model) (openU : IsOpen U) (target : U⊆(oldChart).target) (init : Ev → ℝ)
    (hist : HistoryPrices) (lead late : ℝ) (pricing : fixedReceiptEnergy J U init hist lead late)
    (widthEq : window.scale=terminalWidth) (ampEq : window.μ=αt) (holdEq : window.C=strength) :
    let registered := withRegisteredNativeInvoice (N:=criticalDim n) «D» H₁ z m raw ε ψ pull window fund paint
    let w := jetWithNativeTangentLift (receiptCarriedWindow (terminalFourierChartData tableEnergy pull)
      Hchart (fun y => lastLift (pull y)) id id (fun i => paidPhase i ∘ pull) (fun i => paidStrength i ∘ pull)
      (pre ∘ pull) registered)
    let previous := pre
    let installed := FoutEnergy
    w.Valid J (tsupport (atlas.cutoff a)) U init → hist.Covers w →
    ContMDiff IM 𝓘(ℝ,Target) ∞ previous ∧
    (∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) previous x)) ∧
    w.old=nativePosition (previous ∘ pull) w.center w.scale ∧
    (∀ y∈w.domain,(installed-previous) (pull (w.point y))=(w.scale:ℝ) • w.Z y) ∧
    EqOn (nativePosition (installed ∘ pull) w.center w.scale)
      (fun y => (w.old+w.Z) y-(w.scale:ℝ)⁻¹ • (installed-previous) (pull w.center)) w.domain ∧
    JetBudget J nativeScale w.domain w.observations w.residual (lead/strength^2+late*(w.eOld+w.t+w.μ)) ∧
    ∀ y∈w.domain,∀ v v',w.μ^2*w.main.mean (w.point y) v v'=
      terminalDebit (terminalFourierChartData tableEnergy pull) Hchart A (w.point y) v v' := by
  intro registered w previous installed good covered
  have orig := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solve (bCount+1) le_rfl
  have hΦ := contMDiff_pi_module_iff.mp solve.2.1
  have phases (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      exact hΦ (Fin.last bCount)
    · simp only [Fin.lastCases_castSucc]
      exact hΦ j.castSucc
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (tableEnergy).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have position := funded_window_position (N := criticalDim n) (W := fun x : M => Nrm x) («D» := «D») (raw := raw) (z := z) (m := m) (ε := ε)
    H₁ tableEnergy rawSmooth lastLift paidPhase paidStrength ψ pre oldChart window fund paint
    (atlas.smoothChart a) U openU target orig.1 orig.2 slow phases terminalWidth αt strength widthEq ampEq holdEq
    good.openDomain good.material
  have rows := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
    (terminalFourierChartData tableEnergy pull) Hchart (fun y => lastLift (pull y))
    (fun i => paidPhase i ∘ pull) (fun i => paidStrength i ∘ pull) (pre ∘ pull) registered
  have purchase := pricing ratios rp rt strength time A lastLift paidPhase paidStrength w
    rows.1 rows.2.1 rows.2.2 holdEq ampEq good covered
  exact ⟨orig.1,orig.2,position.1,position.2.1,position.2.2,purchase.1,purchase.2⟩

#print axioms original_prefix_smooth_immersions
#print axioms original_working_window_readings
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
