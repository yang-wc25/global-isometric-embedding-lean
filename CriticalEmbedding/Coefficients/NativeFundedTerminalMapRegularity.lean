import CriticalEmbedding.Coefficients.NativeElectedSliceRegularity
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import CriticalEmbedding.Coefficients.NativeElectedWorkingWindow

/-! Smoothness for the last map installed on the original inventory
graph, with the same paid copies, marked Fourier coefficients and
post-pulse transport. All four harmonic vectors come from the
elected family at its actual varying pulse speed. -/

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

/-- Smoothness of the actual lifted fields, including both harmonic
pairs after their common reference field has been transported by the
last realized graph polar. -/
theorem original_carried_harmonics_smooth
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε) :
    (∀ j : Fin (bCount+1),ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => terminalNamedAxis (lastLift x) j)) ∧
    ∀ (i : OldLine n) (a : Fin 2),
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => terminalWeakReader (lastLift x) ((table).cosAccel i x a)) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => terminalWeakReader (lastLift x) ((table).sinAccel i x a)) := by
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have amp (j : Fin bCount) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((innerData).amplitude j) :=
    physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs j.castSucc
  obtain ⟨named,transport⟩ := realized_terminal_readers_smooth innerData f u physicalHeight s place.smooth
    (inventoryHeight_smooth D hh) place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2)
    fields.2.2.2.2.1 width α pulseWidth αp doors refSmooth refImm amp (fun i => φ i.castSucc)
    fields.1 fields.2.2.2.2.2 contMDiff_const (φ (Fin.last bCount))
  have ht := normalized_incoming_smooth innerData columns initial prior valid carry pulseWidth fields.1 (φ (Fin.last bCount))
  let J := (inventoryGraphCoordinates D h₇).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun j => J.contDiff.comp_contMDiff (named j),?_⟩
  intro i a
  have pair := elected_slice_harmonics_smooth D raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray
    (materialRawDecode q) time ht i a
  exact ⟨J.contDiff.comp_contMDiff (transport (fun x => (table).cosAccel i x a) pair.1),
    J.contDiff.comp_contMDiff (transport (fun x => (table).sinAccel i x a) pair.2)⟩

/-- The manifold map of the registered invoice, the strong and
tangential corrections and the uncentered main displacement are
smooth in the original critical target. Each positive width uses
the same selected phase, pulse field, partition and column. -/
theorem original_funded_terminal_map_smooth
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (solved : SignedSolvedAt D raw z m ρ θ d ds δ C code ε) (nn : 0≤αt) (short : αt≤1)
    (U : ι → Set Model) (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target)
    (initialCharge : ι → Ev → ℝ) (mainPrice : ι → PacketPrices Cells) (tangentPrice : ι → PacketPrices Ev)
    (columnPrice : ι → ℝ) :
    let main := terminalMainPhysical table H₁ (fun x => terminalWeakReader (lastLift x))
      (fun i x => terminalNamedAxis (lastLift x) i) terminalWidth αt
    let strong := terminalStrongPosition invoice terminalWidth αt strength
    let tangential := terminalTangentPosition invoice pre terminalWidth αt
    ContMDiff IM 𝓘(ℝ,Target) ∞ main ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ strong ∧
    ContMDiff IM 𝓘(ℝ,Target) ∞ tangential ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ Fout ∧
    Fout-pre=main+strong+tangential ∧
    ∃ K≥(0:ℝ),∀ {L : Type*} (patch : L → ι) (start : L → Local) (grade : L → ℕ)
      (fund : ∀ l,(chartBill (patch l)).Entry → ℝ) (rad : ∀ l,(chartBill (patch l)).Entry → Scale),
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
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using φ (Fin.last bCount)
    · simpa only [Fin.lastCases_castSucc] using φ j.castSucc
  have amp (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidStrength i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [paidHistoryStrength,Fin.lastCases_last] using
        incomingPulseMark_smooth innerData columns initial prior valid carry fields.1 (φ (Fin.last bCount)) pulseWidth
    · simpa only [paidHistoryStrength,Fin.lastCases_castSucc] using
        physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs j.castSucc
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  let pieces := (ClosedCopyPrograms.partitions (I := IM) D.name core d ds copies).choose
  have cosOK : ∀ j∈H₁.residual,∀ a : Fin 2,ContMDiff IM 𝓘(ℝ,Target) ∞
      (fun x => H₁.residualMask j x • terminalWeakReader (lastLift x) ((table).cosAccel j x a)) :=
    fun j _ a => (installedOptionalMask_smooth D sf ds hsf hds j).smul (pair j a).1
  have sinOK : ∀ j∈H₁.residual,∀ a : Fin 2,ContMDiff IM 𝓘(ℝ,Target) ∞
      (fun x => H₁.residualMask j x • terminalWeakReader (lastLift x) ((table).sinAccel j x a)) :=
    fun j _ a => (installedOptionalMask_smooth D sf ds hsf hds j).smul (pair j a).2
  obtain ⟨K,kn,buy⟩ := native_funded_priced_terminal_installation (Nmin := Nmin) (N := criticalDim n) D
    table H₁ atlas.chart atlas.smoothChart (fun a => tsupport (atlas.cutoff a)) U atlas.compactCutoff
    opened seen target initialCharge mainPrice tangentPrice columnPrice slow
  have actual := buy z m raw rawSmooth ε _ pieces lastLift paidPhase paidStrength pre terminalWidth αt strength
    ph hF.1 hF.2 cosOK sinOK named (fun _ _ j _ => hd j) (fun i _ j _ => (hd j).mul (amp i)) nn short
  obtain ⟨hm,hs₁,ht,hsum,eqn,pay⟩ := actual
  refine ⟨hm,hs₁,ht,hsum,eqn,K,kn,?_⟩
  intro L patch start grade fund rad w good scales prices covered
  exact (pay L patch start grade fund rad good scales prices covered).2

#print axioms original_carried_harmonics_smooth
#print axioms original_funded_terminal_map_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
