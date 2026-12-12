import CriticalEmbedding.Coefficients.NativeInvoiceEventBounds
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt
import CriticalEmbedding.Coefficients.NativeInvoiceGluing
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance

/-! The initial amplitude ceiling for the fixed funded plan precedes the
held strength, the H2 graph and every pulse time. Ordinary receivers at
their own site have unit strength. The pulse receiver stays in its
original compact waveform interval. -/

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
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


open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  Installation.TerminalMetricBudget.InstalledPacket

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory (𝓘(ℝ,(CriticalEmbedding.E n))) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,(CriticalEmbedding.E n))) ∞ (CriticalEmbedding.E n) (TangentSpace (𝓘(ℝ,(CriticalEmbedding.E n))) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily Endpoint Endpoint.InvoicePrimitives
open Incidence.ActualCopies DirectedMasterFunding


local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin («D».beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "zeroTime" => (fun _ : M => (⟨0,by simp⟩ : Pulse))

variable (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) ((fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) ((fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))) B) (q : ((Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))))
local notation "Table" t:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "TableEnergy" t:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B energySpray q t
local notation "Debit" o:arg p:arg t:arg s:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "anchor" => Table zeroTime
local notation "reference" => Debit (fun _ => 1) 1 1 1


local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "Site" => RetainedSite n («D».beforePulse+1)

local notation "Point" => Icc (materialPulseLower 4) (materialPulseUpper 4)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels reference) (criticalDim n)


private local instance (j : ℕ) : Fintype (RetainedPlanePoint j) := Fintype.ofFinite _
private local instance (j : ℕ) (pj : 0<j) : Fintype (RetainedFlag (RetainedPlanePoint j) (oldRetainedLines j pj)) :=
  Fintype.ofFinite _

local notation "initialReceiver" => (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))

def fundedHistoryStrength (σ : Site → M → ℝ) (C : ℝ) (pulse : M → ℝ) (i : Ax) : M → ℝ :=
  Fin.lastCases pulse (fun j : Fin «D».beforePulse => physicalDonorWeight σ initialReceiver C j.castSucc) i

theorem funded_cutoff_times_strength (d σ : Site → M → ℝ)
    (marked : ∀ s, tsupport (d s)⊆interior {x | σ s x=1}) (C : ℝ) (pulse : M → ℝ)
    (s : Site) (x : M) :
    d s x*fundedHistoryStrength «D» σ C pulse (initialReceiver s) x =
      d s x*(if initialReceiver s=Fin.last «D».beforePulse then pulse x else 1) := by
  classical
  generalize here : initialReceiver s=i
  revert here
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro _
    simp [fundedHistoryStrength]
  · intro ord
    simp only [fundedHistoryStrength,Fin.lastCases_castSucc,Fin.castSucc_ne_last,if_false,mul_one]
    by_cases active : d s x=0
    · rw [active,zero_mul]
    · have hact : x ∈ {y | σ s y=1} := interior_subset (marked s (subset_tsupport _ active))
      have own : physicalDonorWeight σ initialReceiver C j.castSucc x=1 := by
        rw [← ord]
        exact physicalDonorWeight_on_mark σ initialReceiver C s x hact
      rw [own,mul_one]

private theorem uniform_finite_values {I : Type*} [Fintype I] (v : I → ℝ) :
    ∃ k>0,∀ i,|v i|≤k := by
  classical
  let k := 1+∑ i,|v i|
  refine ⟨k,by dsimp [k]; positivity,?_⟩
  intro i
  have h : |v i|≤∑ j,|v j| := Finset.single_le_sum (f := fun j => |v j|)
    (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  dsimp [k]
  linarith

private theorem compact_finite_values {I X : Type*} [Fintype I] [TopologicalSpace X] [CompactSpace X]
    (v : I → X → ℝ) (smooth : ∀ i,Continuous (v i)) : ∃ k>0,∀ i x,|v i x|≤k := by
  classical
  have bound (i : I) : ∃ b,∀ x,|v i x|≤b := by
    obtain ⟨b,hb⟩ := (isCompact_univ : IsCompact (univ : Set X)).bddAbove_image (smooth i).abs.continuousOn
    exact ⟨b,fun x => hb ⟨x,mem_univ x,rfl⟩⟩
  choose cap hcap using bound
  obtain ⟨k,hk,all⟩ := uniform_finite_values cap
  exact ⟨k,hk,fun i x => (hcap i x).trans ((le_abs_self _).trans (all i))⟩

variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}
variable {energySpray}

private theorem pulse_site_bound
    (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) (strength : ℝ) (pulse : M → Point)
    (site : Site) (x : M) (cut : ℝ) (bound : |d site x|≤ cut) :
    |d site x*fundedHistoryStrength «D» σ strength (fun y => (pulse y).val) (initialReceiver site) x|
      ≤ cut*(max 1 (materialPulseUpper 4)) := by
  rw [funded_cutoff_times_strength «D» d σ marked,abs_mul]
  have pos : 0≤(pulse x).val := (materialPulseInterval 4).1.le.trans (pulse x).property.1
  have rbound : |(pulse x).val|≤max 1 (materialPulseUpper 4) := by
    rw [abs_of_nonneg pos]
    exact (pulse x).property.2.trans (le_max_right _ _)
  apply mul_le_mul bound _ (abs_nonneg _) ((abs_nonneg _).trans bound)
  split_ifs
  · exact rbound
  · simpa only [abs_one] using (le_max_left (1:ℝ) (materialPulseUpper 4))

/-- Uniformly bound the unallocated physical event at each chart point.
The radial pulse may be taken at the actual incoming material point;
all heights, splits, ratios and chart maps are still free. -/
theorem elected_initial_event_bound
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ cap>(0:ℝ),∀ (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (pulse : M → Point)
      (pull : Model → M) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target),
      let T := terminalFourierChartData (Table t) pull
      let H := terminalDebitChartData (Debit o up rt strength) pull
      let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
      let size := fun a y => fundedHistoryStrength «D» σ strength (fun x => (pulse x).val) a (pull y)
      let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
      ∀ (e : Ev) y,|packet₀.amplitude (receivingScale H axes size) e y|≤ cap := by
  classical
  obtain ⟨mask,hmask,maskBound⟩ := compact_finite_values (installedOptionalMask «D» sf ds)
    (fun i => (installedOptionalMask_smooth «D» sf ds hsf hds i).continuous)
  obtain ⟨cut,hcut,cutBound⟩ := compact_finite_values d (fun j => (hd j).continuous)
  obtain ⟨slot,hslot,slotBound⟩ := uniform_finite_values
    (fun v : Ax × PublicMode n => (reference).masterAmplitude*(reference).code v.1 v.2)
  let radius := max 1 (materialPulseUpper 4)
  have hr : 0≤radius := zero_le_one.trans (le_max_left _ _)
  let atom := max (mask*4) (cut*slot)
  let recv := (2*slot)*(cut*radius)
  have atomNN : 0≤atom := (mul_nonneg hmask.le (by norm_num : 0≤(4:ℝ))).trans (le_max_left _ _)
  have recvNN : 0≤recv := mul_nonneg (mul_nonneg (by norm_num) hslot.le) (mul_nonneg hcut.le hr)
  have capNN : 0≤max (atom*atom) recv := recvNN.trans (le_max_right _ _)
  refine ⟨1+max (atom*atom) recv,by linarith,?_⟩
  intro o up rt strength t pulse pull L T H axes size packet₀ e y
  let x := pull y
  let ref := fun z : Model => (Nrm (pull z)).subtypeₗᵢ
  have weak (i : ↥H.residual) (h : Fin 2) (tag : Bool) :
      ‖fundedWeakInvoiceAtom T H ref i h tag y‖≤atom := by
    have energy : (1/2:ℝ)*∑ j : Fin 2,(‖T.cosAccel i y j‖^2+‖T.sinAccel i y j‖^2)/
        (TerminalFourierData.harmonicOrder j:ℝ)^2=1 := by
      have eqn := SliceCoordinates.electedSliceColumn_energy «D» raw z m ρ sf θ d ds ε δ C code ord₄ Radius B spray q t i.val x
      change (1/2:ℝ)*∑ j : Fin 2,(‖T.cosAccel i y j‖^2+‖T.sinAccel i y j‖^2)/
        (TerminalFourierData.harmonicOrder j:ℝ)^2=(1:ℝ)^2 at eqn
      simpa only [one_pow] using eqn
    exact (weak_invoice_atom_bound T H ref i y mask (maskBound i.val x) energy h tag).trans (le_max_left _ _)
  have master (i : MasterEntry H) :
      |H.cutoff i.2.1 y * (H.masterAmplitude*H.code i.1 i.2.2.1)|≤atom := by
    rw [abs_mul]
    exact (mul_le_mul (cutBound i.2.1.val x) (slotBound (i.1.val,i.2.2.1.val))
      (abs_nonneg _) hcut.le).trans (le_max_right _ _)
  have receiver (i : MasterEntry H) :
      |(-2*H.masterAmplitude*H.code i.1 i.2.2.1)*(H.cutoff i.2.1 y*size i.1 y)|≤recv := by
    have source : initialReceiver i.2.1.val=i.1.val := (Finset.mem_filter.mp i.2.1.property).2
    have owner : initialReceiver i.2.1.val=i.1.val := source
    have actual : |H.cutoff i.2.1 y*size i.1 y|≤ cut*radius := by
      change |d i.2.1.val x*fundedHistoryStrength «D» σ strength (fun a => (pulse a).val) i.1.val x|≤_
      have bound := pulse_site_bound («D»:=«D») marked strength pulse i.2.1.val x cut (cutBound i.2.1.val x)
      rw [owner] at bound
      exact bound
    have scalar : |-(2:ℝ)*H.masterAmplitude*H.code i.1 i.2.2.1|≤2*slot := by
      rw [mul_assoc,abs_mul]
      have two : |-(2:ℝ)|=2 := by norm_num
      rw [two]
      exact mul_le_mul_of_nonneg_left (slotBound (i.1.val,i.2.2.1.val)) (by norm_num)
    rw [abs_mul]
    exact mul_le_mul scalar actual (abs_nonneg _) (by positivity)
  have bound := carried_invoice_event_bound T H (fun y => L (pull y)) ref size y atom recv atomNN recvNN
    weak master receiver e
  exact bound.trans (by linarith)

theorem elected_initial_event_boundOfEnergy
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ cap>(0:ℝ),∀ (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (pulse : M → Point)
      (pull : Model → M) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target),
      let T := terminalFourierChartData (TableEnergy t) pull
      let H := terminalDebitChartData (Debit o up rt strength) pull
      let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
      let size := fun a y => fundedHistoryStrength «D» σ strength (fun x => (pulse x).val) a (pull y)
      let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
      ∀ (e : Ev) y,|packet₀.amplitude (receivingScale H axes size) e y|≤ cap := by
  classical
  obtain ⟨mask,hmask,maskBound⟩ := compact_finite_values (installedOptionalMask «D» sf ds)
    (fun i => (installedOptionalMask_smooth «D» sf ds hsf hds i).continuous)
  obtain ⟨cut,hcut,cutBound⟩ := compact_finite_values d (fun j => (hd j).continuous)
  obtain ⟨slot,hslot,slotBound⟩ := uniform_finite_values
    (fun v : Ax × PublicMode n => (reference).masterAmplitude*(reference).code v.1 v.2)
  let radius := max 1 (materialPulseUpper 4)
  have hr : 0≤radius := zero_le_one.trans (le_max_left _ _)
  let atom := max (mask*4) (cut*slot)
  let recv := (2*slot)*(cut*radius)
  have atomNN : 0≤atom := (mul_nonneg hmask.le (by norm_num : 0≤(4:ℝ))).trans (le_max_left _ _)
  have recvNN : 0≤recv := mul_nonneg (mul_nonneg (by norm_num) hslot.le) (mul_nonneg hcut.le hr)
  have capNN : 0≤max (atom*atom) recv := recvNN.trans (le_max_right _ _)
  refine ⟨1+max (atom*atom) recv,by linarith,?_⟩
  intro o up rt strength t pulse pull L T H axes size packet₀ e y
  let x := pull y
  let ref := fun z : Model => (Nrm (pull z)).subtypeₗᵢ
  have weak (i : ↥H.residual) (h : Fin 2) (tag : Bool) :
      ‖fundedWeakInvoiceAtom T H ref i h tag y‖≤atom := by
    have energy : (1/2:ℝ)*∑ j : Fin 2,(‖T.cosAccel i y j‖^2+‖T.sinAccel i y j‖^2)/
        (TerminalFourierData.harmonicOrder j:ℝ)^2=1 := by
      have eqn := SliceCoordinates.electedSliceColumn_energyOfEnergy «D» raw z m ρ sf θ d ds ε δ C code ord₄ Radius B energySpray q t i.val x
      change (1/2:ℝ)*∑ j : Fin 2,(‖T.cosAccel i y j‖^2+‖T.sinAccel i y j‖^2)/
        (TerminalFourierData.harmonicOrder j:ℝ)^2=(1:ℝ)^2 at eqn
      simpa only [one_pow] using eqn
    exact (weak_invoice_atom_bound T H ref i y mask (maskBound i.val x) energy h tag).trans (le_max_left _ _)
  have master (i : MasterEntry H) :
      |H.cutoff i.2.1 y * (H.masterAmplitude*H.code i.1 i.2.2.1)|≤atom := by
    rw [abs_mul]
    exact (mul_le_mul (cutBound i.2.1.val x) (slotBound (i.1.val,i.2.2.1.val))
      (abs_nonneg _) hcut.le).trans (le_max_right _ _)
  have receiver (i : MasterEntry H) :
      |(-2*H.masterAmplitude*H.code i.1 i.2.2.1)*(H.cutoff i.2.1 y*size i.1 y)|≤recv := by
    have source : initialReceiver i.2.1.val=i.1.val := (Finset.mem_filter.mp i.2.1.property).2
    have owner : initialReceiver i.2.1.val=i.1.val := source
    have actual : |H.cutoff i.2.1 y*size i.1 y|≤ cut*radius := by
      change |d i.2.1.val x*fundedHistoryStrength «D» σ strength (fun a => (pulse a).val) i.1.val x|≤_
      have bound := pulse_site_bound («D»:=«D») marked strength pulse i.2.1.val x cut (cutBound i.2.1.val x)
      rw [owner] at bound
      exact bound
    have scalar : |-(2:ℝ)*H.masterAmplitude*H.code i.1 i.2.2.1|≤2*slot := by
      rw [mul_assoc,abs_mul]
      have two : |-(2:ℝ)|=2 := by norm_num
      rw [two]
      exact mul_le_mul_of_nonneg_left (slotBound (i.1.val,i.2.2.1.val)) (by norm_num)
    rw [abs_mul]
    exact mul_le_mul scalar actual (abs_nonneg _) (by positivity)
  have bound := carried_invoice_event_bound T H (fun y => L (pull y)) ref size y atom recv atomNN recvNN
    weak master receiver e
  exact bound.trans (by linarith)

local notation "Scheme" => nativeFundedScheme (N := criticalDim n) «D» reference z m ε
variable (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "pieces" => originalPaidCopyWeight core copies
local notation "Share" => nativeFundedPartition (N := criticalDim n) «D» reference pieces

/-- Bound every actual individual copy and payer. Its funding coefficient
comes from the fixed integer and measuring parameter, and its share from
the same two protected copies. In particular no factor depends on a
later split, height, amplitude or radius. -/
theorem elected_initial_copy_charge
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ cap>(0:ℝ),
    (∀ (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (pulse : M → Point)
    (pull : Model → M) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target),
    let T := terminalFourierChartData (Table t) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let plan := nativeInvoicePlan (N := criticalDim n) «D» z m raw pull ε pieces H
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => fundedHistoryStrength «D» σ strength (fun x => (pulse x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    ∀ (j : plan.Entry) y,|plan.slowCharge (packet₀.amplitude (receivingScale H axes size)) j y|≤ cap) := by
  classical
  obtain ⟨A,hA,events⟩ := elected_initial_event_bound (seed := seed) (B := B) (spray := spray) (q := q)
    (weight := weight) (weak := weak) (fields := fields) hsf hds hd marked
  let share := fun (j : Ev × Fin 2) (x : M) => (Share) j.1 j.2 x
  have reg (j : Ev × Fin 2) : Continuous (share j) := by
    let program := ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies
    exact (native_funded_partition_smooth (N := criticalDim n) «D» reference _ program.choose j.1 j.2).continuous
  obtain ⟨P,hP,partition⟩ := compact_finite_values share reg
  let weightOf := fun j : (Σ o : Ev,Σ c : Fin 2,Fin ((Scheme) o c).count) => ((Scheme) j.1 j.2.1).weight j.2.2
  obtain ⟨F,hF,fee⟩ := uniform_finite_values weightOf
  refine ⟨(P*A)*F,mul_pos (mul_pos hP hA) hF,?_⟩
  intro o up rt strength t pulse pull L T H plan axes size packet₀ j y
  have agree := native_invoice_global_entries (N := criticalDim n) «D» (Debit o up rt strength) z m raw ε pieces pull
  -- The funded labels have the same indices at both debits. Expose the
  -- event constructors before comparing the two dependent match expressions.
  have fixed (v : Ev) (c : Fin 2) :
      nativeFundedScheme (N := criticalDim n) «D» (Debit o up rt strength) z m ε v c = (Scheme) v c ∧
      nativeFundedPartition (N := criticalDim n) «D» (Debit o up rt strength) pieces v c = (Share) v c := by
    cases v with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
      cases a <;> cases b <;> exact ⟨rfl,rfl⟩
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> exact ⟨rfl,rfl⟩
  have scheme (v : Ev) (k : Fin 2) : plan.scheme v k=(Scheme) v k :=
    (congrFun (congrFun agree.1 v) k).trans (fixed v k).1
  have key (Z : Funding (Fin «D».beforePulse)) (same : Z=(Scheme) j.1 j.2.1) :
      ∀ i : Fin Z.count,|Z.weight i|≤F := by
    subst Z
    intro i
    exact fee ⟨j.1,j.2.1,i⟩
  have one : |plan.partition j.1 j.2.1 y|≤P := by
    have eqn : plan.partition j.1 j.2.1 y=share (j.1,j.2.1) (pull y) :=
      (congrFun (agree.2 j.1 j.2.1) y).trans (congrFun (fixed j.1 j.2.1).2 (pull y))
    rw [eqn]
    exact partition _ _
  have two : |packet₀.amplitude (receivingScale H axes size) j.1 y|≤A :=
    events o up rt strength t pulse pull L j.1 y
  have three := key _ (scheme j.1 j.2.1) j.2.2
  change |(plan.partition j.1 j.2.1 y*packet₀.amplitude (receivingScale H axes size) j.1 y)*
    (plan.scheme j.1 j.2.1).weight j.2.2|≤_
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul one two (abs_nonneg _) hP.le) three (abs_nonneg _) (mul_nonneg hP.le hA.le)

theorem elected_initial_copy_chargeOfEnergy
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ cap>(0:ℝ),
    (∀ (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (pulse : M → Point)
    (pull : Model → M) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target),
    let T := terminalFourierChartData (TableEnergy t) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let plan := nativeInvoicePlan (N := criticalDim n) «D» z m raw pull ε pieces H
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => fundedHistoryStrength «D» σ strength (fun x => (pulse x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    ∀ (j : plan.Entry) y,|plan.slowCharge (packet₀.amplitude (receivingScale H axes size)) j y|≤ cap) := by
  classical
  obtain ⟨A,hA,events⟩ := elected_initial_event_boundOfEnergy (seed := seed) (B := B) (energySpray := energySpray) (q := q)
    (weight := weight) (weak := weak) (fields := fields) hsf hds hd marked
  let share := fun (j : Ev × Fin 2) (x : M) => (Share) j.1 j.2 x
  have reg (j : Ev × Fin 2) : Continuous (share j) := by
    let program := ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies
    exact (native_funded_partition_smooth (N := criticalDim n) «D» reference _ program.choose j.1 j.2).continuous
  obtain ⟨P,hP,partition⟩ := compact_finite_values share reg
  let weightOf := fun j : (Σ o : Ev,Σ c : Fin 2,Fin ((Scheme) o c).count) => ((Scheme) j.1 j.2.1).weight j.2.2
  obtain ⟨F,hF,fee⟩ := uniform_finite_values weightOf
  refine ⟨(P*A)*F,mul_pos (mul_pos hP hA) hF,?_⟩
  intro o up rt strength t pulse pull L T H plan axes size packet₀ j y
  have agree := native_invoice_global_entries (N := criticalDim n) «D» (Debit o up rt strength) z m raw ε pieces pull
  -- The funded labels have the same indices at both debits. Expose the
  -- event constructors before comparing the two dependent match expressions.
  have fixed (v : Ev) (c : Fin 2) :
      nativeFundedScheme (N := criticalDim n) «D» (Debit o up rt strength) z m ε v c = (Scheme) v c ∧
      nativeFundedPartition (N := criticalDim n) «D» (Debit o up rt strength) pieces v c = (Share) v c := by
    cases v with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
      cases a <;> cases b <;> exact ⟨rfl,rfl⟩
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> exact ⟨rfl,rfl⟩
  have scheme (v : Ev) (k : Fin 2) : plan.scheme v k=(Scheme) v k :=
    (congrFun (congrFun agree.1 v) k).trans (fixed v k).1
  have key (Z : Funding (Fin «D».beforePulse)) (same : Z=(Scheme) j.1 j.2.1) :
      ∀ i : Fin Z.count,|Z.weight i|≤F := by
    subst Z
    intro i
    exact fee ⟨j.1,j.2.1,i⟩
  have one : |plan.partition j.1 j.2.1 y|≤P := by
    have eqn : plan.partition j.1 j.2.1 y=share (j.1,j.2.1) (pull y) :=
      (congrFun (agree.2 j.1 j.2.1) y).trans (congrFun (fixed j.1 j.2.1).2 (pull y))
    rw [eqn]
    exact partition _ _
  have two : |packet₀.amplitude (receivingScale H axes size) j.1 y|≤A :=
    events o up rt strength t pulse pull L j.1 y
  have three := key _ (scheme j.1 j.2.1) j.2.2
  change |(plan.partition j.1 j.2.1 y*packet₀.amplitude (receivingScale H axes size) j.1 y)*
    (plan.scheme j.1 j.2.1).weight j.2.2|≤_
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul one two (abs_nonneg _) hP.le) three (abs_nonneg _) (mul_nonneg hP.le hA.le)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "AtReceipt" a:arg J:arg U:arg initial:arg hist:arg lead:arg tail:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := σ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := q)
    (atlas := atlas) a J U initial hist lead tail held
local notation "AtReceiptEnergy" a:arg J:arg U:arg initial:arg hist:arg lead:arg tail:arg held:arg =>
  ElectedTerminalReceiptAtOfEnergy («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := σ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (energySpray := energySpray) (q := q)
    (atlas := atlas) a J U initial hist lead tail held

/-- Price the charge and both terminal errors on the same atlas. The
first price already applies to the later funded plan everywhere in the
chart, hence in particular on each native observation set. -/
theorem elected_funded_atlas_receipt
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1})
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (J : ℕ) (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (inside : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (chart : ∀ a,U a⊆(atlas.chart a).target) :
    ∃ bound>(0:ℝ),(∀ (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (pulse : M → Point)
    (pull : Model → M) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target),
    let T := terminalFourierChartData (Table t) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let plan := nativeInvoicePlan (N := criticalDim n) «D» z m raw pull ε pieces H
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => fundedHistoryStrength «D» σ strength (fun x => (pulse x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    ∀ (j : plan.Entry) y,|plan.slowCharge (packet₀.amplitude (receivingScale H axes size)) j y|≤ bound) ∧ ∃ K₀>0,∀ held≥(1:ℝ),∀ hist : «ι» → HistoryPrices,∃ KC>0,
      ∀ a,AtReceipt a J (U a) (fun _ => bound) (hist a) K₀ KC held := by
  obtain ⟨bound,positive,all⟩ := elected_initial_copy_charge
    (B := B) (spray := spray) (q := q) (seed := seed) (weight := weight) (weak := weak) (fields := fields)
    core copies hsf hds hd marked
  refine ⟨bound,positive,all,?_⟩
  exact elected_terminal_atlas_receipt hf hn hz J U opened inside chart
    (fun _ _ => bound) (fun _ _ => positive.le)

theorem elected_funded_atlas_receiptOfEnergy
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1})
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (J : ℕ) (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (inside : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (chart : ∀ a,U a⊆(atlas.chart a).target) :
    ∃ bound>(0:ℝ),(∀ (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (pulse : M → Point)
    (pull : Model → M) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target),
    let T := terminalFourierChartData (TableEnergy t) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let plan := nativeInvoicePlan (N := criticalDim n) «D» z m raw pull ε pieces H
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => fundedHistoryStrength «D» σ strength (fun x => (pulse x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    ∀ (j : plan.Entry) y,|plan.slowCharge (packet₀.amplitude (receivingScale H axes size)) j y|≤ bound) ∧ ∃ K₀>0,∀ held≥(1:ℝ),∀ hist : «ι» → HistoryPrices,∃ KC>0,
      ∀ a,AtReceiptEnergy a J (U a) (fun _ => bound) (hist a) K₀ KC held := by
  obtain ⟨bound,positive,all⟩ := elected_initial_copy_chargeOfEnergy
    (B := B) (energySpray := energySpray) (q := q) (seed := seed) (weight := weight) (weak := weak) (fields := fields)
    core copies hsf hds hd marked
  refine ⟨bound,positive,all,?_⟩
  exact elected_terminal_atlas_receiptOfEnergy hf hn hz J U opened inside chart
    (fun _ _ => bound) (fun _ _ => positive.le)

#print axioms elected_initial_copy_charge
#print axioms elected_funded_atlas_receipt
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
