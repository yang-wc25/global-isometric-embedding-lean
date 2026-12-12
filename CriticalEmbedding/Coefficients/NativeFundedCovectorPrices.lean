import CriticalEmbedding.Coefficients.NativeFundedOccurrencePrices
import CriticalEmbedding.Coefficients.NativeWindowPriceBook

/-! The fixed material one-form in every physical tangent invoice
retains the actual solved receiver, all shifts, and every copy. Its
jet price multiplies the signed event fee at the incoming pulse. -/

noncomputable section
set_option maxHeartbeats 3200000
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
local notation "Debit" o:arg p:arg t:arg s:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "anchor" => Table zeroTime
local notation "reference" => Debit (fun _ => 1) 1 1 1


local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Site" => RetainedSite n («D».beforePulse+1)

local notation "Point" => Icc (materialPulseLower 4) (materialPulseUpper 4)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels reference) (criticalDim n)


private local instance (j : ℕ) : Fintype (RetainedPlanePoint j) := Fintype.ofFinite _
private local instance (j : ℕ) (pj : 0<j) : Fintype (RetainedFlag (RetainedPlanePoint j) (oldRetainedLines j pj)) :=
  Fintype.ofFinite _

local notation "Scheme" => nativeFundedScheme (N := criticalDim n) «D» reference z m ε
variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}
variable {«ι» : Type*} [Finite «ι»]

variable (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "pieces" => originalPaidCopyWeight core copies
local notation "Share" => nativeFundedPartition (N := criticalDim n) «D» reference pieces

private theorem fundedRemainder_smooth {n N : ℕ} {R A Donor Copy : Type*} [Fintype R] [Fintype A] [Fintype Donor] [Fintype Copy]
    (p : MainPacket R A n N N) (plan : CopyPlan (MainPacket.Event A N) Donor Copy n)
    (v : A → CriticalEmbedding.E n → StrongDual ℝ (CriticalEmbedding.E n))
    (U : Set (CriticalEmbedding.E n)) (ho : IsOpen U)
    (phase : ∀ i,ContDiffOn ℝ ∞ (p.phase i) U) (recv : ∀ i,ContDiffOn ℝ ∞ (v i) U)
    (part : ∀ evt c,ContDiffOn ℝ ∞ (plan.partition evt c) U)
    (shift : ∀ evt c,ContDiffOn ℝ ∞ (plan.shiftFirst evt c) U)
    (step : ∀ evt c,ContDiffOn ℝ ∞ (plan.stepFirst evt c) U)
    (evt : MainPacket.Event A N) : ContDiffOn ℝ ∞ (paidRemainder p plan v evt) U := by
  have first : ContDiffOn ℝ ∞ (p.firstLeft v evt) U ∧ ContDiffOn ℝ ∞ (p.firstRight v evt) U := by
    cases evt with
    | inl pair => exact ⟨(phase pair.1.1.1).fderiv_of_isOpen (m:=∞) ho (by simp),
        (phase pair.1.2.1).fderiv_of_isOpen (m:=∞) ho (by simp)⟩
    | inr out => exact ⟨recv out.1.1,recv out.1.1⟩
  have angular := (funded_event_phase_regular p U phase evt).fderiv_of_isOpen (m:=∞) ho (by simp)
  unfold paidRemainder
  apply ContDiffOn.sum
  intro c _
  exact (part evt c).smul
    (funded_remainder_smooth (plan.scheme evt c) _ _ _ _ _ U first.1 first.2 angular (shift evt c) (step evt c))

/-- Masks and accelerations enter the amplitude only. The remaining
one-form is determined by the actual material phases, the
receiving firsts and the four indicated fields of the actual plan. -/
private theorem fundedRemainder_congr {n N : ℕ} {R A Donor Copy : Type*}
    [Fintype R] [Fintype A] [Fintype Donor] [Fintype Copy]
    (p q : MainPacket R A n N N)
    (P Q : CopyPlan (MainPacket.Event A N) Donor Copy n)
    (v w : A → CriticalEmbedding.E n → StrongDual ℝ (CriticalEmbedding.E n))
    (phase : p.phase = q.phase) (read : v = w)
    (copies : ∀ j c, P.scheme j c = Q.scheme j c ∧ P.partition j c = Q.partition j c ∧
      P.shiftFirst j c = Q.shiftFirst j c ∧ P.stepFirst j c = Q.stepFirst j c)
    (j : MainPacket.Event A N) : paidRemainder p P v j = paidRemainder q Q w j := by
  subst w
  have atom (i : MainPacket.Atom A) (y : CriticalEmbedding.E n) :
      p.slow y (p.atomRow i) = q.slow y (q.atomRow i) := by
    unfold MainPacket.atomRow
    rw [map_zsmul,map_zsmul]
    exact congrArg (fun a : ℝ => TerminalFourierData.harmonicOrder i.2 • a)
      (congrFun (congrFun phase i.1) y)
  have ep : p.eventPhase j = q.eventPhase j := by
    funext y
    rcases j with ⟨⟨i,k⟩,ch⟩ | ⟨i,tag⟩
    · have sub : p.slow y (p.atomRow i - p.atomRow k) = q.slow y (q.atomRow i - q.atomRow k) := by
        rw [map_sub,map_sub,atom i y,atom k y]
      have add : p.slow y (p.atomRow i + p.atomRow k) = q.slow y (q.atomRow i + q.atomRow k) := by
        rw [map_add,map_add,atom i y,atom k y]
      fin_cases ch
      · exact sub
      · exact add
      · exact sub
      · exact add
    · exact atom i y
  have left : p.firstLeft v j = q.firstLeft v j := by
    cases j with
    | inl pair =>
      change fderiv ℝ (p.phase pair.1.1.1) = fderiv ℝ (q.phase pair.1.1.1)
      rw [phase]
    | inr receiver => rfl
  have right : p.firstRight v j = q.firstRight v j := by
    cases j with
    | inl pair =>
      change fderiv ℝ (p.phase pair.1.2.1) = fderiv ℝ (q.phase pair.1.2.1)
      rw [phase]
    | inr receiver => rfl
  have angle : p.angularFirst j = q.angularFirst j := by
    change fderiv ℝ (p.eventPhase j) = fderiv ℝ (q.eventPhase j)
    rw [ep]
  funext x
  unfold paidRemainder
  refine Finset.sum_congr rfl ?_
  intro c _
  obtain ⟨scheme,part,shift,step⟩ := copies j c
  rw [scheme,part,shift,step,left,right,angle]

/-- All costs precede the later graph and the normalized pulse width.
Changing the rotation mark changes the true amplitude and preserves the
material firsts in the copy remainder. -/
theorem elected_covector_jet_prices (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (Φ : Ax → M → ℝ) (smoothΦ : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Φ i)) (J : ℕ) (e : «ι» → OpenPartialHomeomorph M Model)
    (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (K U : «ι» → Set Model) (hc : ∀ l,IsCompact (K l)) (ho : ∀ l,IsOpen (U l))
    (sub : ∀ l,K l⊆U l) (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ bill : «ι» → Ev → ℝ,(∀ l evt,0<bill l evt) ∧ ∃ limit>(0:ℝ),limit≤1 ∧
    ∀ (base rp : FiniteInstallationFamily.Scale),(base:ℝ)≤limit → (rp:ℝ)≤base →
    ∀ {N m' : ℕ} (data : Recipe M m' 4),data.weight=weight → data.pulsePhase=φ →
    ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
      (valid : cols.Valid (n:=n) data F) (carry : Carries (n:=n) F st)
      (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (L : (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)) (l : «ι»),
    let p := incomingPulseMark data cols F st valid carry rp
    let pull := ((e l).symm : Model → M)
    let T := terminalFourierChartData (Table (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (p x))) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => jetHistoryStrength «D» σ strength (fun x => (p x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    let plan := nativeInvoicePlan (N:=criticalDim n) «D» z m raw pull ε pieces H
    let recv := receivingFirst H (fun i => fderiv ℝ (Φ i ∘ pull))
    ∀ evt : Ev,JetBudget J rp (U l) (K l)
      (packet₀.paidCovector plan (receivingScale H axes size) recv evt) (bill l evt) := by
  classical
  obtain ⟨A,posA,limit,hlim,one,events⟩ := elected_event_jet_prices (seed:=seed) (B:=B) (spray:=spray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) J e he K U hc ho sub chart φ hφ hsf hds hd marked
  by_cases existsSplit : Nonempty (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
  · let L₀ : (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) := Classical.choice existsSplit
    let foot (l : «ι») := ((e l).symm : Model → M)
    let W (l : «ι») := terminalDebitChartData reference (foot l)
    let Tf (l : «ι») := terminalFourierChartData anchor (foot l)
    let p₀ (l : «ι») := fundedCarriedMainPacket (Tf l) (W l) (fun y => L₀ (foot l y)) id
    let plan₀ (l : «ι») := nativeInvoicePlan (N:=criticalDim n) «D» z m raw (foot l) ε pieces (W l)
    let v₀ (l : «ι») := receivingFirst (W l) (fun i => fderiv ℝ (Φ i ∘ foot l))
    let rem (l : «ι») (evt : Ev) := paidRemainder (p₀ l) (plan₀ l) (v₀ l) evt
    have pull (l : «ι») (g : M → ℝ) (hg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ g) :
        ContDiffOn ℝ ∞ (g ∘ foot l) (U l) :=
      (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
    have regular (l : «ι») (evt : Ev) : ContDiffOn ℝ ∞ (rem l evt) (U l) := by
      have phase (j : physicalTerminalLabels reference) : ContDiffOn ℝ ∞ ((p₀ l).phase j) (U l) := by
        have same : (p₀ l).phase = fundedMaterialPhase «D» z raw (foot l) (W l) :=
          carried_phase_fundedMaterialPhase «D» z raw (foot l) (Tf l) (W l) (fun y => L₀ (foot l y))
        rw [same]
        exact fundedMaterialPhase_smooth «D» z raw rawSmooth (W l) (e l) (he l) (U l) (chart l) j
      have recv (j : physicalTerminalLabels reference) : ContDiffOn ℝ ∞ (v₀ l j) (U l) := by
        cases j with
        | inl j => exact contDiffOn_const
        | inr j => exact (pull l _ (smoothΦ j.1)).fderiv_of_isOpen (m:=∞) (ho l) (by simp)
      have original := native_invoice_global_entries (N:=criticalDim n) «D» reference z m raw ε pieces (foot l)
      have part (j : Ev) (c : Fin 2) : ContDiffOn ℝ ∞ ((plan₀ l).partition j c) (U l) := by
        rw [show (plan₀ l).partition j c=(Share) j c ∘ foot l from original.2 j c]
        let program := ClosedCopyPrograms.partitions (I:=IM) «D».name core d ds copies
        exact pull l _ (native_funded_partition_smooth (N:=criticalDim n) «D» reference _ program.choose j c)
      have first := native_funded_firsts_regular (N:=criticalDim n) «D» reference z m raw rawSmooth
        ε pieces (e l) (he l)
      exact fundedRemainder_smooth (p₀ l) (plan₀ l) (v₀ l) (U l) (ho l) phase recv part
        (fun j c => (first j c).1.mono (chart l)) (fun j c => (first j c).2.mono (chart l)) evt
    choose R nn bound using fun l => jet_fixed_field_prices (rem l) (K l) (U l)
      (hc l) (ho l) (sub l) (regular l) J
    let bill (l : «ι») (evt : Ev) := 1+(2:ℝ)^J*A l*R l evt
    have positive (l : «ι») (evt : Ev) : 0<bill l evt :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (by positivity) (posA l).le) (nn l evt))
    refine ⟨bill,positive,limit,hlim,one,?_⟩
    intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L l
      pulse inv T H axes size pkt plan recv evt
    have amp := events base rp narrow below data hw ph cols F st valid carry o up rt strength L l evt
    have fixed : paidRemainder pkt plan recv evt=rem l evt := by
      refine fundedRemainder_congr pkt (p₀ l) plan (plan₀ l) recv (v₀ l) ?_ ?_ ?_ evt
      · have actual : pkt.phase = fundedMaterialPhase «D» z raw inv H :=
          carried_phase_fundedMaterialPhase «D» z raw inv T H (fun y => L (inv y))
        have original : (p₀ l).phase = fundedMaterialPhase «D» z raw (foot l) (W l) :=
          carried_phase_fundedMaterialPhase «D» z raw (foot l) (Tf l) (W l) (fun y => L₀ (foot l y))
        refine actual.trans (Eq.trans ?_ original.symm)
        funext j
        cases j <;> rfl
      · funext j
        cases j <;> rfl
      · intro v c
        cases v with
        | inl pair =>
          rcases pair with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,tag⟩
          cases i <;> cases j <;> exact ⟨rfl,rfl,rfl,rfl⟩
        | inr receiver =>
          rcases receiver with ⟨⟨i,h⟩,tag⟩
          cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩
    have remBill := bound l rp (below.trans (narrow.trans one)) (U l) (K l) Subset.rfl Subset.rfl evt
    have actual := paidCovector_jet_price pkt plan recv (receivingScale H axes size) evt (A l) (R l evt)
      (ho l) (sub l) amp (by rw [fixed]; exact remBill)
    exact actual.le (le_add_of_nonneg_left zero_le_one)
  · refine ⟨fun _ _ => 1,fun _ _ => zero_lt_one,limit,hlim,one,?_⟩
    intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L
    exact (existsSplit ⟨L⟩).elim

section EnergyJets
variable {energySpray}
local notation "TableEnergy" t:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B energySpray q t
local notation "anchorEnergy" => TableEnergy zeroTime

/-- All costs precede the later graph and the normalized pulse width.
Changing the rotation mark changes the true amplitude and preserves the
material firsts in the copy remainder. -/
theorem elected_covector_jet_pricesOfEnergy (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (Φ : Ax → M → ℝ) (smoothΦ : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Φ i)) (J : ℕ) (e : «ι» → OpenPartialHomeomorph M Model)
    (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (K U : «ι» → Set Model) (hc : ∀ l,IsCompact (K l)) (ho : ∀ l,IsOpen (U l))
    (sub : ∀ l,K l⊆U l) (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ bill : «ι» → Ev → ℝ,(∀ l evt,0<bill l evt) ∧ ∃ limit>(0:ℝ),limit≤1 ∧
    ∀ (base rp : FiniteInstallationFamily.Scale),(base:ℝ)≤limit → (rp:ℝ)≤base →
    ∀ {N m' : ℕ} (data : Recipe M m' 4),data.weight=weight → data.pulsePhase=φ →
    ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
      (valid : cols.Valid (n:=n) data F) (carry : Carries (n:=n) F st)
      (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (L : (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)) (l : «ι»),
    let p := incomingPulseMark data cols F st valid carry rp
    let pull := ((e l).symm : Model → M)
    let T := terminalFourierChartData (TableEnergy (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (p x))) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => jetHistoryStrength «D» σ strength (fun x => (p x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    let plan := nativeInvoicePlan (N:=criticalDim n) «D» z m raw pull ε pieces H
    let recv := receivingFirst H (fun i => fderiv ℝ (Φ i ∘ pull))
    ∀ evt : Ev,JetBudget J rp (U l) (K l)
      (packet₀.paidCovector plan (receivingScale H axes size) recv evt) (bill l evt) := by
  classical
  obtain ⟨A,posA,limit,hlim,one,events⟩ := elected_event_jet_pricesOfEnergy (seed:=seed) (B:=B) (energySpray:=energySpray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) J e he K U hc ho sub chart φ hφ hsf hds hd marked
  by_cases existsSplit : Nonempty (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
  · let L₀ : (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) := Classical.choice existsSplit
    let foot (l : «ι») := ((e l).symm : Model → M)
    let W (l : «ι») := terminalDebitChartData reference (foot l)
    let Tf (l : «ι») := terminalFourierChartData anchorEnergy (foot l)
    let p₀ (l : «ι») := fundedCarriedMainPacket (Tf l) (W l) (fun y => L₀ (foot l y)) id
    let plan₀ (l : «ι») := nativeInvoicePlan (N:=criticalDim n) «D» z m raw (foot l) ε pieces (W l)
    let v₀ (l : «ι») := receivingFirst (W l) (fun i => fderiv ℝ (Φ i ∘ foot l))
    let rem (l : «ι») (evt : Ev) := paidRemainder (p₀ l) (plan₀ l) (v₀ l) evt
    have pull (l : «ι») (g : M → ℝ) (hg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ g) :
        ContDiffOn ℝ ∞ (g ∘ foot l) (U l) :=
      (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
    have regular (l : «ι») (evt : Ev) : ContDiffOn ℝ ∞ (rem l evt) (U l) := by
      have phase (j : physicalTerminalLabels reference) : ContDiffOn ℝ ∞ ((p₀ l).phase j) (U l) := by
        have same : (p₀ l).phase = fundedMaterialPhase «D» z raw (foot l) (W l) :=
          carried_phase_fundedMaterialPhase «D» z raw (foot l) (Tf l) (W l) (fun y => L₀ (foot l y))
        rw [same]
        exact fundedMaterialPhase_smooth «D» z raw rawSmooth (W l) (e l) (he l) (U l) (chart l) j
      have recv (j : physicalTerminalLabels reference) : ContDiffOn ℝ ∞ (v₀ l j) (U l) := by
        cases j with
        | inl j => exact contDiffOn_const
        | inr j => exact (pull l _ (smoothΦ j.1)).fderiv_of_isOpen (m:=∞) (ho l) (by simp)
      have original := native_invoice_global_entries (N:=criticalDim n) «D» reference z m raw ε pieces (foot l)
      have part (j : Ev) (c : Fin 2) : ContDiffOn ℝ ∞ ((plan₀ l).partition j c) (U l) := by
        rw [show (plan₀ l).partition j c=(Share) j c ∘ foot l from original.2 j c]
        let program := ClosedCopyPrograms.partitions (I:=IM) «D».name core d ds copies
        exact pull l _ (native_funded_partition_smooth (N:=criticalDim n) «D» reference _ program.choose j c)
      have first := native_funded_firsts_regular (N:=criticalDim n) «D» reference z m raw rawSmooth
        ε pieces (e l) (he l)
      exact fundedRemainder_smooth (p₀ l) (plan₀ l) (v₀ l) (U l) (ho l) phase recv part
        (fun j c => (first j c).1.mono (chart l)) (fun j c => (first j c).2.mono (chart l)) evt
    choose R nn bound using fun l => jet_fixed_field_prices (rem l) (K l) (U l)
      (hc l) (ho l) (sub l) (regular l) J
    let bill (l : «ι») (evt : Ev) := 1+(2:ℝ)^J*A l*R l evt
    have positive (l : «ι») (evt : Ev) : 0<bill l evt :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (by positivity) (posA l).le) (nn l evt))
    refine ⟨bill,positive,limit,hlim,one,?_⟩
    intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L l
      pulse inv T H axes size pkt plan recv evt
    have amp := events base rp narrow below data hw ph cols F st valid carry o up rt strength L l evt
    have fixed : paidRemainder pkt plan recv evt=rem l evt := by
      refine fundedRemainder_congr pkt (p₀ l) plan (plan₀ l) recv (v₀ l) ?_ ?_ ?_ evt
      · have actual : pkt.phase = fundedMaterialPhase «D» z raw inv H :=
          carried_phase_fundedMaterialPhase «D» z raw inv T H (fun y => L (inv y))
        have original : (p₀ l).phase = fundedMaterialPhase «D» z raw (foot l) (W l) :=
          carried_phase_fundedMaterialPhase «D» z raw (foot l) (Tf l) (W l) (fun y => L₀ (foot l y))
        refine actual.trans (Eq.trans ?_ original.symm)
        funext j
        cases j <;> rfl
      · funext j
        cases j <;> rfl
      · intro v c
        cases v with
        | inl pair =>
          rcases pair with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,tag⟩
          cases i <;> cases j <;> exact ⟨rfl,rfl,rfl,rfl⟩
        | inr receiver =>
          rcases receiver with ⟨⟨i,h⟩,tag⟩
          cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩
    have remBill := bound l rp (below.trans (narrow.trans one)) (U l) (K l) Subset.rfl Subset.rfl evt
    have actual := paidCovector_jet_price pkt plan recv (receivingScale H axes size) evt (A l) (R l evt)
      (ho l) (sub l) amp (by rw [fixed]; exact remBill)
    exact actual.le (le_add_of_nonneg_left zero_le_one)
  · refine ⟨fun _ _ => 1,fun _ _ => zero_lt_one,limit,hlim,one,?_⟩
    intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L
    exact (existsSplit ⟨L⟩).elim

end EnergyJets

#print axioms elected_covector_jet_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
