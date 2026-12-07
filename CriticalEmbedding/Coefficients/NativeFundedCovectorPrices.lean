import CriticalEmbedding.Coefficients.NativeFundedOccurrencePrices
import CriticalEmbedding.Coefficients.NativeWindowPriceBook

/-! The fixed material one-form in every physical tangent invoice
retains the actual solved receiver, all shifts, and every copy. Its
jet price multiplies the signed event fee at the incoming pulse. -/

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
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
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
open Installation.FiniteInstallationFamily
open Endpoint CriticalEmbedding.SignedPencils.P04

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin (D.beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "zeroTime" => (fun _ : M => (⟨0,by simp⟩ : Pulse))

variable (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord₄ Radius B) (q : Raw)
local notation "Table" t => electedFourierTable D raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "Debit" o p t s => electedInnerDebit D raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "anchor" => Table zeroTime
local notation "reference" => Debit (fun _ => 1) 1 1 1


local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Split" => (∀ x : M,WithLp 2 (CriticalEmbedding.E (D.beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
local notation "Point" => Icc (materialPulseLower 4) (materialPulseUpper 4)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels reference) (criticalDim n)
local notation "Scheme" => nativeFundedScheme (N := criticalDim n) D reference z m ε

private local instance (j : ℕ) : Fintype (RetainedPlanePoint j) := Fintype.ofFinite _
private local instance (j : ℕ) (pj : 0<j) : Fintype (RetainedFlag (RetainedPlanePoint j) (oldRetainedLines j pj)) :=
  Fintype.ofFinite _

variable {D raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}
variable {ι : Type*} [Finite ι]

variable (core : Site → Set M) (copies : ClosedCopyPrograms D.name core d ds)
local notation "pieces" => originalPaidCopyWeight core copies
local notation "Share" => nativeFundedPartition (N := criticalDim n) D reference pieces
local notation "Occ" => (Σ o : Ev,Σ c : Fin 2,Fin ((Scheme) o c).count)


private theorem fundedRemainder_smooth {n N : ℕ} {R A D C : Type*} [Fintype R] [Fintype A] [Fintype D] [Fintype C]
    (p : MainPacket R A n N N) (plan : CopyPlan (MainPacket.Event A N) D C n)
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
    | inr out =>
      constructor
      · exact recv out.1.1
      · first | exact recv out.1.1 | exact (phase out.1.1).fderiv_of_isOpen (m:=∞) ho (by simp)
  have angular := (packet_event_phase_regular p U phase evt).fderiv_of_isOpen (m:=∞) ho (by simp)
  unfold paidRemainder
  exact ContDiffOn.sum fun c _ => (part evt c).smul
    (packet_funding_remainder_smooth (plan.scheme evt c) _ _ _ _ _ U first.1 first.2 angular (shift evt c) (step evt c))

/-- All costs precede the later graph and the normalized pulse width.
Changing the rotation mark changes the true amplitude and preserves the
material firsts in the copy remainder. -/
theorem elected_covector_jet_prices (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (Φ : Ax → M → ℝ) (smoothΦ : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Φ i)) (J : ℕ) (e : ι → OpenPartialHomeomorph M Model)
    (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (K U : ι → Set Model) (hc : ∀ l,IsCompact (K l)) (ho : ∀ l,IsOpen (U l))
    (sub : ∀ l,K l⊆U l) (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ bill : ι → Ev → ℝ,(∀ l evt,0<bill l evt) ∧ ∃ limit>(0:ℝ),limit≤1 ∧
    ∀ (base rp : Scale),(base:ℝ)≤limit → (rp:ℝ)≤base →
    ∀ {N m' : ℕ} (data : Recipe M m' 4),data.weight=weight → data.pulsePhase=φ →
    ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
      (valid : cols.Valid (n:=n) data F) (carry : Carries (n:=n) F st)
      (o : Fin D.beforePulse → ℝ) (up rt strength : ℝ) (L : Split) (l : ι),
    let p := incomingPulseMark data cols F st valid carry rp
    let pull := ((e l).symm : Model → M)
    let T := terminalFourierChartData (Table (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (p x))) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let axes := fun a y => terminalNamedAxis (L (pull y)) a
    let size := fun a y => paidHistoryStrength D σ strength (fun x => (p x).val) a (pull y)
    let packet₀ := carriedMainPacket T H (fun y => L (pull y)) id
    let plan := nativeInvoicePlan (N:=criticalDim n) D z m raw pull ε pieces H
    let recv := receivingFirst H (fun i => fderiv ℝ (Φ i ∘ pull))
    ∀ evt : Ev,JetBudget J rp (U l) (K l)
      (packet₀.paidCovector plan (receivingScale H axes size) recv evt) (bill l evt) := by
  classical
  obtain ⟨A,posA,limit,hlim,one,events⟩ := elected_event_jet_prices (seed:=seed) (B:=B) (spray:=spray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) J e he K U hc ho sub chart φ hφ hsf hds hd marked
  by_cases existsSplit : Nonempty Split
  · let L₀ : Split := Classical.choice existsSplit
    let foot (l : ι) := ((e l).symm : Model → M)
    let W (l : ι) := terminalDebitChartData reference (foot l)
    let Tf (l : ι) := terminalFourierChartData anchor (foot l)
    let p₀ (l : ι) := carriedMainPacket (Tf l) (W l) (fun y => L₀ (foot l y)) id
    let plan₀ (l : ι) := nativeInvoicePlan (N:=criticalDim n) D z m raw (foot l) ε pieces (W l)
    let v₀ (l : ι) := receivingFirst (W l) (fun i => fderiv ℝ (Φ i ∘ foot l))
    let rem (l : ι) (evt : Ev) := paidRemainder (p₀ l) (plan₀ l) (v₀ l) evt
    have pull (l : ι) (g : M → ℝ) (hg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ g) :
        ContDiffOn ℝ ∞ (g ∘ foot l) (U l) :=
      (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
    have regular (l : ι) (evt : Ev) : ContDiffOn ℝ ∞ (rem l evt) (U l) := by
      have reg := native_registered_phase_regular (N:=criticalDim n) D z raw rawSmooth (Tf l)
        (W l) (fun y => L₀ (foot l y)) (e l) (he l) (U l) (chart l)
      have phase (j : physicalTerminalLabels reference) : ContDiffOn ℝ ∞ ((p₀ l).phase j) (U l) := reg j
      have recv (j : physicalTerminalLabels reference) : ContDiffOn ℝ ∞ (v₀ l j) (U l) := by
        cases j with
        | inl j => exact contDiffOn_const
        | inr j => exact (pull l _ (smoothΦ j.1)).fderiv_of_isOpen (m:=∞) (ho l) (by simp)
      have original := native_invoice_global_entries (N:=criticalDim n) D reference z m raw ε pieces (foot l)
      have part (j : Ev) (c : Fin 2) : ContDiffOn ℝ ∞ ((plan₀ l).partition j c) (U l) := by
        rw [show (plan₀ l).partition j c=(Share) j c ∘ foot l from original.2 j c]
        let program := ClosedCopyPrograms.partitions (I:=IM) D.name core d ds copies
        exact pull l _ (native_funded_partition_smooth (N:=criticalDim n) D reference _ program.choose j c)
      have first := native_invoice_firsts_regular (N:=criticalDim n) D z m raw rawSmooth (W l) ε pieces
        (e l) (he l) (U l) (ho l) (chart l)
      exact fundedRemainder_smooth (p₀ l) (plan₀ l) (v₀ l) (U l) (ho l) phase recv part
        (fun j c => (first j c).1) (fun j c => (first j c).2) evt
    choose R nn bound using fun l => fixed_packet_field_prices (rem l) (K l) (U l)
      (hc l) (ho l) (sub l) (regular l) J
    let bill (l : ι) (evt : Ev) := 1+(2:ℝ)^J*A l*R l evt
    have positive (l : ι) (evt : Ev) : 0<bill l evt :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (by positivity) (posA l).le) (nn l evt))
    refine ⟨bill,positive,limit,hlim,one,?_⟩
    intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L l
      pulse inv T H axes size pkt plan recv evt
    have amp := events base rp narrow below data hw ph cols F st valid carry o up rt strength L l evt
    have fixed : paidRemainder pkt plan recv evt=rem l evt := by
      rcases evt with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,tag⟩ | ⟨⟨i,h⟩,tag⟩
      · cases i <;> cases j <;> rfl
      · cases i <;> rfl
    have remBill := bound l rp (below.trans (narrow.trans one)) (U l) (K l) Subset.rfl Subset.rfl evt
    have actual := paidCovector_jet_price pkt plan recv (receivingScale H axes size) evt (A l) (R l evt)
      (ho l) (sub l) amp (by rw [fixed]; exact remBill)
    exact actual.le (le_add_of_nonneg_left zero_le_one)
  · refine ⟨fun _ _ => 1,fun _ _ => zero_lt_one,limit,hlim,one,?_⟩
    intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L
    exact (existsSplit ⟨L⟩).elim

#print axioms elected_covector_jet_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
