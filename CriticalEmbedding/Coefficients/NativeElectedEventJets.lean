import CriticalEmbedding.Coefficients.NativeInvoiceEventBounds
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt
import CriticalEmbedding.Coefficients.NativeMarkedEventCharges
import CriticalEmbedding.Coefficients.NativeIncomingRadialPrices
import CriticalEmbedding.Coefficients.NativeIncomingHarmonicCoordinates

/-! Pay the material amplitudes of every registered event on the same
selected Fourier table. The earlier radius accommodates the true pulse
inside each harmonic and the receiver. The price is uniform under all
later choices of the graph, splitting and donor heights. -/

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
open Installation.FiniteInstallationFamily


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


private local instance (j : ℕ) : Fintype (RetainedPlanePoint j) := Fintype.ofFinite _
private local instance (j : ℕ) (pj : 0<j) : Fintype (RetainedFlag (RetainedPlanePoint j) (oldRetainedLines j pj)) :=
  Fintype.ofFinite _

local notation "initialReceiver" => (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))

def jetHistoryStrength (σ : Site → M → ℝ) (C : ℝ) (pulse : M → ℝ) (i : Ax) : M → ℝ :=
  Fin.lastCases pulse (fun j : Fin «D».beforePulse => physicalDonorWeight σ initialReceiver C j.castSucc) i

private theorem jet_cutoff_times_strength (d σ : Site → M → ℝ)
    (marked : ∀ s, tsupport (d s)⊆interior {x | σ s x=1}) (C : ℝ) (pulse : M → ℝ)
    (s : Site) (x : M) :
    d s x*jetHistoryStrength «D» σ C pulse (initialReceiver s) x =
      d s x*(if initialReceiver s=Fin.last «D».beforePulse then pulse x else 1) := by
  classical
  generalize here : initialReceiver s=i
  revert here
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro _
    simp [jetHistoryStrength]
  · intro ord
    simp only [jetHistoryStrength,Fin.lastCases_castSucc,Fin.castSucc_ne_last,if_false,mul_one]
    by_cases active : d s x=0
    · rw [active,zero_mul]
    · have hact : x ∈ {y | σ s y=1} := interior_subset (marked s (subset_tsupport _ active))
      have own : physicalDonorWeight σ initialReceiver C j.castSucc x=1 := by
        rw [← ord]
        exact physicalDonorWeight_on_mark σ initialReceiver C s x hact
      rw [own,mul_one]


/-- A derivative bound on the fixed chart also prices the copy partition and
the covectors on every smaller observation set. -/
theorem jet_fixed_field_prices {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : I → Model → Y) (K U : Set (Model))
    (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (f i) U) (J : ℕ) :
    ∃ B : I → ℝ, (∀ i, 0≤B i) ∧ ∀ (r : FiniteInstallationFamily.Scale), (r:ℝ)≤1 →
      ∀ (O S : Set (Model)), O⊆U → S⊆K → ∀ i, JetBudget J r O S (f i) (B i) := by
  choose R nn bound using fun i => GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    compact opened inside (f i) (smooth i)
  let B (i : I) := ∑ j∈Finset.range (J+1), R i j
  have b (i : I) : 0≤B i := Finset.sum_nonneg fun j _ => nn i j
  refine ⟨B,b,?_⟩
  intro r small O S sub obs i
  refine ⟨((smooth i).mono sub).of_le (by simp),b i,?_⟩
  intro j hj x hx
  have h := Finset.single_le_sum (s:=Finset.range (J+1)) (f:=R i) (fun j _ => nn i j)
    (Finset.mem_range.mpr (by omega : j<J+1))
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r.property.le small)).trans
    ((bound i j x (obs hx)).trans h)

private def masterInvoiceScalar {Ord Res A Mode S : Type*}
    (data : SlowDebit.FourPartData Ord Res A Mode S Model)
    (i : MasterEntry data) (h : Fin 2) (x : Model) : ℝ :=
  if h=0 then data.cutoff i.2.1 x * (-(data.masterAmplitude*data.code i.1 i.2.2.1)) else 0

private theorem uniform_event_values {I : Type*} [Fintype I] (v : I → ℝ) :
    ∃ k>0,∀ i,|v i|≤k := by
  classical
  let k := 1+∑ i,|v i|
  refine ⟨k,by dsimp [k]; positivity,?_⟩
  intro i
  have h : |v i|≤∑ j,|v j| := Finset.single_le_sum (f := fun j => |v j|)
    (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  dsimp [k]
  linarith


private theorem uniform_chart_prices {«ι» A : Type*} [Fintype A] (J : ℕ)
    (K U : «ι» → Set Model) (hc : ∀ l,IsCompact (K l)) (ho : ∀ l,IsOpen (U l)) (sub : ∀ l,K l⊆U l)
    (f : «ι» → A → Model → ℝ) (sm : ∀ l i,ContDiffOn ℝ ∞ (f l i) (U l)) :
    ∃ fee : «ι» → ℝ,(∀ l,0<fee l) ∧ ∀ (r : FiniteInstallationFamily.Scale),(r:ℝ)≤1 → ∀ l i,
      JetBudget J r (U l) (K l) (f l i) (fee l) := by
  choose price nn bound using fun l => jet_fixed_field_prices (f l) (K l) (U l) (hc l) (ho l) (sub l) (sm l) J
  choose fee pos upper using fun l => uniform_event_values (price l)
  exact ⟨fee,pos,fun r hr l i => ((bound l r hr (U l) (K l) Subset.rfl Subset.rfl i).le
    ((le_abs_self _).trans (upper l i)))⟩

private theorem scalar_zero_jet (J : ℕ) (r : FiniteInstallationFamily.Scale) (O S : Set Model) :
    JetBudget J r O S (fun _ => (0:ℝ)) 0 := by
  refine ⟨contDiffOn_const,le_rfl,?_⟩
  intro i _ y _
  cases i with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ i => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]

variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}
variable {«ι» : Type*} [Finite «ι»]

/-- A single common fee for the complete normalized amplitude jet in
each chart, on the original registered placements and all signed
pair and receiver events. -/
theorem elected_event_jet_prices (J : ℕ) (e : «ι» → OpenPartialHomeomorph M Model)
    (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (K U : «ι» → Set Model) (hc : ∀ l,IsCompact (K l)) (ho : ∀ l,IsOpen (U l))
    (sub : ∀ l,K l⊆U l) (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ fee : «ι» → ℝ,(∀ l,0<fee l) ∧ ∃ limit>(0:ℝ),limit≤1 ∧
    ∀ (base rp : FiniteInstallationFamily.Scale),(base:ℝ)≤limit → (rp:ℝ)≤base →
    ∀ {N m' : ℕ} (data : Recipe M m' 4),data.weight=weight → data.pulsePhase=φ →
    ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
      (valid : cols.Valid (n:=n) data F) (carry : Carries (n:=n) F st)
      (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (l : «ι»),
    let p := incomingPulseMark data cols F st valid carry rp
    let pull := ((e l).symm : Model → M)
    let T := terminalFourierChartData (Table (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (p x))) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => jetHistoryStrength «D» σ strength (fun x => (p x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    ∀ evt : MainPacket.Event (Label H) (criticalDim n), JetBudget J rp (U l) (K l) (packet₀.amplitude (receivingScale H axes size) evt) (fee l) := by
  classical
  let masks (l : «ι») : OldLine n ⊕ Site → Model → ℝ := Sum.elim
    (fun i => installedOptionalMask «D» sf ds i ∘ ((e l).symm : Model → M))
    (fun j => d j ∘ ((e l).symm : Model → M))
  have pull (l : «ι») (g : M → ℝ) (hg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (g ∘ ((e l).symm : Model → M)) (U l) :=
    (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
  have reg (l : «ι») (i : OldLine n ⊕ Site) : ContDiffOn ℝ ∞ (masks l i) (U l) := by
    cases i with
    | inl j => exact pull l _ (installedOptionalMask_smooth «D» sf ds hsf hds j)
    | inr j => exact pull l _ (hd j)
  obtain ⟨Msk,maskPos,maskBill⟩ := uniform_chart_prices J K U hc ho sub masks reg
  obtain ⟨slot,slotPos,slotBound⟩ := uniform_event_values
    (fun j : Ax × PublicMode n => (reference).masterAmplitude*(reference).code j.1 j.2)
  obtain ⟨harm,harmPos,buyH⟩ := elected_incoming_harmonic_coordinates «D» raw z m ρ sf θ d ds ε δ C code
    seed ord₄ Radius B spray 4 J e he ({q}:Set Raw) isCompact_singleton K U hc ho sub chart φ hφ
  obtain ⟨rad,radPos,buyR⟩ := incoming_radial_jet_prices 4 J e he K U hc ho sub chart φ hφ
  have bounds (i : Fin 4) (x : M) : |weight i x|≤1 := (fields.2.1 i x).2
  obtain ⟨rH,hH,hH₁,harmonics⟩ := buyH weight fields.1 bounds
  obtain ⟨rR,hR,hR₁,radial⟩ := buyR weight fields.1 bounds
  let atom (l : «ι») := max ((2:ℝ)^J*Msk l*harm) (slot*Msk l)
  let recv (l : «ι») := (2*slot)*max (Msk l) ((2:ℝ)^J*Msk l*rad)
  have nnA (l : «ι») : 0≤atom l :=
    (mul_nonneg (mul_nonneg (by positivity) (maskPos l).le) harmPos.le).trans (le_max_left _ _)
  have nnV (l : «ι») : 0≤recv l :=
    mul_nonneg (mul_nonneg (by norm_num) slotPos.le) ((maskPos l).le.trans (le_max_left _ _))
  let fee (l : «ι») := 1+max ((2:ℝ)^J*atom l*atom l) (recv l)
  have nnFee (l : «ι») : 0≤max ((2:ℝ)^J*atom l*atom l) (recv l) := (nnV l).trans (le_max_right _ _)
  refine ⟨fee,fun l => add_pos_of_pos_of_nonneg zero_lt_one (nnFee l),
    min rH rR,lt_min hH hR,(min_le_left _ _).trans hH₁,?_⟩
  intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L l p foot T H axes size packet₀ evt
  have sV := ho l
  have sK := sub l
  have hrp : (rp:ℝ)≤1 := below.trans (narrow.trans ((min_le_left _ _).trans hH₁))
  have both : K l⊆U l∩K l := fun y hy => ⟨sK hy,hy⟩
  have harmBill := harmonics base rp (narrow.trans (min_le_left _ _)) below data hw ph cols F st valid carry
    q (mem_singleton _) l (U l) (K l) sV Subset.rfl both
  have radBill := radial base rp (narrow.trans (min_le_right _ _)) below data hw ph cols F st valid carry
    l (U l) (K l) sV Subset.rfl both
  let ref := fun y : Model => (Nrm (foot y)).subtypeₗᵢ
  have weakAtom (i : ↥H.residual) (h : Fin 2) (tag : Bool) :
      JetBudget J rp (U l) (K l) (fundedWeakInvoiceAtom T H ref i h tag) (atom l) := by
    have mf : JetBudget J rp (U l) (K l) (H.residualMask i) (Msk l) := maskBill rp hrp l (.inl i.val)
    let freq := ((TerminalFourierData.harmonicOrder h : ℝ)⁻¹)
    have hf : |freq|≤1 := by fin_cases h <;> norm_num [freq,TerminalFourierData.harmonicOrder]
    have scale {g : Model → Amb} {c : ℝ} (hc : |c|≤1) (hg : JetBudget J rp (U l) (K l) g harm) :
        JetBudget J rp (U l) (K l) (fun y => H.residualMask i y • (c • g y)) (atom l) :=
      (JetBudget.smul sV sK mf ((JetBudget.const_smul sV sK c hg).le
        ((mul_le_mul_of_nonneg_right hc harmPos.le).trans_eq (one_mul _)))).le (le_max_left _ _)
    cases tag with
    | false =>
      exact scale (c := -freq) ((abs_neg _).le.trans hf) ((harmBill i.val (true,h)).1)
    | true => exact scale (c := freq) hf ((harmBill i.val (false,h)).1)
  have masterAtom (i : MasterEntry H) (h : Fin 2) :
      JetBudget J rp (U l) (K l) (masterInvoiceScalar H i h) (atom l) := by
    let c := H.masterAmplitude*H.code i.1 i.2.2.1
    have cut : JetBudget J rp (U l) (K l) (H.cutoff i.2.1) (Msk l) := maskBill rp hrp l (.inr i.2.1.val)
    by_cases hact : h=0
    · have value := JetBudget.const_smul sV sK (-c) cut
      have actual : masterInvoiceScalar H i h=(-c) • H.cutoff i.2.1 := by
        funext y
        simp only [masterInvoiceScalar,hact,if_pos rfl,Pi.smul_apply,smul_eq_mul,c]
        exact mul_comm _ _
      rw [actual]
      apply value.le
      rw [abs_neg]
      exact (mul_le_mul_of_nonneg_right (slotBound (i.1.val,i.2.2.1.val)) (maskPos l).le).trans (le_max_right _ _)
    · have actual : masterInvoiceScalar H i h=(fun _ => 0) := by funext y; simp [masterInvoiceScalar,hact]
      rw [actual]
      exact (scalar_zero_jet J rp (U l) (K l)).le (nnA l)
  have recvAtom (i : MasterEntry H) :
      JetBudget J rp (U l) (K l)
        (fun y => (-2*H.masterAmplitude*H.code i.1 i.2.2.1)*(H.cutoff i.2.1 y*size i.1 y)) (recv l) := by
    have owner : initialReceiver i.2.1.val=i.1.val := (Finset.mem_filter.mp i.2.1.property).2
    have cut : JetBudget J rp (U l) (K l) (H.cutoff i.2.1) (Msk l) := maskBill rp hrp l (.inr i.2.1.val)
    have together : (fun y => H.cutoff i.2.1 y * size i.1 y)=
        fun y => H.cutoff i.2.1 y*(if initialReceiver i.2.1.val=Fin.last «D».beforePulse then (p (foot y)).val else 1) := by
      funext y
      change d i.2.1.val (foot y)*jetHistoryStrength «D» σ strength (fun x => (p x).val) i.1.val (foot y)=_
      have eqn := jet_cutoff_times_strength «D» d σ marked strength (fun x => (p x).val) i.2.1.val (foot y)
      exact (congrArg (fun a : Ax => d i.2.1.val (foot y) *
        jetHistoryStrength «D» σ strength (fun x => (p x).val) a (foot y)) owner.symm).trans eqn
    have pair : JetBudget J rp (U l) (K l) (fun y => H.cutoff i.2.1 y*size i.1 y)
        (max (Msk l) ((2:ℝ)^J*Msk l*rad)) := by
      rw [together]
      by_cases last : initialReceiver i.2.1.val=Fin.last «D».beforePulse
      · simpa only [if_pos last,smul_eq_mul] using (JetBudget.smul sV sK cut radBill).le (le_max_right _ _)
      · simpa only [if_neg last,mul_one] using cut.le (le_max_left _ _)
    have value := JetBudget.const_smul sV sK (-2*H.masterAmplitude*H.code i.1 i.2.2.1) pair
    apply value.le
    have codeFee : |-(2:ℝ)*H.masterAmplitude*H.code i.1 i.2.2.1|≤2*slot := by
      rw [mul_assoc,abs_mul,show |-(2:ℝ)|=2 by norm_num]
      exact mul_le_mul_of_nonneg_left (slotBound (i.1.val,i.2.2.1.val)) (by norm_num)
    exact mul_le_mul_of_nonneg_right codeFee ((maskPos l).le.trans (le_max_left _ _))
  have all := carried_invoice_event_jets T H (fun y => L (foot y)) ref size sV sK
    (atom l) (recv l) (nnA l) (nnV l) weakAtom masterAtom recvAtom evt
  exact all.le (le_add_of_nonneg_left zero_le_one)

section EnergyJets
variable {energySpray}
local notation "TableEnergy" t:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B energySpray q t
local notation "anchorEnergy" => TableEnergy zeroTime

/-- A single common fee for the complete normalized amplitude jet in
each chart, on the original registered placements and all signed
pair and receiver events. -/
theorem elected_event_jet_pricesOfEnergy (J : ℕ) (e : «ι» → OpenPartialHomeomorph M Model)
    (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (K U : «ι» → Set Model) (hc : ∀ l,IsCompact (K l)) (ho : ∀ l,IsOpen (U l))
    (sub : ∀ l,K l⊆U l) (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ fee : «ι» → ℝ,(∀ l,0<fee l) ∧ ∃ limit>(0:ℝ),limit≤1 ∧
    ∀ (base rp : FiniteInstallationFamily.Scale),(base:ℝ)≤limit → (rp:ℝ)≤base →
    ∀ {N m' : ℕ} (data : Recipe M m' 4),data.weight=weight → data.pulsePhase=φ →
    ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
      (valid : cols.Valid (n:=n) data F) (carry : Carries (n:=n) F st)
      (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (l : «ι»),
    let p := incomingPulseMark data cols F st valid carry rp
    let pull := ((e l).symm : Model → M)
    let T := terminalFourierChartData (TableEnergy (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (p x))) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => jetHistoryStrength «D» σ strength (fun x => (p x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    ∀ evt : MainPacket.Event (Label H) (criticalDim n), JetBudget J rp (U l) (K l) (packet₀.amplitude (receivingScale H axes size) evt) (fee l) := by
  classical
  let masks (l : «ι») : OldLine n ⊕ Site → Model → ℝ := Sum.elim
    (fun i => installedOptionalMask «D» sf ds i ∘ ((e l).symm : Model → M))
    (fun j => d j ∘ ((e l).symm : Model → M))
  have pull (l : «ι») (g : M → ℝ) (hg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (g ∘ ((e l).symm : Model → M)) (U l) :=
    (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
  have reg (l : «ι») (i : OldLine n ⊕ Site) : ContDiffOn ℝ ∞ (masks l i) (U l) := by
    cases i with
    | inl j => exact pull l _ (installedOptionalMask_smooth «D» sf ds hsf hds j)
    | inr j => exact pull l _ (hd j)
  obtain ⟨Msk,maskPos,maskBill⟩ := uniform_chart_prices J K U hc ho sub masks reg
  obtain ⟨slot,slotPos,slotBound⟩ := uniform_event_values
    (fun j : Ax × PublicMode n => (reference).masterAmplitude*(reference).code j.1 j.2)
  obtain ⟨harm,harmPos,buyH⟩ := elected_incoming_harmonic_coordinatesOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
    seed ord₄ Radius B energySpray 4 J e he ({q}:Set Raw) isCompact_singleton K U hc ho sub chart φ hφ
  obtain ⟨rad,radPos,buyR⟩ := incoming_radial_jet_prices 4 J e he K U hc ho sub chart φ hφ
  have bounds (i : Fin 4) (x : M) : |weight i x|≤1 := (fields.2.1 i x).2
  obtain ⟨rH,hH,hH₁,harmonics⟩ := buyH weight fields.1 bounds
  obtain ⟨rR,hR,hR₁,radial⟩ := buyR weight fields.1 bounds
  let atom (l : «ι») := max ((2:ℝ)^J*Msk l*harm) (slot*Msk l)
  let recv (l : «ι») := (2*slot)*max (Msk l) ((2:ℝ)^J*Msk l*rad)
  have nnA (l : «ι») : 0≤atom l :=
    (mul_nonneg (mul_nonneg (by positivity) (maskPos l).le) harmPos.le).trans (le_max_left _ _)
  have nnV (l : «ι») : 0≤recv l :=
    mul_nonneg (mul_nonneg (by norm_num) slotPos.le) ((maskPos l).le.trans (le_max_left _ _))
  let fee (l : «ι») := 1+max ((2:ℝ)^J*atom l*atom l) (recv l)
  have nnFee (l : «ι») : 0≤max ((2:ℝ)^J*atom l*atom l) (recv l) := (nnV l).trans (le_max_right _ _)
  refine ⟨fee,fun l => add_pos_of_pos_of_nonneg zero_lt_one (nnFee l),
    min rH rR,lt_min hH hR,(min_le_left _ _).trans hH₁,?_⟩
  intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L l p foot T H axes size packet₀ evt
  have sV := ho l
  have sK := sub l
  have hrp : (rp:ℝ)≤1 := below.trans (narrow.trans ((min_le_left _ _).trans hH₁))
  have both : K l⊆U l∩K l := fun y hy => ⟨sK hy,hy⟩
  have harmBill := harmonics base rp (narrow.trans (min_le_left _ _)) below data hw ph cols F st valid carry
    q (mem_singleton _) l (U l) (K l) sV Subset.rfl both
  have radBill := radial base rp (narrow.trans (min_le_right _ _)) below data hw ph cols F st valid carry
    l (U l) (K l) sV Subset.rfl both
  let ref := fun y : Model => (Nrm (foot y)).subtypeₗᵢ
  have weakAtom (i : ↥H.residual) (h : Fin 2) (tag : Bool) :
      JetBudget J rp (U l) (K l) (fundedWeakInvoiceAtom T H ref i h tag) (atom l) := by
    have mf : JetBudget J rp (U l) (K l) (H.residualMask i) (Msk l) := maskBill rp hrp l (.inl i.val)
    let freq := ((TerminalFourierData.harmonicOrder h : ℝ)⁻¹)
    have hf : |freq|≤1 := by fin_cases h <;> norm_num [freq,TerminalFourierData.harmonicOrder]
    have scale {g : Model → Amb} {c : ℝ} (hc : |c|≤1) (hg : JetBudget J rp (U l) (K l) g harm) :
        JetBudget J rp (U l) (K l) (fun y => H.residualMask i y • (c • g y)) (atom l) :=
      (JetBudget.smul sV sK mf ((JetBudget.const_smul sV sK c hg).le
        ((mul_le_mul_of_nonneg_right hc harmPos.le).trans_eq (one_mul _)))).le (le_max_left _ _)
    cases tag with
    | false =>
      exact scale (c := -freq) ((abs_neg _).le.trans hf) ((harmBill i.val (true,h)).1)
    | true => exact scale (c := freq) hf ((harmBill i.val (false,h)).1)
  have masterAtom (i : MasterEntry H) (h : Fin 2) :
      JetBudget J rp (U l) (K l) (masterInvoiceScalar H i h) (atom l) := by
    let c := H.masterAmplitude*H.code i.1 i.2.2.1
    have cut : JetBudget J rp (U l) (K l) (H.cutoff i.2.1) (Msk l) := maskBill rp hrp l (.inr i.2.1.val)
    by_cases hact : h=0
    · have value := JetBudget.const_smul sV sK (-c) cut
      have actual : masterInvoiceScalar H i h=(-c) • H.cutoff i.2.1 := by
        funext y
        simp only [masterInvoiceScalar,hact,if_pos rfl,Pi.smul_apply,smul_eq_mul,c]
        exact mul_comm _ _
      rw [actual]
      apply value.le
      rw [abs_neg]
      exact (mul_le_mul_of_nonneg_right (slotBound (i.1.val,i.2.2.1.val)) (maskPos l).le).trans (le_max_right _ _)
    · have actual : masterInvoiceScalar H i h=(fun _ => 0) := by funext y; simp [masterInvoiceScalar,hact]
      rw [actual]
      exact (scalar_zero_jet J rp (U l) (K l)).le (nnA l)
  have recvAtom (i : MasterEntry H) :
      JetBudget J rp (U l) (K l)
        (fun y => (-2*H.masterAmplitude*H.code i.1 i.2.2.1)*(H.cutoff i.2.1 y*size i.1 y)) (recv l) := by
    have owner : initialReceiver i.2.1.val=i.1.val := (Finset.mem_filter.mp i.2.1.property).2
    have cut : JetBudget J rp (U l) (K l) (H.cutoff i.2.1) (Msk l) := maskBill rp hrp l (.inr i.2.1.val)
    have together : (fun y => H.cutoff i.2.1 y * size i.1 y)=
        fun y => H.cutoff i.2.1 y*(if initialReceiver i.2.1.val=Fin.last «D».beforePulse then (p (foot y)).val else 1) := by
      funext y
      change d i.2.1.val (foot y)*jetHistoryStrength «D» σ strength (fun x => (p x).val) i.1.val (foot y)=_
      have eqn := jet_cutoff_times_strength «D» d σ marked strength (fun x => (p x).val) i.2.1.val (foot y)
      exact (congrArg (fun a : Ax => d i.2.1.val (foot y) *
        jetHistoryStrength «D» σ strength (fun x => (p x).val) a (foot y)) owner.symm).trans eqn
    have pair : JetBudget J rp (U l) (K l) (fun y => H.cutoff i.2.1 y*size i.1 y)
        (max (Msk l) ((2:ℝ)^J*Msk l*rad)) := by
      rw [together]
      by_cases last : initialReceiver i.2.1.val=Fin.last «D».beforePulse
      · simpa only [if_pos last,smul_eq_mul] using (JetBudget.smul sV sK cut radBill).le (le_max_right _ _)
      · simpa only [if_neg last,mul_one] using cut.le (le_max_left _ _)
    have value := JetBudget.const_smul sV sK (-2*H.masterAmplitude*H.code i.1 i.2.2.1) pair
    apply value.le
    have codeFee : |-(2:ℝ)*H.masterAmplitude*H.code i.1 i.2.2.1|≤2*slot := by
      rw [mul_assoc,abs_mul,show |-(2:ℝ)|=2 by norm_num]
      exact mul_le_mul_of_nonneg_left (slotBound (i.1.val,i.2.2.1.val)) (by norm_num)
    exact mul_le_mul_of_nonneg_right codeFee ((maskPos l).le.trans (le_max_left _ _))
  have all := carried_invoice_event_jets T H (fun y => L (foot y)) ref size sV sK
    (atom l) (recv l) (nnA l) (nnV l) weakAtom masterAtom recvAtom evt
  exact all.le (le_add_of_nonneg_left zero_le_one)

end EnergyJets

#print axioms elected_event_jet_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
