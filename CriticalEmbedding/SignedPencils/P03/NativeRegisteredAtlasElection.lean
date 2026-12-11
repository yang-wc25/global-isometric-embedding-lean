import CriticalEmbedding.SignedPencils.P03.RegisteredNativeMeasurementChart
import CriticalEmbedding.SignedPencils.P03.NativeFiniteTerminalAtlas

/-! # The original registered rotation on the finite native held atlas

Each compact chart carries the true complete native held map and its own
reference frame. The native coupling is fixed first. At every sufficiently
small installation scale the single original raw rotation works on every
chart, including charts meeting the boundary of the closed pulse interval.
-/

noncomputable section

set_option quotPrecheck false

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open Filter CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory InnerProductSpace


section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable («D» : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin («D».beforePulse+1))

variable (lo hi ε : ℝ)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi

/-- The full native table expressed on a single coordinate chart. It is
extended outside the material chart source to give a total reference
operator for compression. Its values on the compact core are canonical. -/
def nativeAtlasHeld (T : Atlas) (i : T.ids) (a : Marks) :
    RawStress →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ) :=
  if h : (T.decode i a).1∈(extChartAt I (T.center i : M)).source then
    nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε (T.decode i a)
      (materialChartBasis b h) (nativeMeasuredSlotOrder «D»)
  else 0

local notation:max "Rows" t:arg T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi t T i

theorem nativeAtlasHeld_on_core (T : Atlas) (i : T.ids) (a : Marks) (ha : a∈T.K i) :
    Rows ε T i a = nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε (T.decode i a)
      (materialChartBasis b (T.K_point i a ha).1) (nativeMeasuredSlotOrder «D») := by
  simp only [nativeAtlasHeld,dif_pos (T.K_point i a ha).1]

variable (sf : OldLine n → M → ℝ) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ t, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d t))

include hraw hd in
/-- The same native atlas carries a smooth frame of each decoded full
kernel in its physically elected chart basis. -/
theorem native_window_registered_reference_atlas (hw : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ η > (0 : ℝ), ∀ ε∈Ioc 0 η, ∃ T : Atlas, ∃ J : T.ids → Marks → Slots →L[ℝ] RawStress,
      (∀ i, ContDiffOn ℝ ∞ (J i) (T.U i)) ∧
      ∀ i a, a∈T.K i →
        let B := nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i a
        (J i a).range=B.ker ∧ Function.Injective (J i a) ∧ Function.Surjective B := by
  obtain ⟨η,hη,hall⟩ := native_window_finite_measured_held_atlas «D» raw z b m ρ sf θ d ds δ C code
    metric lo hi hraw hd hw
  refine ⟨η,hη,?_⟩
  intro ε hε
  obtain ⟨T,J,hJ,hrows⟩ := hall ε hε
  refine ⟨T,J,hJ,?_⟩
  intro i y hy
  have hf := native_finite_frame_on_core «D» raw z m ρ θ d ds b δ C code ε T J hrows i y hy
  dsimp only
  rw [nativeAtlasHeld_on_core «D» raw z b m ρ θ d ds δ C code lo hi ε T i y hy]
  exact hf

variable {«ι» EY HY Y : Type*} [Fintype «ι»] {N : ℕ}
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    {Reg Lab Donor Copy S F V : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {q₁ m₁ s₁ v₁ d₁ p₁ b₁ e₁ J₁ l : ℕ}

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable (f : M → Eu N) («π» : Y → M) (R χ : «ι» → Y → ℝ) (A : «ι» → Y → (Eu 4 →L[ℝ] Eu N))
    (hnA : ∀ y i x, A i y x∈normalSpace (I := I) f («π» y))
    (hΩ : ∀ q y i x, referenceNormalSprayGlobalFamily (I := I) f «π» R χ A q y i x∈normalSpace (I := I) f («π» y))

local notation "Physical" b0:arg B:arg => RegisteredNativeMeasurementChart Reg Lab Donor Copy S F V Marks
  n q₁ m₁ s₁ v₁ d₁ p₁ b₁ e₁ b0 B f «π» R χ A hnA hΩ

/-- One closed-ball rotation on every chart and every physical mark
of an already chosen atlas, for a family of actual registered
measurements of the original fixed-energy spray. -/
def nativeFiniteRegisteredRotation (T : Atlas) (J₁ l : ℕ) : Prop :=
      ∀ (b₀ : T.ids → Basis (Fin n) ℝ (Eu n)) (P : (i : T.ids) → Physical (b₀ i) (Rows ε T i)),
      (∀ i, (P i).K=T.K i) →
      ∃ γ > (0 : ℝ), ∀ t : ℝ, 0<t → t<γ →
      ∀ᵐ u : RealChartSpace (finrank ℝ («ι» → (Eu 4 →L[ℝ] Eu N))), u∈Metric.closedBall (0 : RealChartSpace (finrank ℝ («ι» → (Eu 4 →L[ℝ] Eu N)))) γ →
        let good := fun (i : T.ids) (y : Marks) (hy : y∈T.K i) =>
          (P i).groupsWithHeld J₁ l t u y (nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε (T.decode i y)
            (materialChartBasis b (T.K_point i y hy).1) (nativeMeasuredSlotOrder «D»))
        (∀ i y (hy : y∈T.K i), good i y hy) ∧
        ∀ a : PaidMark n M lo hi, ∃ (i : T.ids) (y : Marks) (hy : y∈T.K i), T.decode i y=a ∧ good i y hy

/-- A given compact reference frame atlas for the actual native table
can be used by the original rotation directly. The atlas may already
carry additional local geometric coordinates. -/
theorem native_registered_rotation_of_reference_frame
    (T : Atlas) (J : T.ids → Marks → Slots →L[ℝ] RawStress)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (J i) (T.U i))
    (hframe : ∀ i a, a∈T.K i → (J i a).range=(Rows ε T i a).ker ∧
      Function.Injective (J i a) ∧ Function.Surjective (Rows ε T i a))
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J₁ : ℝ)≤c*Real.sqrt (n : ℝ))
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hπ : ContMDiff IY I ∞ «π») (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,(Eu 4 →L[ℝ] Eu N)) ∞ (A i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (hb : 1≤b₁) (hV : finrank ℝ V=n-1) (hl : l≤n/20) :
    nativeFiniteRegisteredRotation (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy)
        (S := S) (F := F) (V := V) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
        (b₁ := b₁) (e₁ := e₁) «D» raw z b m ρ θ d ds δ C code lo hi ε f «π» R χ A hnA hΩ T J₁ l := by
  classical
  intro b₀ P hK
  have hKU (i : T.ids) : (P i).K⊆T.U i := (hK i).symm ▸ T.K_subset_U i
  have hk (i : T.ids) (y : Marks) (hy : y∈(P i).K) :
      (J i y).range=(Rows ε T i y).ker ∧ Function.Injective (J i y) := by
    obtain ⟨he,hin,_⟩ := hframe i y ((hK i) ▸ hy)
    exact ⟨he,hin⟩
  let charts := fun i : T.ids => (P i).energyChart (T.U i) (T.openU i) (hKU i) (J i) (hsm i) (hk i)
  have hcover (a : PaidMark n M lo hi) (_ : a∈(univ : Set (PaidMark n M lo hi))) :
      ∃ (i : T.ids) (x : Marks), x∈(charts i).K ∧ T.decode i x=a := by
    obtain ⟨i,x,hx,he⟩ := T.cover a
    exact ⟨i,x,show x ∈ (P i).K from (hK i).symm ▸ hx,he⟩
  have hslots : finrank ℝ Slots=n+(n-1) := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨γ,hγ,he⟩ := original_energy_material_atlas_ae (fun _ : T.ids => Marks) charts
    c hc hn hJ hf hinj hπ hR hRs hχ hA henergy hb hslots hV hl T.decode univ hcover
  refine ⟨γ,hγ,?_⟩
  intro t ht htγ
  filter_upwards [he t ht htγ] with u hu
  intro hball good
  have allcore (i : T.ids) (y : Marks) (hy : y∈T.K i) : good i y hy := by
    have hy' : y∈(P i).K := (hK i).symm ▸ hy
    have hg := (hu hball).1 i y hy'
    exact fun hpr hB => (P i).energyChart_groups (T.U i) (T.openU i) (hKU i) (J i) (hsm i) (hk i)
      J₁ l t u y hy' hg hpr (hB.trans (nativeAtlasHeld_on_core «D» raw z b m ρ θ d ds δ C code lo hi ε T i y hy).symm)
  refine ⟨allcore,?_⟩
  intro a
  obtain ⟨i,y,hy,ha⟩ := T.cover a
  exact ⟨i,y,hy,ha,allcore i y hy⟩

include hraw hd in
/-- Fix one native measuring coupling, then the installation scale. The
same almost-everywhere raw rotation gives the registered conclusion at
each original material mark at which the carried table agrees with its
actual native measurements. -/
theorem native_window_registered_energy_atlas_ae
    (hw : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code)
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J₁ : ℝ)≤c*Real.sqrt (n : ℝ))
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hπ : ContMDiff IY I ∞ «π») (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,(Eu 4 →L[ℝ] Eu N)) ∞ (A i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (hb : 1≤b₁) (hV : finrank ℝ V=n-1) (hl : l≤n/20) :
    ∃ η > (0 : ℝ), ∀ ε∈Ioc 0 η, ∃ T : Atlas,
      nativeFiniteRegisteredRotation (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy)
        (S := S) (F := F) (V := V) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
        (b₁ := b₁) (e₁ := e₁) «D» raw z b m ρ θ d ds δ C code lo hi ε f «π» R χ A hnA hΩ T J₁ l := by
  classical
  obtain ⟨η,hη,hs⟩ := native_window_registered_reference_atlas «D» raw z b m ρ θ d ds δ C code lo hi sf metric hraw hd hw
  refine ⟨η,hη,?_⟩
  intro ε hε
  obtain ⟨T,J,hsm,hframe⟩ := hs ε hε
  exact ⟨T,native_registered_rotation_of_reference_frame «D» raw z b m ρ θ d ds δ C code lo hi ε
    f «π» R χ A hnA hΩ T J hsm hframe c hc hn hJ hf hinj hπ hR hRs hχ hA henergy hb hV hl⟩

include hraw in
/-- The original basic-rank window pays the label, sign and score
conditions on the very cores used for the registered rotation. Both
scale restrictions are enforced before any raw rotation is elected. -/
theorem native_basic_window_registered_rotation
    (hn₀ : 6400*(2048+1)≤n) (sw : Fin 2 → M → ℝ)
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (η₀ : ℝ)
    (hsite : InstalledRewrittenSites (I := I) pos «D».name raw v ρ sf θ sw K O d ds η₀)
    (hw : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code)
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J₁ : ℝ)≤c*Real.sqrt (n : ℝ))
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hπ : ContMDiff IY I ∞ «π») (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,(Eu 4 →L[ℝ] Eu N)) ∞ (A i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (hb : 1≤b₁) (hV : finrank ℝ V=n-1) (hl : l≤n/20) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ T : Atlas, (∀ (i : T.ids) y (hy : y∈T.K i) primal,
        nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i y hy primal) ∧
      nativeFiniteRegisteredRotation (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy)
        (S := S) (F := F) (V := V) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
        (b₁ := b₁) (e₁ := e₁) «D» raw z b m ρ θ d ds δ C code lo hi ε f «π» R χ A hnA hΩ T J₁ l := by
  obtain ⟨r,κ,hr,hκ,hterms⟩ := native_every_finite_terminal_atlas «D» raw z m ρ sf θ sw d ds
    b metric δ C code hn₀ hraw v K O η₀ hsite hw
  have hex := nativeExact_of_basic_window «D» raw z m ρ sf θ d ds b metric δ C code hw
  obtain ⟨a,ha,hrot⟩ := native_window_registered_energy_atlas_ae
    (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (S := S) (F := F)
    (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁) (e₁ := e₁)
    («D» := «D») (raw := raw) (z := z) (b := b) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
    (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (sf := sf) (metric := metric)
    (hraw := hraw) (hd := hsite.layout.donor_smooth) (f := f) («π» := «π») (R := R) (χ := χ) (A := A)
    (hnA := hnA) (hΩ := hΩ) hex c hc hn hJ hf hinj hπ hR hRs hχ hA henergy hb hV hl
  refine ⟨min a r,κ,lt_min ha hr,hκ,?_⟩
  intro ε hε
  have hεa : ε∈Ioc 0 a := ⟨hε.1,hε.2.trans (min_le_left a r)⟩
  have hεr : ε∈Ioc 0 r := ⟨hε.1,hε.2.trans (min_le_right a r)⟩
  obtain ⟨T,hT⟩ := hrot ε hεa
  exact ⟨(hterms ε hεr).1,T,(hterms ε hεr).2 T,hT⟩

end Actual
end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_basic_window_registered_rotation
#print axioms CriticalEmbedding.SignedPencils.P03.native_window_registered_reference_atlas
#print axioms CriticalEmbedding.SignedPencils.P03.native_window_registered_energy_atlas_ae
