import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial
import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily
import GlobalEmbedding.Paper.FinitePositiveSpanStability

/-!
# Original mean selection on a buffered kernel graph

The material domain is restricted without changing its metric, row,
frame, forcing or physical map. The broad graph is selected first. A
smaller center domain then has closure inside the same graph. Thus the
cutoff used to extend the selected intensity is bought before the future
target and all observation orders.

The positive spanning neighborhood is produced from the genuine finite
columns at one center. The graph coordinates are arbitrary continuous
linear coordinates, and the original named intensity is unchanged.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical NNReal

namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing

section SignedWindow

variable {Z V «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype «ι»] [Nonempty «ι»]

/-- Strict positive spanning of the actual columns persists on one
open neighborhood. The choice involves no differentiation order. -/
theorem exists_nativeMean_signed_window (O : Set Z) (op : IsOpen O)
    (v : Z → «ι» → V) (smooth : ∀ i,ContDiffOn ℝ ∞ (fun z ↦ v z i) O)
    (o : Z) (here : o∈O)
    (signed : ∀ x : V,x≠0 → ∃ i,0 < inner ℝ (v o i) x) :
    ∃ W : Set Z,IsOpen W ∧ o∈W ∧ W⊆O ∧
      ∃ r>0,(∀ z∈W,∀ x : V,‖x‖=1 → ∃ i,r ≤ inner ℝ (v z i) x) ∧
        (∀ z∈W,closedBall (0:V) r⊆convexHull ℝ (range (v z))) ∧
        ∀ z∈W,∀ x : V,x≠0 → ∃ i,0 < inner ℝ (v z i) x := by
  classical
  have sign : ∀ x : V,x≠0 → ∃ i,0 < inner ℝ x (v o i) := by
    intro x hx
    obtain ⟨i,hi⟩ := signed x hx
    exact ⟨i, by rw [real_inner_comm]; exact hi⟩
  obtain ⟨ε,r,hε,hr,stable⟩ := finite_positive_span_stable (v o) sign
  let W := O ∩ (fun z ↦ v z-v o) ⁻¹' ball (0 : «ι» → V) ε
  have reg : ContDiffOn ℝ ∞ v O := contDiffOn_pi.mpr smooth
  have openW : IsOpen W :=
    (reg.sub contDiffOn_const).continuousOn.isOpen_inter_preimage op isOpen_ball
  have inside (z : Z) (hz : z∈W) : ∀ i,‖v z i-v o i‖≤ε := by
    intro i
    have located : v z - v o ∈ ball (0 : «ι» → V) ε := hz.2
    have h : ‖v z-v o‖<ε := by simpa only [mem_ball,dist_zero_right] using located
    exact (norm_le_pi_norm (v z-v o) i).trans h.le
  have margin (z : Z) (hz : z∈W) :
      ∀ x : V,‖x‖=1 → ∃ i,r ≤ inner ℝ (v z i) x := by
    intro x hx
    obtain ⟨i,hi⟩ := (stable (v z) (inside z hz)).1 x hx
    exact ⟨i, by rw [real_inner_comm]; exact hi⟩
  refine ⟨W,openW,⟨here,by simpa [W] using hε⟩,inter_subset_left,r,hr,margin,
    fun z hz ↦ (stable (v z) (inside z hz)).2,?_⟩
  intro z hz x hx
  have positive : 0<‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have unit : ‖y‖=1 := by
    simp [y,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),positive.ne']
  obtain ⟨i,hi⟩ := margin z hz y unit
  have price : 0<‖x‖⁻¹ * inner ℝ (v z i) x := by
    simpa only [y,real_inner_smul_right] using hr.trans_le hi
  exact ⟨i, (mul_pos_iff_of_pos_left (inv_pos.mpr positive)).mp price⟩

/-- A compact common center ball lies in the same signed neighborhood.
Neither its radius nor the graph depends on a later finite jet order. -/
theorem exists_nativeMean_signed_ball [FiniteDimensional ℝ Z]
    (O : Set Z) (op : IsOpen O) (v : Z → «ι» → V)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (fun z ↦ v z i) O) (o : Z) (here : o∈O)
    (signed : ∀ x : V,x≠0 → ∃ i,0 < inner ℝ (v o i) x) :
    ∃ ε>0,∃ W : Set Z,IsOpen W ∧ closedBall o ε⊆W ∧ W⊆O ∧
      ∀ z∈W,∀ x : V,x≠0 → ∃ i,0 < inner ℝ (v z i) x := by
  obtain ⟨W,opened,center,sub,r,hr,margin,spanBall,sign⟩ :=
    exists_nativeMean_signed_window O op v smooth o here signed
  obtain ⟨ε,hε,ballIn⟩ := Metric.isOpen_iff.mp opened o center
  refine ⟨ε/2,half_pos hε,W,opened,?_,sub,sign⟩
  intro z hz
  apply ballIn
  exact (mem_closedBall.mp hz).trans_lt (by linarith)

end SignedWindow

section DomainRestriction

variable {n k : ℕ} {M S : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Cov" => StrongDual ℝ S
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}

namespace NormalMeanChart

/-- Restrict the center domain while retaining every original physical
operator, the compact forcing support and the same immersion. -/
def restrictDomain («D» : NormalMeanChart S k F e σ) (U : Set X) (op : IsOpen U)
    (sub : U⊆«D».domain) (buffer : «D».support⊆U) : NormalMeanChart S k F e σ where
  domain := U
  openDomain := op
  inside := fun _ hz ↦ «D».inside (sub hz)
  support := «D».support
  compact := «D».compact
  buffered := buffer
  stress := «D».stress
  metric := «D».metric
  row := «D».row
  frame := «D».frame
  forcing := «D».forcing
  metricSmooth := «D».metricSmooth.mono sub
  rowSmooth := «D».rowSmooth.mono sub
  frameSmooth := «D».frameSmooth.mono sub
  forcingSmooth := «D».forcingSmooth.mono sub
  positive := fun z hz ↦ «D».positive z (sub hz)
  onto := fun z hz ↦ «D».onto z (sub hz)
  vanishes := fun z hz ↦ «D».vanishes z (sub hz)
  normal := fun z hz ↦ «D».normal z (sub hz)
  shape := fun z hz ↦ «D».shape z (sub hz)

variable («D» : NormalMeanChart S k F e σ) (U : Set (E n)) (op : IsOpen U)
  (sub : U⊆«D».domain) (buffer : «D».support⊆U)

theorem restrictDomain_position : («D».restrictDomain U op sub buffer).position=«D».position := rfl

theorem restrictDomain_kernelPart : («D».restrictDomain U op sub buffer).kernelPart=«D».kernelPart := rfl

end NormalMeanChart
end DomainRestriction

section MenuRestriction

variable {n k : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Cov" => StrongDual ℝ S
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}

namespace NormalMeanChart

variable («D» : NormalMeanChart S k F e σ) (U : Set (E n)) (op : IsOpen U)
  (sub : U⊆«D».domain) (buffer : «D».support⊆U)

theorem restrictDomain_projectMean (z : X) (hz : z∈U) (H : Cov) :
    («D».restrictDomain U op sub buffer).projectMean z hz H = «D».projectMean z (sub hz) H := rfl

theorem restrictDomain_primaryIntegrand (z : X) (m : MeanAngularMark n) :
    («D».restrictDomain U op sub buffer).primaryIntegrand z m=«D».primaryIntegrand z m := rfl

end NormalMeanChart

variable {«D» : NormalMeanChart S k F e σ} {U : Set (E n)} {op : IsOpen U}
  {sub : U⊆«D».domain} {buffer : «D».support⊆U}
variable {Θ : Type*} [MeasurableSpace Θ]

/-- The named original law and mark are unchanged by restricting the
center domain. In particular all full covector columns are unchanged. -/
def PhysicalMeanMenu.restrictDomain {z : X} (hz : z∈U)
    (P : PhysicalMeanMenu «D» z (sub hz) Θ) :
    PhysicalMeanMenu («D».restrictDomain U op sub buffer) z hz Θ where
  count := P.count
  count_pos := P.count_pos
  dim := P.dim
  coordinates := P.coordinates
  law := P.law
  mark := P.mark
  integrable := P.integrable

theorem PhysicalMeanMenu.restrictDomain_column {z : X} (hz : z∈U)
    (P : PhysicalMeanMenu «D» z (sub hz) Θ) (j : Fin P.count) :
    (P.restrictDomain (sub:=sub) (op:=op) (buffer:=buffer) hz).column j=P.column j := rfl

theorem PhysicalMeanMenu.restrictDomain_intensity {z : X} (hz : z∈U)
    (P : PhysicalMeanMenu «D» z (sub hz) Θ) (base mask : ℝ) (H : Cov) (j : Fin P.count) :
    (P.restrictDomain (sub:=sub) (op:=op) (buffer:=buffer) hz).intensity base mask H j=
      P.intensity base mask H j := rfl

def PhysicalMeanCover.restrictDomain {z : X} (hz : z∈U)
    (A : PhysicalMeanCover «D» z (sub hz) Θ) :
    PhysicalMeanCover («D».restrictDomain U op sub buffer) z hz Θ where
  count := A.count
  menu j := (A.menu j).restrictDomain (sub:=sub) (op:=op) (buffer:=buffer) hz
  signed := A.signed
  mask := A.mask
  guard := A.guard
  partition := A.partition

theorem PhysicalMeanCover.restrictDomain_selected {z : X} (hz : z∈U)
    (A : PhysicalMeanCover «D» z (sub hz) Θ) (q : ℕ) (C : ℝ) (H : Cov)
    (b : Fin A.count) (j : Fin (A.menu b).count) :
    (A.restrictDomain (sub:=sub) (op:=op) (buffer:=buffer) hz).selected q C H b j=A.selected q C H b j := rfl

end MenuRestriction

section GenuineGraphSelection

variable {n k : ℕ} {M P I L : Type*} {S : Type}
  [Fintype I] [Fintype L] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) I n M

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) I n M} {i : I} {σ : ℝ} {F : M → (E (criticalDim n))} {Kθ : Set P}
  («D» : NormalMeanChart S k F (site.chart i) σ)
  (U : Set (E n)) (opU : IsOpen U) (subU : U⊆«D».domain) (supportU : «D».support⊆U)
local notation "D₀" => «D».restrictDomain U opU subU supportU
variable {A : (z : («D».restrictDomain U opU subU supportU).domain) → PhysicalMeanCover («D».restrictDomain U opU subU supportU) z.1 z.2 Kθ}
  (G : SpatialGaussianFamily A L)

/-- Construct the actual selected-label regularity data from original
full covector columns on the broad graph. The arbitrary menu coordinates
are compared pointwise by their genuine linear change of coordinates. -/
theorem exists_selectedLabelGeometry_of_native_graph (a : L)
    {base : X} (c : KernelAtlasChart «D».row («D».row base).ker base)
    {dim count : ℕ} (coordinates : («D».row base).ker ≃L[ℝ] E dim)
    (positiveCount : 0<count) (label : Fin count)
    (O : Set X) (opO : IsOpen O) (closedU : IsCompact (closure U))
    (buffered : closure U⊆O) (inD : O⊆«D».domain) (inC : O⊆c.domain)
    (column : X → Fin count → Cov)
    (smoothColumn : ∀ j,ContDiffOn ℝ ∞ (fun x ↦ column x j) O)
    (signed : ∀ x∈O,∀ v : E dim,v≠0 → ∃ j,
      0 < inner ℝ (nativeMeanGraphRead «D» c coordinates x (column x j)) v)
    (enumeration : ∀ z : (D₀).domain,Fin count≃Fin (G.namedMeanMenu a z).count)
    (named : ∀ z : (D₀).domain,enumeration z label=(G.labels z a).2)
    (sameColumn : ∀ z : (D₀).domain,∀ j,column z.1 j=(G.namedMeanMenu a z).column (enumeration z j))
    (mask guard : X → ℝ) (smoothMask : ContDiffOn ℝ ∞ mask O) (smoothGuard : ContDiffOn ℝ ∞ guard O)
    (sameMask : ∀ z : (D₀).domain,mask z.1=(A z).mask (G.labels z a).1)
    (sameGuard : ∀ z : (D₀).domain,guard z.1=(A z).guard (G.labels z a).1) :
    Nonempty (G.SelectedLabelGeometry a) := by
  classical
  let uIn : U⊆O := fun z hz ↦ buffered (subset_closure hz)
  obtain ⟨cut⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer (closure U) O closedU opO buffered
  let frame (z : (D₀).domain) : ((D₀).row z.1).ker≃L[ℝ] E dim :=
    (c.fiberEquiv z.1 (inC (uIn z.2))).symm.trans coordinates
  let recoordinate (z : (D₀).domain) : E (G.namedMeanMenu a z).dim≃L[ℝ] E dim :=
    (G.namedMeanMenu a z).coordinates.symm.trans (frame z)
  have read (z : (D₀).domain) (H : Cov) : nativeMeanGraphRead «D» c coordinates z.1 H=
      recoordinate z ((G.namedMeanMenu a z).coordinates ((D₀).projectMean z.1 z.2 H)) := by
    rw [nativeMeanGraphRead_same «D» c coordinates z.1 (subU z.2) (inC (uIn z.2))]
    change _=frame z ((G.namedMeanMenu a z).coordinates.symm
      ((G.namedMeanMenu a z).coordinates ((D₀).projectMean z.1 z.2 H)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  refine ⟨{
    dim := dim
    count := count
    count_pos := positiveCount
    label := label
    domain := O
    openDomain := opO
    contains := uIn
    columns := fun x j ↦ nativeMeanGraphRead «D» c coordinates x (column x j)
    read := nativeMeanGraphRead «D» c coordinates
    mask := mask
    guard := guard
    smoothColumns := fun j ↦ nativeMeanGraphColumn_smooth «D» c coordinates O id contDiffOn_id
      inD (fun x ↦ column x j) (smoothColumn j)
    smoothRead := (nativeMeanGraphRead_smooth «D» c coordinates).mono inD
    smoothMask := smoothMask
    smoothGuard := smoothGuard
    signed := signed
    enumeration := enumeration
    coordinates := recoordinate
    named := named
    sameColumns := ?_
    sameRead := read
    sameMask := sameMask
    sameGuard := sameGuard
    cutoff := cut.cutoff
    smoothCutoff := cut.smooth
    supportCutoff := cut.supported
    plateau := fun x hx ↦ cut.plateau (cut.includes (subset_closure hx)) }⟩
  intro z j
  rw [sameColumn z j]
  exact read z ((G.namedMeanMenu a z).column (enumeration z j))

end GenuineGraphSelection

section NativeSelectionPrices

set_option synthInstance.maxHeartbeats 100000

private abbrev selectionResponseSemi (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] :
    SeminormedAddCommGroup (StrongDual ℝ S →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := StrongDual ℝ S) (F := ℝ)

private abbrev selectionResponseNorm (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (StrongDual ℝ S →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := StrongDual ℝ S) (F := ℝ)

attribute [local instance 2400] selectionResponseSemi selectionResponseNorm

variable {n k : ℕ} {M P I L : Type*} {S : Type}
  [Fintype I] [Fintype L] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) I n M
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) I n M} {i : I} {σ : ℝ} {F : M → (E (criticalDim n))} {Kθ : Set P}
  {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A L} {a : L}

namespace SpatialGaussianFamily.SelectedLabelGeometry

variable (B : G.SelectedLabelGeometry a)

def nativeWeight (x : X) : ℝ :=
  Real.exp (inner ℝ (B.columns x B.label) (matrixExponentialMomentInverse (B.columns x) 0))

theorem nativeWeight_positive (x : X) : 0<B.nativeWeight x := Real.exp_pos _

theorem nativeWeight_smooth : ContDiffOn ℝ ∞ B.nativeWeight B.domain := by
  letI : Nonempty (Fin B.count) := ⟨B.label⟩
  have root := matrixExponentialMomentInverse_contDiffOn B.domain B.openDomain B.columns
    (fun _ ↦ (0:E B.dim)) B.smoothColumns contDiffOn_const B.signed
  exact ((B.smoothColumns B.label).inner ℝ root).exp

/-- A common positive weight floor and an actual response operator
price are selected before the future forcing or the broad intensity. -/
theorem exists_compact_native_reserve (K : Set X) (compact : IsCompact K) (inside : K⊆B.domain) :
    ∃ w>0,∃ R≥0,∀ z∈K,w≤B.nativeWeight z ∧ ‖B.response z‖≤R := by
  obtain ⟨w,hw,weight⟩ := compact.exists_forall_le'
    (B.nativeWeight_smooth.continuousOn.mono inside) (a:=0)
    (fun z _ ↦ B.nativeWeight_positive z)
  obtain ⟨R,response⟩ := compact.exists_bound_of_continuousOn
    (B.response_smooth.continuousOn.mono inside)
  exact ⟨w,hw,max 0 R,le_max_left _ _,fun z hz ↦
    ⟨weight z hz,(response z hz).trans (le_max_right _ _)⟩⟩

/-- The broad positive coefficient is chosen from the actual column
floor and actual Gram response. All later targets in the prescribed
norm ball use this same choice. -/
theorem exists_native_positive_intensity (K : Set X) (compact : IsCompact K) (inside : K⊆B.domain) :
    ∃ C₀>0,∀ (bound C : ℝ),0≤bound → C₀*(1+bound)≤C →
      ∀ (z : «D».domain),z.1∈K → B.guard z.1=1 → ∀ H : Cov,‖H‖≤bound →
        0<(A z).selected 0 C H (G.labels z a).1 (G.labels z a).2 := by
  obtain ⟨w,hw,R,hR,paid⟩ := B.exists_compact_native_reserve K compact inside
  let C₀ := (1+R)/w
  have positive : 0<C₀ := div_pos (by linarith) hw
  refine ⟨C₀,positive,?_⟩
  intro bound C hb hC z hz plateau H hH
  have hCpos : 0<C := (mul_pos positive (by linarith : 0<1+bound)).trans_le hC
  have price := (B.response z.1).le_opNorm H
  have absPrice : |B.response z.1 H|≤R*bound := by
    rw [← Real.norm_eq_abs]
    exact price.trans (mul_le_mul (paid z.1 hz).2 hH (norm_nonneg _) hR)
  have base : R*bound<C*w := by
    have fee := mul_le_mul_of_nonneg_right hC hw.le
    have identity : C₀*(1+bound)*w=(1+R)*(1+bound) := by
      dsimp only [C₀]
      field_simp [hw.ne']
    rw [identity] at fee
    nlinarith
  have enough : R*bound<C*B.nativeWeight z.1 :=
    base.trans_le (mul_le_mul_of_nonneg_left (paid z.1 hz).1 hCpos.le)
  have offset : B.offset z.1=B.nativeWeight z.1 := by
    change B.guard z.1^2*B.nativeWeight z.1=B.nativeWeight z.1
    rw [plateau,one_pow,one_mul]
  rw [B.selected_same]
  simp only [ite_true,offset]
  have lower := neg_abs_le (B.response z.1 H)
  linarith

/-- Finite derivative prices come from the actual offset and response
on the compact graph. Their choice is before every small observation
width and every future forcing tensor. -/
theorem exists_compact_native_selection_prices (K : Set X) (compact : IsCompact K)
    (inside : K⊆B.domain) (N : ℕ) :
    ∃ C₀ Cᵤ : ℝ,0≤C₀ ∧ 0≤Cᵤ ∧ ∀ v : {r : ℝ // 0<r},(v:ℝ)≤1 →
      ForcingJet N v B.domain K B.offset C₀ ∧
      ForcingJet N v B.domain K B.response Cᵤ := by
  obtain ⟨C₀,hC₀,offset⟩ := exists_compact_coefficient_jet_price (fun _ : Unit ↦ K)
    (fun _ ↦ compact) (fun _ ↦ B.offset)
    (fun _ z hz ↦ B.offset_smooth.contDiffAt (B.openDomain.mem_nhds (inside hz))) 0 N
  obtain ⟨Cᵤ,hCᵤ,response⟩ := exists_compact_coefficient_jet_price (fun _ : Unit ↦ K)
    (fun _ ↦ compact) (fun _ ↦ B.response)
    (fun _ z hz ↦ B.response_smooth.contDiffAt (B.openDomain.mem_nhds (inside hz))) 0 N
  refine ⟨C₀,Cᵤ,hC₀,hCᵤ,?_⟩
  intro v hv
  constructor
  · refine ⟨B.offset_smooth,B.offset_smooth.of_le (by simp),hC₀,?_⟩
    intro j hj z hz
    have raw : ‖iteratedFDeriv ℝ j B.offset z‖≤C₀ := by
      simpa only [Nat.add_zero] using offset () j hj z hz
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ v.property.le hv)).trans raw
  · refine ⟨B.response_smooth,B.response_smooth.of_le (by simp),hCᵤ,?_⟩
    intro j hj z hz
    have raw : ‖iteratedFDeriv ℝ j B.response z‖≤Cᵤ := by
      simpa only [Nat.add_zero] using response () j hj z hz
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ v.property.le hv)).trans raw

/-- The positive reserve precedes all finite derivative orders. Only
the finite prices depend on the requested order; the same named columns,
kernel graph and positive intensity remain fixed. -/
theorem exists_native_selection_control (K : Set X) (compact : IsCompact K)
    (inside : K⊆B.domain) :
    ∃ C>0,
      (∀ (bound amplitude : ℝ),0≤bound → C*(1+bound)≤amplitude →
        ∀ (z : «D».domain),z.1∈K → B.guard z.1=1 → ∀ H : Cov,‖H‖≤bound →
          0<(A z).selected 0 amplitude H (G.labels z a).1 (G.labels z a).2) ∧
      ∀ N : ℕ,∃ C₀ Cᵤ : ℝ,0≤C₀ ∧ 0≤Cᵤ ∧
        ∀ v : {r : ℝ // 0<r},(v:ℝ)≤1 →
          ForcingJet N v B.domain K B.offset C₀ ∧
          ForcingJet N v B.domain K B.response Cᵤ := by
  obtain ⟨C,hC,positive⟩ := B.exists_native_positive_intensity K compact inside
  exact ⟨C,hC,positive,fun N ↦ B.exists_compact_native_selection_prices K compact inside N⟩

end SpatialGaussianFamily.SelectedLabelGeometry
end NativeSelectionPrices

section OffsetProjection

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n

private theorem offset_dilation_norm (g : X → V) (Ω : Set X)
    (op : IsOpen Ω) (reg : ContDiffOn ℝ ∞ g Ω) (c Y : X) (d : ℝ)
    (hd : 0 < d) (hit : c + d • Y ∈ Ω) (q : ℕ) :
    ‖iteratedFDeriv ℝ q (fun y ↦ g (c + d • y)) Y‖ =
      d^q * ‖iteratedFDeriv ℝ q g (c + d • Y)‖ := by
  let x := c + d • Y
  obtain ⟨χ,B,hχ,_,supp,_,openB,body,one⟩ :=
    Smoothing.exists_buffer_cutoff (inner := ({x} : Set X)) isCompact_singleton op
      (Set.singleton_subset_iff.mpr hit)
  let f := fun p ↦ χ p • g p
  have sm : ContDiff ℝ ∞ f := ground_cut_extension Ω op g reg χ hχ supp
  have same : g =ᶠ[𝓝 (c + d • Y)] f := by
    filter_upwards [openB.mem_nhds (body (Set.mem_singleton x))] with t ht
    simp only [f, one ht, one_smul]
  have aff : ContinuousAt (fun y : X ↦ c + d • y) Y := by fun_prop
  have pulled : (fun y ↦ g (c + d • y)) =ᶠ[𝓝 Y] (fun y ↦ f (c + d • y)) :=
    same.comp_tendsto aff
  rw [(pulled.iteratedFDeriv ℝ q).eq_of_nhds, (same.iteratedFDeriv ℝ q).eq_of_nhds]
  let shift := fun y : X ↦ f (c + y)
  have hfq : ContDiff ℝ q f := sm.of_le (by simp)
  have hs : ContDiff ℝ q shift := hfq.comp ((contDiff_const (c := c)).add contDiff_id)
  have scaled := congrFun (iteratedFDeriv_comp_const_smul (i := q) (f := shift) d hs) Y
  change ‖iteratedFDeriv ℝ q (fun y ↦ shift (d • y)) Y‖ = _
  rw [scaled, norm_smul, norm_pow, Real.norm_of_nonneg hd.le]
  exact congrArg (fun A ↦ d^q * ‖A‖) (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) q c (d • Y))

/-- Pass a smooth physical projection to the actual affine offset. The
untranslated field keeps its original price and centering pays the ratio
to the physical width, including the zeroth order. -/
theorem offset_projection_jets {J : ℕ} {b width : {r : ℝ // 0 < r}}
    {O W U Z : Set X} {P : X → V} {C : ℝ}
    (paid : ForcingJet J b O W P C) (op : IsOpen O) (ou : IsOpen U)
    (inside : Z ⊆ U) (cv : Convex ℝ Z) (zero : (0 : X) ∈ Z)
    (c : X) (d r : ℝ) (hd : 0 < d) (first : 1 ≤ J)
    (fit : (width:ℝ) * d ≤ (b:ℝ)) (radius : ∀ y ∈ Z, ‖y‖ ≤ r)
    (maps : MapsTo (fun y ↦ c + d • y) U O)
    (samples : MapsTo (fun y ↦ c + d • y) Z W) :
    ForcingJet J width U Z (fun y ↦ P (c + d • y)) C ∧
    ForcingJet J width U Z (fun y ↦ P (c + d • y) - P c)
      (max (r / ((b:ℝ)/d)) ((width:ℝ) / ((b:ℝ)/d)) * C) := by
  let w : {r : ℝ // 0 < r} := ⟨(b:ℝ)/d, div_pos b.property hd⟩
  have smaller : (width:ℝ) ≤ (w:ℝ) := (le_div_iff₀ hd).mpr fit
  let f := fun y ↦ P (c + d • y)
  have reg : ContDiffOn ℝ ∞ f U :=
    paid.smooth.comp (show ContDiffOn ℝ ∞ (fun y : X ↦ c + d • y) U by fun_prop) maps
  have budget (q : ℕ) (hq : q ≤ J) (y : X) (hy : y ∈ Z) :
      (w:ℝ)^q * ‖iteratedFDeriv ℝ q f y‖ ≤ C := by
    dsimp only [f]
    rw [offset_dilation_norm P O op paid.smooth c y d hd (maps (inside hy)) q,
      ← mul_assoc, ← mul_pow, show (w:ℝ) * d = (b:ℝ) from div_mul_cancel₀ _ hd.ne']
    exact paid.budget.2.2 q hq _ (samples hy)
  constructor
  · refine ⟨reg, reg.of_le (by simp), paid.budget.2.1, ?_⟩
    intro q hq y hy
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ width.property.le smaller q)
      (norm_nonneg _)).trans (budget q hq y hy)
  · have centered := centered_variation_jet (width := width) ou inside cv w smaller first
      f reg C paid.budget.2.1 (fun q _ ↦ budget q) 0 zero r
      (fun y hy ↦ by simpa only [sub_zero] using radius y hy)
    simpa only [f, smul_zero, add_zero] using centered

end OffsetProjection

end CriticalEmbedding.Endpoint
