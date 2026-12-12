import Mathlib.Data.Set.Sigma
import Upgrade.RankQSchurRank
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
end

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 400

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation:max "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}

/-- The held ordinary multiplier has a lower bound fixed before the terminal slope. -/
theorem native_held_gain_lower {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : Eu n) (i : Fin q)
    (cut : f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) :
    C⁻¹ ≤ f.gain C i y :=
  OldFrame.gain_lower f C hC y i cut

/-- The reciprocal uses the same finite ordinary gains as the performed reader. -/
def nativeHeldReciprocal {p : ℕ} (f : OldFrame n p q) (C : ℝ) (y : Eu n) : Eu q →L[ℝ] Eu q :=
  OldFrame.reciprocalReader f C y

private theorem native_held_reciprocal_basis {p : ℕ} (f : OldFrame n p q) (C : ℝ)
    (y : Eu n) (i : Fin q) :
    nativeHeldReciprocal f C y (EuclideanSpace.basisFun (Fin q) ℝ i) =
      (f.gain C i y)⁻¹ • EuclideanSpace.basisFun (Fin q) ℝ i :=
  OldFrame.reciprocalReader_basis f C y i

theorem native_held_strength_reciprocal {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : Eu n) (cut : ∀ i, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1)
    (v : Eu q) : nativeHeldReciprocal f C y (terminalHeldStrength f C y v) = v := by
  classical
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have expand : (∑ i : Fin q, v i • e i) = v := by
    simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr v
  rw [← expand]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun w : Eu q => v i • w)
  have gainPos : 0 < f.gain C i y :=
    (inv_pos.mpr (zero_lt_one.trans_le hC)).trans_le (native_held_gain_lower f C hC y i (cut i))
  rw [terminalHeldStrength_basis,map_smul,native_held_reciprocal_basis,smul_smul,
    mul_inv_cancel₀ gainPos.ne',one_smul]

/-- The complete old normal reader can be undone on its actual frame image. -/
theorem native_old_reader_reconstruct {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : Eu n) (cut : ∀ i, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1)
    (v : Eu p) (inside : v ∈ LinearMap.range (f.frame y).toLinearMap) :
    f.frame y (nativeHeldReciprocal f C y (f.reader C y v)) = v := by
  classical
  obtain ⟨u,rfl⟩ := inside
  have same : f.reader C y (f.frame y u) = terminalHeldStrength f C y u := by
    simp only [OldFrame.reader,terminalHeldStrength,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    let e := EuclideanSpace.basisFun (Fin q) ℝ i
    change inner ℝ (f.frame y e) (f.frame y u) • (f.gain C i y • e) =
      inner ℝ e u • (f.gain C i y • e)
    rw [(f.frame y).inner_map_map]
  change f.frame y (nativeHeldReciprocal f C y (f.reader C y (f.frame y u))) = f.frame y u
  rw [same,native_held_strength_reciprocal f C hC y cut]

/-- A bound for the true reciprocal reader depending only on the held C and
the original number of normal coordinates. -/
theorem native_held_reciprocal_norm {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : Eu n) (cut : ∀ i, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) :
    ‖nativeHeldReciprocal f C y‖ ≤ (q : ℝ) * C :=
  OldFrame.reciprocalReader_norm f C hC y cut

#print axioms native_held_gain_lower
#print axioms native_held_strength_reciprocal
#print axioms native_old_reader_reconstruct
#print axioms native_held_reciprocal_norm



/-- Buy the shape readings before the scales, allowing each room its own fiber. -/
private theorem funded_dependent_room_shape_readings
    {Room Reg Res Mode Site Ord Ax Donor Copy : Type*}
    [Fintype Room] [Fintype Reg] [Fintype Donor] [Fintype Copy]
    {Fib : Room → Eu n → Type*}
    [∀ l x, NormedAddCommGroup (Fib l x)] [∀ l x, InnerProductSpace ℝ (Fib l x)]
    [∀ l x, CompleteSpace (Fib l x)]
    (T : (l : Room) → TerminalFourierData Reg Res Mode (Eu n) (Fib l))
    (base : Room → SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (S0 : (l : Room) → FourPartEntryMaterial (T l) (base l))
    (J q : ℕ) (tol gainPrice gainTol : ℝ) (htol : 0 < tol) (hGain : 0 < gainTol) :
    ∃ minimum : ℝ, 1 ≤ minimum ∧ ∀ held ≥ minimum, ∀ sh : Room → ShapePrices,
      ∃ cut : ℝ, 0 < cut ∧ cut ≤ 1 ∧
      ∃ readerPrice : Room → ℝ, (∀ l, 0 < readerPrice l) ∧
      ∀ (l : Room) (Sl : FourPartEntryMaterial (T l) (base l)),
        Sl.compact = (S0 l).compact → Sl.openSet = (S0 l).openSet →
        Sl.initial = (S0 l).initial → ∀ (bg : TerminalBackground Ord (Eu n)) (rt : ℝ),
        let data := bg.install (base l) rt
        let mat := terminalMaterialWithBackground Sl bg rt
        ∀ (hist : HistoryPrices)
          (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n)) (amp : ℝ),
          FourPartEntryWindow mat J held hist w amp →
          w.eOld ≤ cut → w.t ≤ cut → w.μ ≤ cut →
          ∀ (fr : OldFrame n (criticalDim n) q)
            (H : ShapeInputs J mat.compact mat.openSet mat.initial (sh l) w fr),
            TerminalShapeReadingAt fr H held tol gainPrice gainTol ∧
            JetBudget J DonorGramJets.nativeScale w.domain w.observations (terminalCarrierReader w fr) (readerPrice l) := by
  classical
  choose lead leadPos byHeld using fun l : Room =>
    TerminalShapeBudget.InstalledPacket.exists_four_part_terminal_shape_budget_uniform_ratios_with_reader
      (κ := Donor) («G» := Copy) (q := q) J (T l) (base l) (S0 l).initial
      (S0 l).compact (S0 l).openSet (S0 l).isCompact (S0 l).isOpen (S0 l).included
      (S0 l).phases (S0 l).eventPhases (S0 l).ceiling
  obtain ⟨floorC, hFloor, leadHalf⟩ := exists_common_terminal_strength lead
    (fun _ => tol) (fun l => (leadPos l).le) (fun _ => htol)
  let minimum := max floorC (gainPrice / gainTol)
  refine ⟨minimum, hFloor.trans (le_max_left _ _), ?_⟩
  intro held heldLarge sh
  have grow : floorC ≤ held := (le_max_left _ _).trans heldLarge
  have one : 1 ≤ held := hFloor.trans grow
  have gain : gainPrice / held ≤ gainTol := by
    apply (div_le_iff₀ (zero_lt_one.trans_le one)).mpr
    have h := (div_le_iff₀ hGain).mp ((le_max_right _ _).trans heldLarge)
    simpa only [mul_comm] using h
  have leadPay (l : Room) : lead l / held^2 ≤ tol/2 :=
    (div_le_div_of_nonneg_left (leadPos l).le (sq_pos_of_pos (zero_lt_one.trans_le hFloor))
      (pow_le_pow_left₀ (zero_le_one.trans hFloor) grow 2)).trans (leadHalf l)
  choose resp respPos slow slowPos readerPrice readerPos read using fun l : Room => byHeld l held one (sh l)
  obtain ⟨d, hd, dOne, small⟩ := exists_common_terminal_cutoff slow (fun _ => tol)
    slowPos (fun _ => htol)
  obtain ⟨response, hResponse, responseBound⟩ := exists_common_installation_amplitude
    (fun l : Room => (resp l)⁻¹) (fun l => (inv_pos.mpr (respPos l)).le)
    (δ := 1) zero_lt_one
  refine ⟨min d response, lt_min hd hResponse, (min_le_left _ _).trans dOne, readerPrice, readerPos, ?_⟩
  intro l Sl hK hO hI
  have sameMaterial {X Y : FourPartEntryMaterial (T l) (base l)}
      (ec : X.compact = Y.compact) (eo : X.openSet = Y.openSet)
      (ei : X.initial = Y.initial) : X = Y := by
    cases X with
    | mk k o v sep kc oo sub ph ev nn =>
      cases Y with
      | mk k' o' v' sep' kc' oo' sub' ph' ev' nn' =>
        change k = k' at ec
        change o = o' at eo
        change v = v' at ei
        subst k'
        subst o'
        subst v'
        rfl
  have eS : Sl = S0 l := sameMaterial hK hO hI
  subst Sl
  intro bg rt data mat hist w amp geo old step slope fr H
  have smallMu : w.μ ≤ resp l := by
    have h := responseBound w.μ geo.valid.μ_pos.le (slope.trans (min_le_right _ _)) l
    have h' : w.μ / resp l ≤ 1 := by simpa only [div_eq_mul_inv] using h
    simpa only [one_mul] using (div_le_iff₀ (respPos l)).mp h'
  have rest := small l w.eOld w.t w.μ (old.trans (min_le_left _ _))
    (step.trans (min_le_left _ _)) (slope.trans (min_le_left _ _))
  have paid : lead l / held^2 + slow l*(w.eOld+w.t+w.μ) ≤ tol :=
    (add_le_add (leadPay l) rest).trans_eq (by ring)
  obtain ⟨reader,out⟩ := read l bg.weight bg.pulseAmplitude bg.pulseEnergy bg.ordinaryRatio
    bg.pulseRatio rt w fr amp geo.cosine geo.sine geo.frame geo.axis geo.size geo.receivingPhase
    geo.energy geo.actual geo.receivingSize geo.receivingFirsts geo.strength geo.amplitude smallMu
    (fun y hy k => (geo.orthonormal _ ⟨y,hy,rfl⟩).norm_eq_one k) H
  exact ⟨⟨out.1.le paid, out.2.2.2.2, out.2.2.1,
    fun k table => (out.2.2.2.1 k gainPrice table).le gain⟩,reader⟩

#print axioms funded_dependent_room_shape_readings

/-- Smooth carrier transport on the actual window, using its first displacement bound. -/
private theorem native_terminal_carrier_frame_smooth
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d k J : ℕ} {K Ω : Set (Eu n)} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ}
    {w : Window Reg Id Donor Copy n d k} {f : OldFrame n k q}
    (h : ShapeInputs J K Ω initial p w f)
    (frame : ContDiffOn ℝ ∞ (fun y ↦ (f.frame y).toContinuousLinearMap) w.domain)
    (cap : w.μ*(p.firsts : ℝ) ≤ p.elliptic/6) :
    ContDiffOn ℝ ∞ (terminalCarrierFrame w f) w.domain := by
  let u := w.μ⁻¹ • w.Z
  let F := fderiv ℝ w.old
  let H := fderiv ℝ u
  let data := fun x ↦ (F x,w.μ • H x)
  let oldP := fun x ↦ (firstJetNormal (F x)).starProjection
  let rem := UniformPolar.transportRemainder ∘ data
  have ho := h.valid.openDomain
  have dF : ContDiffOn ℝ ∞ F w.domain := h.nativeOldSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have dH : ContDiffOn ℝ ∞ H w.domain := h.displacementSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have smoothP : ContDiffOn ℝ ∞ oldP w.domain := fun x hx ↦
    (UniformPolar.contDiffAt_normalProjection (F x) p.elliptic p.elliptic_pos (h.lower x hx)).comp_contDiffWithinAt x (dF x hx)
  have smoothR : ContDiffOn ℝ ∞ rem w.domain := by
    intro x hx
    have point : ‖H x‖ ≤ p.firsts := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h.firstDisplacement.2 0 (Nat.zero_le _) x hx
    have small : ‖w.μ • H x‖ ≤ p.elliptic/6 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.valid.μ_pos]
      exact (mul_le_mul_of_nonneg_left point h.valid.μ_pos.le).trans cap
    exact (UniformPolar.contDiffAt_transportRemainder _ _ p.elliptic p.elliptic_pos (h.lower x hx) small
      ).comp_contDiffWithinAt x ((dF.prodMk (dH.const_smul w.μ)) x hx)
  have update : w.old+w.μ • u = w.old+w.Z := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ h.valid.μ_pos.ne',one_smul]
  let L := fun y ↦ (f.frame y).toContinuousLinearMap
  apply ((smoothR.add smoothP).clm_comp frame).congr
  intro x hx
  have df := (h.nativeOldSmooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have du := (h.displacementSmooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have eq : fderiv ℝ (w.old+w.Z) x = F x + w.μ • H x := by
    rw [← update]
    exact (df.hasFDerivAt.add (du.hasFDerivAt.const_smul w.μ)).fderiv
  change (actualPolarOperator (firstJetNormal (fderiv ℝ (w.old+w.Z) x)).starProjection
    (firstJetNormal (F x)).starProjection).comp (L x) =
    ((UniformPolar.transportRemainder (F x,w.μ • H x))+(firstJetNormal (F x)).starProjection).comp (L x)
  rw [eq]
  simp only [UniformPolar.transportRemainder,sub_add_cancel]

#print axioms native_terminal_carrier_frame_smooth

private theorem native_common_polar_slope_cap {Idx : Type*} [Fintype Idx]
    (cost : Idx → ShapePrices) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ i (μ : ℝ), 0 < μ → μ ≤ cap →
      μ * ((cost i).firsts : ℝ) ≤ (cost i).elliptic / 6 := by
  classical
  let b (i : Idx) := (cost i).elliptic / (6 * (1 + ((cost i).firsts : ℝ)))
  have hb (i : Idx) : 0 < b i := div_pos (cost i).elliptic_pos (by positivity)
  let menu : Finset ℝ := insert 1 (Finset.univ.image b)
  have ne : menu.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have pos (v : ℝ) (hv : v ∈ menu) : 0 < v := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · norm_num
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact hb i
  refine ⟨menu.min' ne,pos _ (Finset.min'_mem menu ne),?_⟩
  intro i μ hμ sm
  have mem : b i ∈ menu := Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have small : μ ≤ b i := sm.trans (Finset.min'_le menu _ mem)
  have den : 0 < 6 * (1 + ((cost i).firsts : ℝ)) := by positivity
  have paid := (le_div_iff₀ den).mp small
  nlinarith only [paid,hμ]

#print axioms native_common_polar_slope_cap

private theorem native_shape_reading_of_heq.{shapeU}
    {Reg : Type*} {Lab : Type*} {Donor : Type*} {Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n q J : ℕ}
    {K Ω K' Ω' : Set (Eu n)} {I I' : MainPacket.Event Lab (criticalDim n) → ℝ}
    {p : ShapePrices} {w w' : Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)}
    {f f' : OldFrame n (criticalDim n) q}
    {h : ShapeInputs J K Ω I p w f} {h' : ShapeInputs J K' Ω' I' p w' f'}
    {C tol gain gainTol : ℝ}
    (hk : K' = K) (ho : Ω' = Ω) (hi : I' = I) (hw : w' = w) (hf : f' = f)
    (same : HEq h' h) (paid : TerminalShapeReadingAt f h C tol gain gainTol PUnit.{shapeU+1}) :
    TerminalShapeReadingAt f' h' C tol gain gainTol PUnit.{shapeU+1} := by
  subst K'
  subst Ω'
  subst I'
  subst w'
  subst f'
  simpa only [eq_of_heq same] using paid

#print axioms native_shape_reading_of_heq


-- Fix the canonical operator norms before specializing the comparison estimates.
private abbrev sampledMapSeminorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : SeminormedAddCommGroup (V →L[ℝ] W) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

private abbrev sampledMapNorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (V →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

private abbrev sampledMapSpace (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (V →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := V) (F := W)

attribute [local instance 2300] sampledMapNorm sampledMapSeminorm sampledMapSpace

private abbrev sampledThirdNorm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (g : V → W) (x : V) : ℝ :=
  ‖fderiv ℝ (ShapeResponse.rawHessian g) x‖

private abbrev sampledRowDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] sampledRowDualSeminorm

private abbrev sampledRowFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev sampledRowFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] sampledRowFormNorm sampledRowFormSeminorm

private abbrev sampledRowFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] sampledRowFormSpace

private abbrev sampledRowFormAddCommMonoid (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    AddCommMonoid (V →L[ℝ] V →L[ℝ] ℝ) :=
  (sampledRowFormNorm V).toAddCommGroup.toAddCommMonoid

attribute [local instance 2400] sampledRowFormAddCommMonoid

/-- The public normalized-row price is used on a neighborhood of the
actual sample. Only this auxiliary neighborhood depends on the sample;
the row price is fixed first, including for closed observation boundaries. -/
private theorem native_comparison_synthesis_one_jet
    (B a R : ℝ) (ha : 0<a) :
    ∃ K>0, ∀ (f fbar : Eu n → Eu (criticalDim n)) (μ ρ : ℝ),
      0<μ → μ≤1 → 0≤ρ → ρ≤1 → ρ≤a/6 →
      ∀ (O : Set (Eu n)), IsOpen O →
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ 3 f O → ContDiffOn ℝ 3 u O →
      ∀ (ν : Fin q → Eu n → Eu (criticalDim n)),
      (∀ i,ContDiffOn ℝ 1 (ν i) O) →
      (∀ i y,y∈O → ν i y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈O, fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → sampledThirdNorm f x≤R →
      ‖fderiv ℝ u x‖≤ρ → ‖ShapeResponse.rawHessian u x‖≤ρ →
      sampledThirdNorm u x≤ρ →
      (∀ i,‖ν i x‖≤R ∧ ‖fderiv ℝ (ν i) x‖≤R) →
      let moved := fun i => ShapeResponse.transportedColumn f u μ (ν i)
      let difference := fun y v => CriticalEmbedding.Coefficients.ReachedShape.rowDifference μ f fbar ν moved v y
      ∀ v : Eu q, ‖v‖≤1 →
        DifferentiableAt ℝ (fun y => difference y v) x ∧
        ‖difference x v‖≤K*ρ ∧ ‖fderiv ℝ (fun y => difference y v) x‖≤K*ρ := by
  classical
  let Rp : ℝ := max R 1 + 1
  have strict : R < Rp := by
    dsimp only [Rp]
    linarith [le_max_left R (1 : ℝ)]
  obtain ⟨K,hK,price⟩ :=
    CriticalEmbedding.Coefficients.ReachedShape.normalized_rows_first_price (n := n) q B a Rp ha
  refine ⟨K,hK,?_⟩
  intro f fbar μ ρ hμ hμ1 hρ hρ1 hρa O openO u rf ru ν smooth normal x hx
    first second third du ddu dddu bound moved difference v hv
  have nearCols : ∀ᶠ z in 𝓝 x, ∀ i : Fin q,
      ‖ν i z‖ < Rp ∧ ‖fderiv ℝ (ν i) z‖ < Rp := by
    apply Filter.eventually_all.2
    intro i
    have cv : ContinuousAt (ν i) x := (smooth i).continuousOn.continuousAt (openO.mem_nhds hx)
    have cd : ContinuousAt (fderiv ℝ (ν i)) x :=
      ((smooth i).continuousOn_fderiv_of_isOpen openO le_rfl).continuousAt (openO.mem_nhds hx)
    exact (cv.norm.tendsto.eventually_lt_const ((bound i).1.trans_lt strict)).and
      (cd.norm.tendsto.eventually_lt_const ((bound i).2.trans_lt strict))
  let good : Set (Eu n) := {z | z ∈ O ∧ ∀ i : Fin q,
    ‖ν i z‖ < Rp ∧ ‖fderiv ℝ (ν i) z‖ < Rp}
  have goodN : good ∈ 𝓝 x := by
    filter_upwards [openO.mem_nhds hx,nearCols] with z hz hb
    exact ⟨hz,hb⟩
  obtain ⟨U,hUg,openU,hxU⟩ := _root_.mem_nhds_iff.mp goodN
  have sub : U ⊆ O := fun z hz => (hUg hz).1
  have colsU (i : Fin q) (z) (hz : z ∈ U) :
      DifferentiableAt ℝ (ν i) z ∧ ν i z ∈ firstJetNormal (fderiv ℝ f z) ∧
      ‖ν i z‖ ≤ Rp ∧ ‖fderiv ℝ (ν i) z‖ ≤ Rp :=
    ⟨((smooth i).contDiffAt (openO.mem_nhds (sub hz))).differentiableAt (by simp),
      normal i z (sub hz), ((hUg hz).2 i).1.le, ((hUg hz).2 i).2.le⟩
  have uf := ShapeResponse.raw_jet_norms u x
  have ff := ShapeResponse.raw_jet_norms f x
  have uJet (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) : ‖iteratedFDeriv ℝ k u x‖ ≤ ρ := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · simpa only [norm_iteratedFDeriv_one] using du
    · exact uf.1.symm.le.trans ddu
    · exact uf.2.symm.le.trans dddu
  have paid := price f u U openU (rf.mono sub) (ru.mono sub) μ ρ hμ hμ1 hρ hρ1 hρa
    ν colsU x hxU first (ff.1.symm.le.trans (second.trans strict.le))
    (ff.2.symm.le.trans (third.trans strict.le)) uJet v hv
  have update : f + μ • u = fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  simpa only [update,difference,moved] using paid

variable {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

-- This is the same linear assembly used by physicalMaterialShapeRow.
-- Its fixed operator norm retains the actual stress coordinates.
private abbrev nativePhysicalRowAssembly (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    (Fin q → ShapeOperator.RowForm (Eu n)) →L[ℝ] (S →L[ℝ] Eu q) :=
  CriticalEmbedding.Coefficients.ReachedShape.assembleShapeRows q j

private theorem nativePhysicalRowAssembly_actual
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ) (f : Eu n → Eu (criticalDim n))
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu q →L[ℝ] Eu q)
    (x : Eu n) :
    nativePhysicalRowAssembly j (fun i => normalizedNormalShapeRow μ f
      (physicalShapeColumns frame strength i) x)=physicalMaterialShapeRow j μ f frame strength x := rfl

private theorem native_physical_named_row_read
    (jg : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ) (f : Eu n→Eu (criticalDim n))
    (ef : Eu n→Eu q→L[ℝ]Eu (criticalDim n)) (gain gaugeOp : Eu n→Eu q→L[ℝ]Eu q)
    (x : Eu n) (hf : ContDiffAt ℝ ∞ f x) :
    (gaugeOp x).comp (physicalMaterialShapeRow jg μ f ef gain x)=
      physicalMaterialShapeRow jg μ f ef (fun z=>(gain z).comp (gaugeOp z).adjoint) x := by
  let Cnow := fun z=>(gaugeOp z).comp (physicalMaterialShapeRow jg μ f ef gain z)
  refine PhysicalRowReading.eq_material (B:=Cnow) ?_ hf
  intro v w
  change gaugeOp x (physicalMaterialShapeRow jg μ f ef gain x
    (jg.symm (symmetricSquareProduct (Eu n) v w))) = _
  rw [physicalMaterialShapeRow_read jg μ f ef gain hf v w]
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply,map_smul]

#print axioms native_physical_named_row_read

private theorem native_material_row_shifted_price
    {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ) (f : Eu n→Eu (criticalDim n))
    (ef : Eu n→Eu q→L[ℝ]Eu (criticalDim n)) (gainF : Eu n→Eu q→L[ℝ]Eu q)
    (x : Eu n) (b R : ℝ) (hb : 0<b) (k : ℕ)
    (smooth : ∀ i : Fin q, ContDiffAt ℝ ∞
      (normalizedNormalShapeRow μ f (physicalShapeColumns ef gainF i)) x)
    (bill : (∑ i : Fin q,b^(k+1)*‖iteratedFDeriv ℝ (k+1)
      (normalizedNormalShapeRow μ f (physicalShapeColumns ef gainF i)) x‖) ≤ R*b) :
    let ins := fun i : Fin q => (nativePhysicalRowAssembly (q:=q) jg).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin q=>ShapeOperator.RowForm (Eu n)) i)
    b^k*‖iteratedFDeriv ℝ (k+1) (physicalMaterialShapeRow jg μ f ef gainF) x‖ ≤
       (∑ i : Fin q,‖ins i‖)*R := by
  classical
  intro ins
  let rows := fun i : Fin q => normalizedNormalShapeRow μ f (physicalShapeColumns ef gainF i)
  let bound := ∑ i : Fin q,‖ins i‖
  have recon : physicalMaterialShapeRow jg μ f ef gainF = fun y => ∑ i : Fin q,ins i (rows i y) := by
    funext y
    exact (nativePhysicalRowAssembly_actual jg μ f ef gainF y).symm.trans
      (ContinuousLinearMap.sum_comp_single (R:=ℝ) (φ:=fun _ : Fin q => ShapeOperator.RowForm (Eu n))
        (nativePhysicalRowAssembly (q:=q) jg) (fun i => rows i y)).symm
  have regular (i : Fin q) : ContDiffAt ℝ (k+1 : ℕ) (fun y=>ins i (rows i y)) x :=
    ((ins i).contDiff.contDiffAt.comp x (smooth i)).of_le (by simp)
  have colBound (i : Fin q) : ‖ins i‖≤bound :=
    Finset.single_le_sum (f:=fun i=>‖ins i‖) (fun i _ => (ins i).opNorm_nonneg) (Finset.mem_univ i)
  have shrink : (∑i : Fin q,b^k*‖iteratedFDeriv ℝ (k+1) (rows i) x‖) ≤ R := by
    apply (mul_le_mul_iff_of_pos_right hb).mp
    rw [Finset.sum_mul]
    calc
      _ = ∑ i : Fin q,b^(k+1)*‖iteratedFDeriv ℝ (k+1) (rows i) x‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      _ ≤ _ := bill
  rw [recon,iteratedFDeriv_fun_sum_apply (fun i _=>regular i)]
  calc
    _ ≤ b^k*(∑i : Fin q,‖iteratedFDeriv ℝ (k+1) (fun y=>ins i (rows i y)) x‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hb.le _)
    _ ≤ ∑ i : Fin q,bound*(b^k*‖iteratedFDeriv ℝ (k+1) (rows i) x‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi := (ins i).norm_iteratedFDeriv_comp_left (smooth i) (by simp : (k+1:ℕ)≤(∞:ℕ∞ω))
      calc
        _ ≤ b^k*(‖ins i‖*‖iteratedFDeriv ℝ (k+1) (rows i) x‖) := mul_le_mul_of_nonneg_left hi (pow_nonneg hb.le _)
        _ ≤ b^k*(bound*‖iteratedFDeriv ℝ (k+1) (rows i) x‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (colBound i) (norm_nonneg _)) (pow_nonneg hb.le _)
        _ = _ := by ring
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left shrink (Finset.sum_nonneg (fun i _ => (ins i).opNorm_nonneg))

#print axioms native_material_row_shifted_price

private abbrev sampledDerivativeJetNorm {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (k : ℕ) (g : A → B) (x : A) : ℝ :=
  ‖iteratedFDeriv ℝ k (fderiv ℝ g) x‖

private theorem native_named_row_buffer_transport
    (jg : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (J : ℕ) (L a Hu μ : ℝ)
    (ha : 0<a) (hμ : 0<μ) (hμ1 : μ≤1)
    (O K : Set (Eu n)) (op : IsOpen O) (comp : IsCompact K) (sub : K⊆O)
    (f : Eu n→Eu (criticalDim n)) (ef : Eu n→Eu q→L[ℝ]Eu (criticalDim n))
    (gain gaugeOp : Eu n→Eu q→L[ℝ]Eu q)
    (rf : ContDiffOn ℝ ∞ f O) (ref₀ : ContDiffOn ℝ ∞ ef O)
    (gainReg : ContDiffOn ℝ ∞ gain O) (gaugeReg : ContDiffOn ℝ ∞ gaugeOp O)
    (normal : ∀ x∈O,∀ u,ef x u∈firstJetNormal (fderiv ℝ f x)) :
    ∃ C≥0,∀ (b : ℝ),0<b→b≤1→∀(fbar : Eu n→Eu (criticalDim n)),
    let u := μ⁻¹ • (fbar-f)
    let moved := carrierTransportedFrame f fbar ef
    let test := fun x=>(gaugeOp x).comp (physicalMaterialShapeRow jg μ fbar moved gain x)
    ContDiffOn ℝ ∞ fbar O →
    (∀ x∈K,fderiv ℝ f x∈firstJets L a ∧ ‖fderiv ℝ u x‖≤a/48) →
    (∀ k≤J+1,∀ x∈K,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu) →
    ∀ k≤J,∀ x∈K,b^k*sampledDerivativeJetNorm k test x≤C := by
  classical
  let g := fun z=>(gain z).comp (gaugeOp z).adjoint
  have radj : ContDiffOn ℝ ∞ (fun z=>(gaugeOp z).adjoint) O :=
    (starL' ℝ : (Eu q→L[ℝ]Eu q) ≃L[ℝ] (Eu q→L[ℝ]Eu q)).toContinuousLinearMap.contDiff.comp_contDiffOn gaugeReg
  have rg : ContDiffOn ℝ ∞ g O := gainReg.clm_comp radj
  have rH := (rf.fderiv_of_isOpen op (m:=∞) (by simp)).fderiv_of_isOpen op (m:=∞) (by simp)
  have rν (i:Fin q) : ContDiffOn ℝ ∞ (physicalShapeColumns ef g i) O :=
    ref₀.clm_apply (rg.clm_apply contDiffOn_const)
  have rrow := terminalSource_components op μ f ef g rf ref₀ rg (fun z hz v=>normal z hz _)
  obtain ⟨Hf,_,hH⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Unit=>K) (fun _=>comp) (fun _:Unit=>ShapeResponse.rawHessian f)
    (fun _ z hz=>rH.contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨F₀,hF,eF⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Unit=>K) (fun _=>comp) (fun _:Unit=>ef) (fun _ z hz=>ref₀.contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨E₀,hE,eG⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Unit=>K) (fun _=>comp) (fun _:Unit=>g) (fun _ z hz=>rg.contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨cols,_,eν⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Fin q=>K) (fun _=>comp) (physicalShapeColumns ef g) (fun i z hz=>(rν i).contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨Rold,_,eOld⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Fin q=>K) (fun _=>comp) (fun i=>normalizedNormalShapeRow μ f (physicalShapeColumns ef g i))
    (fun i z hz=>(rrow i).contDiffAt (op.mem_nhds (sub hz))) 0 (J+1)
  obtain ⟨R,_,hR,_,useAt⟩ := exists_terminal_sampled_transport_prices (n:=n) (q:=q)
    (J+1) L a Hf Hu F₀ E₀ cols Rold ha hF hE
  let ins := fun i : Fin q=>(nativePhysicalRowAssembly (q:=q) jg).comp
    (ContinuousLinearMap.single ℝ (fun _:Fin q=>ShapeOperator.RowForm (Eu n)) i)
  refine ⟨(∑i:Fin q,‖ins i‖)*R,mul_nonneg (Finset.sum_nonneg (fun i _ => (ins i).opNorm_nonneg)) hR,?_⟩
  intro b hb hOne fbar u moved test rfb first hu k hk z hz
  unfold sampledDerivativeJetNorm
  have wu (k₀:ℕ) (s₀:ℝ) (hs₀:0≤s₀) : b^(k₀-1)*s₀≤s₀ :=
    mul_le_of_le_one_left hs₀ (pow_le_one₀ hb.le hOne)
  obtain ⟨U,openU,keep,inside,regMoved,nMoved,rows,_⟩ :=
    useAt b μ b ⟨b,hb⟩ le_rfl hOne le_rfl hμ hμ1 O K op sub f fbar rf
      ((rfb.sub rf).const_smul μ⁻¹) (fun y hy=>(first y hy).1) (fun y hy=>(first y hy).2)
      ef g ref₀ rg normal
      (fun i hi y hy=>⟨(wu i _ (norm_nonneg _)).trans (hH () i hi y hy),hu i hi y hy,
        (wu i _ (norm_nonneg _)).trans (eF () i hi y hy),(wu i _ (norm_nonneg _)).trans (eG () i hi y hy)⟩)
      (fun t i hi y hy=>⟨(wu i _ (norm_nonneg _)).trans (eν t i hi y hy),
        (wu i _ (norm_nonneg _)).trans (eOld t i hi y hy)⟩)
  have newCols := terminalSource_components openU μ fbar moved g (rfb.mono inside) regMoved (rg.mono inside) nMoved
  have eq : EqOn test (physicalMaterialShapeRow jg μ fbar moved g) O :=
    fun y hy=>native_physical_named_row_read jg μ fbar moved gain gaugeOp y (rfb.contDiffAt (op.mem_nhds hy))
  rw [norm_iteratedFDeriv_fderiv,((eq.eventuallyEq_of_mem (op.mem_nhds (sub hz))).iteratedFDeriv ℝ (k+1)).eq_of_nhds]
  exact native_material_row_shifted_price jg μ fbar moved g z b R hb k
    (fun i=>(newCols i).contDiffAt (openU.mem_nhds (keep hz))) (rows (k+1) (by omega) (by omega) z hz)

#print axioms native_named_row_buffer_transport

private theorem native_translated_parameter_row_price
    {Mark T : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (J : ℕ) (O K : Set (Eu n)) (openO : IsOpen O) (compactK : IsCompact K)
    (inside : K ⊆ O) (common : Eu n → Mark) (smoothCommon : ContDiffOn ℝ ∞ common O) :
    ∃ Clift ≥ (0:ℝ), ∀ liftY : Eu n → Mark,
      (∃ offset : Mark, liftY=(fun _ : Eu n => offset)+common) →
      ∀ β : ℝ, 0<β → β≤1 → ∀ (test : Eu n → T) (Crow : ℝ),
      ContDiffOn ℝ ∞ test O →
      (∀ h≤J+1, ∀ y∈K, β^h*‖iteratedFDeriv ℝ h (fderiv ℝ test) y‖≤Crow) →
      ∀ k, 1≤k → k≤J+1 → ∀ y∈K,
        β^k*‖iteratedFDeriv ℝ k
          (fun t : Eu n => (liftY t,(test t,fderiv ℝ test t))) y‖ ≤ max Clift Crow := by
  obtain ⟨Clift,hC,readLift⟩ := Convergence.exists_compact_coefficient_jet_price
    (fun _:Unit => K) (fun _ => compactK) (fun _:Unit => common)
    (fun _ y hy => smoothCommon.contDiffAt (openO.mem_nhds (inside hy))) 0 (J+1)
  refine ⟨Clift,hC,?_⟩
  intro liftY shift β hb hOne test Crow smoothTest rowPrice k hk hJ y hy
  obtain ⟨offset,shift⟩ := shift
  have cReg := smoothCommon.contDiffAt (openO.mem_nhds (inside hy))
  have tReg := smoothTest.contDiffAt (openO.mem_nhds (inside hy))
  have dtReg := (smoothTest.fderiv_of_isOpen openO (m:=∞) (by simp)).contDiffAt
    (openO.mem_nhds (inside hy))
  have lReg : ContDiffAt ℝ ∞ liftY y := by
    rw [shift]
    exact contDiffAt_const.add cReg
  have shiftJet : iteratedFDeriv ℝ k liftY y=iteratedFDeriv ℝ k common y := by
    rw [shift,iteratedFDeriv_add_apply contDiffAt_const (cReg.of_le (by simp)),
      iteratedFDeriv_const_of_ne (𝕜:=ℝ) (E:=Eu n) (by omega : k≠0) offset,Pi.zero_apply,zero_add]
  have paidLift : β^k*‖iteratedFDeriv ℝ k liftY y‖≤Clift := by
    rw [shiftJet]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb.le hOne)).trans
      (readLift () k hJ y hy)
  have paidTest : β^k*‖iteratedFDeriv ℝ k test y‖≤Crow := by
    cases k with
    | zero => omega
    | succ h =>
      have low := rowPrice h (by omega) y hy
      rw [norm_iteratedFDeriv_fderiv] at low
      calc
        _ = (β^h*‖iteratedFDeriv ℝ (h+1) test y‖)*β := by rw [pow_succ]; ring
        _ ≤ Crow := (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hb.le _) (norm_nonneg _)) hOne).trans low
  rw [iteratedFDeriv_prodMk lReg (tReg.prodMk dtReg) (by simp : (k:ℕ∞ω)≤∞),
    iteratedFDeriv_prodMk tReg dtReg (by simp : (k:ℕ∞ω)≤∞)]
  simp only [ContinuousMultilinearMap.opNorm_prod,mul_max_of_nonneg _ _ (pow_nonneg hb.le k)]
  exact max_le (paidLift.trans (le_max_left _ _))
    ((max_le paidTest (rowPrice k hJ y hy)).trans (le_max_right _ _))

#print axioms native_translated_parameter_row_price

private theorem native_normal_synthesis_basis (μ : ℝ) (f : Eu n → Eu (criticalDim n))
    (ν : Fin q → Eu n → Eu (criticalDim n)) (x : Eu n) (i : Fin q) :
    normalRowSynthesis μ f ν x (EuclideanSpace.basisFun (Fin q) ℝ i)=
      normalizedNormalShapeRow μ f (ν i) x := by
  rw [normalRowSynthesis_apply,Finset.sum_eq_single i]
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (EuclideanSpace.basisFun (Fin q) ℝ i) i * normalizedNormalShapeRow μ f (ν i) x a b = _
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  · intro k _ hki
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (EuclideanSpace.basisFun (Fin q) ℝ i) k * normalizedNormalShapeRow μ f (ν k) x a b = 0
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, hki]
  · simp

private theorem native_physical_rows_of_synthesis_one_jet
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ)
    (f fbar : Eu n → Eu (criticalDim n))
    (ν moved : Fin q → Eu n → Eu (criticalDim n)) (x : Eu n) (C : ℝ) (hC : 0≤C)
    (paid : ∀ v : Eu q, ‖v‖≤1 →
      DifferentiableAt ℝ (fun y => (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y) v) x ∧
      ‖(normalRowSynthesis μ fbar moved x-normalRowSynthesis μ f ν x) v‖≤C ∧
      ‖fderiv ℝ (fun y => (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y) v) x‖≤C) :
    let old := fun y => nativePhysicalRowAssembly j
      (fun i => normalizedNormalShapeRow μ f (ν i) y)
    let updated := fun y => nativePhysicalRowAssembly j
      (fun i => normalizedNormalShapeRow μ fbar (moved i) y)
    DifferentiableAt ℝ (updated-old) x ∧
      ‖updated x-old x‖≤‖nativePhysicalRowAssembly (q:=q) j‖*C ∧
      ‖fderiv ℝ (updated-old) x‖≤‖nativePhysicalRowAssembly (q:=q) j‖*C := by
  intro old updated
  let H := fun y i => normalizedNormalShapeRow μ fbar (moved i) y-normalizedNormalShapeRow μ f (ν i) y
  have read (i : Fin q) : (fun y => H y i)=fun y =>
      (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y)
        (EuclideanSpace.basisFun (Fin q) ℝ i) := by
    funext y
    rw [ContinuousLinearMap.sub_apply,native_normal_synthesis_basis,native_normal_synthesis_basis]
  have components (i : Fin q) : DifferentiableAt ℝ (fun y => H y i) x ∧
      ‖H x i‖≤C ∧ ‖fderiv ℝ (fun y => H y i) x‖≤C := by
    have got := paid (EuclideanSpace.basisFun (Fin q) ℝ i) (by simp)
    refine ⟨?_,?_,?_⟩
    · rw [read i]
      exact got.1
    · rw [congrFun (read i) x]
      exact got.2.1
    · rw [read i]
      exact got.2.2
  let DH : Eu n →L[ℝ] (Fin q → ShapeOperator.RowForm (Eu n)) :=
    ContinuousLinearMap.pi fun i => fderiv ℝ (fun y => H y i) x
  have derivative : HasFDerivAt H DH x := hasFDerivAt_pi.mpr fun i => (components i).1.hasFDerivAt
  have values : ‖H x‖≤C := (pi_norm_le_iff_of_nonneg hC).mpr fun i => (components i).2.1
  have derivatives : ‖DH‖≤C := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro v hv
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    change ‖fderiv ℝ (fun y => H y i) x v‖≤C
    have bound := ((fderiv ℝ (fun y => H y i) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (components i).2.2 (norm_nonneg v))
    simpa only [hv,mul_one] using bound
  let A := nativePhysicalRowAssembly (q:=q) j
  have same : updated-old=A ∘ H := by
    funext y
    exact (A.map_sub _ _).symm
  have all := A.hasFDerivAt.comp x derivative
  refine ⟨?_,?_,?_⟩
  · rw [same]
    exact all.differentiableAt
  · change ‖(updated-old) x‖≤_
    rw [same]
    exact (A.le_opNorm (H x)).trans (mul_le_mul_of_nonneg_left values (norm_nonneg A))
  · rw [same,all.fderiv]
    exact (A.opNorm_comp_le DH).trans (mul_le_mul_of_nonneg_left derivatives (norm_nonneg A))

private theorem native_transported_shape_columns
    (f fbar : Eu n → Eu (criticalDim n)) (μ : ℝ) (hμ : μ≠0)
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu q →L[ℝ] Eu q) :
    let u := μ⁻¹ • (fbar-f)
    (fun i => ShapeResponse.transportedColumn f u μ (physicalShapeColumns frame strength i))=
      physicalShapeColumns (carrierTransportedFrame f fbar frame) strength := by
  intro u
  have update : f+μ • u=fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ,one_smul]
    abel
  exact congrArg (fun g => physicalShapeColumns
    (carrierTransportedFrame f g frame) strength) update

private theorem native_comparison_row_sampling_radius
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (B a R η : ℝ) (ha : 0<a) (hη : 0<η) :
    ∃ δ>0, δ≤1 ∧ δ≤a/6 ∧
      ∀ (f fbar : Eu n → Eu (criticalDim n)) (μ : ℝ), 0<μ → μ≤1 →
      ∀ (O : Set (Eu n)), IsOpen O →
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ 3 f O → ContDiffOn ℝ 3 u O →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ i,ContDiffOn ℝ 1 (ν i) O) →
      (∀ i y,y∈O → ν i y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈O, fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → sampledThirdNorm f x≤R →
      ‖fderiv ℝ u x‖≤δ → ‖ShapeResponse.rawHessian u x‖≤δ →
      sampledThirdNorm u x≤δ →
      (∀ i,‖ν i x‖≤R ∧ ‖fderiv ℝ (ν i) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      ‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η := by
  obtain ⟨K,hK,buy⟩ := native_comparison_synthesis_one_jet (n:=n) (q:=q) B a R ha
  let assembly := nativePhysicalRowAssembly (q:=q) j
  let cost := ‖assembly‖*K
  have cn : 0≤cost := mul_nonneg assembly.opNorm_nonneg hK.le
  let δ := min 1 (min (a/6) (η/(2*(cost+1))))
  have hd : 0<δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have dOne : δ≤1 := min_le_left _ _
  have da : δ≤a/6 := (min_le_right _ _).trans (min_le_left _ _)
  have small : cost*δ<η := by
    have cap : δ≤η/(2*(cost+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have paid := (le_div_iff₀ (show 0<2*(cost+1) by positivity)).mp cap
    nlinarith only [paid,hd,cn,hη]
  refine ⟨δ,hd,dOne,da,?_⟩
  intro f fbar μ hμ hμOne O opened u rf ru frame strength ν rν normal x hx first
    oldSecond oldThird smallFirst smallSecond smallThird cols old updated oldReg
  have entries := buy f fbar μ δ hμ hμOne hd.le dOne da O opened rf ru ν rν normal x hx
    first oldSecond oldThird smallFirst smallSecond smallThird cols
  have whole := native_physical_rows_of_synthesis_one_jet j μ f fbar ν
    (fun i => ShapeResponse.transportedColumn f u μ (ν i)) x (K*δ)
    (mul_nonneg hK.le hd.le) entries
  have moved := native_transported_shape_columns f fbar μ hμ.ne' frame strength
  change (fun i => ShapeResponse.transportedColumn f u μ (ν i))=
    physicalShapeColumns (carrierTransportedFrame f fbar frame) strength at moved
  have movedAt (i : Fin q) : ShapeResponse.transportedColumn f u μ (ν i) =
      physicalShapeColumns (carrierTransportedFrame f fbar frame) strength i := congrFun moved i
  simp only [movedAt] at whole
  change DifferentiableAt ℝ (updated-old) x ∧ ‖updated x-old x‖≤‖assembly‖*(K*δ) ∧
    ‖fderiv ℝ (updated-old) x‖≤‖assembly‖*(K*δ) at whole
  have fee : ‖assembly‖*(K*δ)<η := by simpa only [cost,mul_assoc] using small
  have updatedReg : DifferentiableAt ℝ updated x := by
    simpa only [sub_add_cancel] using whole.1.add oldReg
  refine ⟨whole.2.1.trans_lt fee,?_⟩
  rw [← fderiv_sub updatedReg oldReg]
  exact whole.2.2.trans_lt fee

#print axioms nativeHeldReciprocal
#print axioms native_held_reciprocal_basis
#print axioms native_comparison_synthesis_one_jet
#print axioms nativePhysicalRowAssembly
#print axioms nativePhysicalRowAssembly_actual
#print axioms native_normal_synthesis_basis
#print axioms native_physical_rows_of_synthesis_one_jet
#print axioms native_transported_shape_columns
#print axioms native_comparison_row_sampling_radius

section Physical

variable {«ι» M : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace ((CriticalEmbedding.E n)) M] [IsManifold 𝓘(ℝ,(CriticalEmbedding.E n)) ∞ M]
local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

private theorem native_raw_stage_width_cap
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : {v : ℝ // 0<v}} {hs : (s:ℝ)≤1}
    {B : ℕ → TransferBlock} {metric : CriticalEmbedding.Reference.Draft.Metric n M}
    {Fstar : M→Y} {σ : ℝ} (r : ℕ) (mult K η : ℝ) (hm : 0<mult) (hK : 0≤K) (hη : 0<η) :
    let cap := fixedSourceThreshold (mult*(1+K)) (physicalFeedbackMargin r) (min 1 η)
    0<cap ∧ cap<1 ∧ ∀ (p : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard A c s hs B metric Fstar σ r p → (B r).ε=blockExponent r/2048 →
      p.amplitude≤cap → ∀ x : ℝ,blockExponent r≤x →
      let h := p.amplitude
      let β := p.width*h^(B r).ε
      let ell := Real.sqrt (h^x)
      let d := mult*ell
      0<d ∧ d≤β ∧ (1+K)*(d/β)≤min 1 η := by
  intro cap
  have hk : 0≤mult*(1+K) := mul_nonneg hm.le (by linarith)
  obtain ⟨pos,one,buy⟩ := fixedSourceThreshold_spec hk (physicalFeedbackMargin_pos r) (lt_min zero_lt_one hη)
  refine ⟨pos,one,?_⟩
  intro p std exp small x hx h β ell d
  have hh : 0<h := p.positive
  have hb : 0<β := mul_pos p.width_pos (Real.rpow_pos_of_pos hh _)
  have he : 0<ell := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hd : 0<d := mul_pos hm he
  have hβ : β=h^(p.incomingExponent+(B r).ε) := (Real.rpow_add hh _ _).symm
  have hroot : ell=h^(x/2) := by
    change Real.sqrt (h^x)=_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have ratio : ell/β≤h^(physicalFeedbackMargin r) := by
    rw [hroot,hβ,←Real.rpow_sub hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh p.small.le (by linarith only [std.feedback_margin exp,hx])
  have load := buy h 1 hh small zero_lt_one le_rfl 1 le_rfl (mult*(1+K)) hk le_rfl
  have weighted : (1+K)*(d/β)≤min 1 η := calc
    _ = (mult*(1+K))*(ell/β) := by dsimp only [d]; ring
    _ ≤ (mult*(1+K))*h^(physicalFeedbackMargin r) := mul_le_mul_of_nonneg_left ratio hk
    _ ≤ _ := by
      rw [mul_comm (mult*(1+K))]
      simpa only [one_mul,pow_one] using load
  have ratioOne : d/β≤1 := (le_mul_of_one_le_left (div_nonneg hd.le hb.le) (by linarith : 1≤1+K)).trans
    (weighted.trans (min_le_left _ _))
  exact ⟨hd,(div_le_one hb).mp ratioOne,weighted⟩

#print axioms native_raw_stage_width_cap


/-- A single finite-order price for the actual placed mean, purchased after
that mean and before the observing width. -/
private theorem native_placed_mean_observation_prices
    (A : BufferedScalarAtlas «ι» n M) (center : «ι» → X) (scale : {r : ℝ // 0 < r})
    (Pglobal : Convergence.QuarticMeanField n M) (m : ℕ) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ δ : ℝ, 0 ≤ δ →
      let cap := max p (∑ j : Fin (m+3), δ^j.val * p)
      ∀ i z, z ∈ A.observationSet center scale i →
        let obs := A.nativeCharts center scale i
        Endpoint.meanObservationPrice (Pglobal.field ∘ (obs.symm : X → M)) z m δ ≤ cap ∧
        Convergence.NativePacketBound obs z (m+2) δ Pglobal.field cap := by
  classical
  let obs := A.nativeCharts center scale
  let body := A.observationSet center scale
  let fieldAt := fun i => Pglobal.field ∘ ((obs i).symm : X → M)
  have compact (i : «ι») : IsCompact (body i) :=
    nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) (center i) scale
  have inside (i : «ι») : body i ⊆ (obs i).target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) (center i) scale
  have smoothAt (i : «ι») (z : X) (hz : z ∈ body i) : ContDiffAt ℝ ∞ (fieldAt i) z :=
    (Pglobal.smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (center i) scale) (inside i hz))).contDiffAt
  obtain ⟨p,hp,jet⟩ := Convergence.exists_compact_coefficient_jet_price body compact fieldAt smoothAt 0 (m+3)
  refine ⟨p,hp,?_⟩
  intro δ hδ cap i z hz
  have point : ‖fieldAt i z‖ ≤ p := by
    simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using jet i 0 (Nat.zero_le _) z hz
  have fee : Endpoint.meanObservationPrice (fieldAt i) z m δ ≤ cap := by
    apply max_le_max point
    apply Finset.sum_le_sum
    intro l _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ _)
    rw [norm_iteratedFDeriv_fderiv]
    simpa only [Nat.add_zero] using jet i (l.val+1) (by have hl := l.isLt; omega) z hz
  have measured := Endpoint.nativePacketBound_meanObservation Pglobal (obs i) z (inside i hz) m δ hδ
  exact ⟨fee,measured.1.trans fee,fun k hk => (measured.2 k hk).trans fee⟩

#print axioms native_placed_mean_observation_prices

private theorem sampled_displacement_all_orders (A : BufferedScalarAtlas «ι» n M)
    (t : ℝ) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0 ≤ Hu ∧ ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ b : ℝ), 0 < μ → 0 < b → b ≤ 1 → 2*b ≤ A.radius → ∀ (F W : M → Y)
      (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ («D» : SymmetricTensorSection (I := IM) (M := M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let f := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
      let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      let u := μ⁻¹ • (fbar-f)
      ∀ x ∈ A.observationSet c s i,
        (‖fderiv ℝ u x‖ ≤ t ∧ ‖ShapeResponse.rawHessian u x‖ ≤ t ∧ ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖ ≤ t) ∧
        ∀ k ≤ N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖ ≤ Hu := by
  obtain ⟨ρ,hρ,hρ1,raw⟩ := A.exists_common_lowPosition_radius (F := Y) ht
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro m N
  obtain ⟨C,hC,high⟩ := exists_smoothed_displacement_first_array_gain A m (N+1)
  refine ⟨max C t,hC.trans (le_max_left ..),?_⟩
  intro c s hs μ b hμ hb hb1 hbuf F W hW low «D» i pair Fbar f fbar u x hx
  let E := A.nativeCharts c s i
  let SW := A.smoothMap c s m b W
  let U := SW ∘ (E.symm : X → M)
  have smooth := A.smoothMap_contMDiff c s m b hW
  have reg : ContDiffAt ℝ ∞ U x := ((smooth _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
    (nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s hx))).contDiffAt
  have eq : pair.1 = SW := (A.smoothMap_eq_physical c s m hb W).symm
  have centered : u = U-fun _ ↦ U 0 := by
    change μ⁻¹ • (nativePosition (installedPosition F pair.1 ((s : ℝ)*μ) ∘ ((A.chart i).symm : X → M)) (c i) s -
      nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) = _
    rw [eq]
    funext y
    change μ⁻¹ • ((s : ℝ)⁻¹ • ((F (E.symm y)+((s : ℝ)*μ) • SW (E.symm y))-
      (F ((A.chart i).symm (c i))+((s : ℝ)*μ) • SW ((A.chart i).symm (c i))))-
      (s : ℝ)⁻¹ • (F (E.symm y)-F ((A.chart i).symm (c i)))) = U y-U 0
    have origin : E.symm (0 : X) = (A.chart i).symm (c i) := by
      change (A.chart i).symm (c i+(s : ℝ) • (0:X)) = _
      rw [smul_zero,add_zero]
    change _ = SW (E.symm y)-SW (E.symm (0:X))
    rw [origin,add_sub_add_comm,smul_add,add_sub_cancel_left,← smul_sub,
      smul_smul,smul_smul,← mul_inv_rev,inv_mul_cancel₀ (mul_ne_zero s.property.ne' hμ.ne'),one_smul]
  have jets (j : ℕ) (hj : 1 ≤ j) : iteratedFDeriv ℝ j u x = iteratedFDeriv ℝ j U x := by
    have sj : ContDiffAt ℝ j U x := reg.of_le (by simp)
    rw [centered,iteratedFDeriv_sub_apply sj contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (U 0),
      Pi.zero_apply,sub_zero]
  have li := (raw c s hs m b hb hbuf W hW low).2
  have lowTable := (A.lowPosition_norm_le_iff c s SW smooth ht.le).mp li.le
  have pay (j : ℕ) (hj : 1 ≤ j) (top : j ≤ 3) : ‖iteratedFDeriv ℝ j u x‖ ≤ t := by
    rw [jets j hj]
    exact lowTable i j top x hx
  have h₁ : ‖fderiv ℝ u x‖ ≤ t := by simpa only [norm_iteratedFDeriv_one] using pay 1 (by decide) (by decide)
  have bounds := ShapeResponse.raw_jet_norms u x
  have h₂ := bounds.1.le.trans (pay 2 (by decide) (by decide))
  have h₃ := bounds.2.le.trans (pay 3 (by decide) (by decide))
  refine ⟨⟨h₁,h₂,h₃⟩,?_⟩
  intro k hk
  cases k with
  | zero =>
    simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using h₂.trans (le_max_right C t)
  | succ l =>
    have gain := high c s hs b hb hb1 hbuf W hW (l+2) (by omega) (by omega) i x hx
    have H : ‖iteratedFDeriv ℝ (l+1) (ShapeResponse.rawHessian u) x‖ = ‖iteratedFDeriv ℝ (l+3) U x‖ := by
      simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv,jets (l+3) (by omega)]
    rw [H]
    have fee := (mul_le_mul_of_nonneg_left (low.trans hρ1) hC).trans_eq (mul_one C)
    simpa only [Nat.add_sub_cancel, Nat.succ_sub_one] using gain.trans (fee.trans (le_max_left C t))
-- This identity holds on the whole chart-coordinate type, so every
-- derivative field below is transported as a function, not at one point.
private theorem native_centered_position_eq
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0<r})
    (F : M → Eu (criticalDim n)) (i : «ι») :
    nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s =
      nativeReferenceMap A c s F i - fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) := by
  funext y
  exact smul_sub (s:ℝ)⁻¹ _ _

private theorem native_divided_displacement_first_eq
    (f fbar : Eu n → Eu (criticalDim n)) (v vbar : Eu (criticalDim n)) (μ : ℝ) :
    fderiv ℝ (μ⁻¹ • ((fbar-fun _ => vbar)-(f-fun _ => v))) =
      fderiv ℝ (μ⁻¹ • (fbar-f)) := by
  have centered : μ⁻¹ • ((fbar-fun _ => vbar)-(f-fun _ => v)) =
      fun y => (μ⁻¹ • (fbar-f)) y-μ⁻¹ • (vbar-v) := by
    funext y
    change μ⁻¹ • ((fbar y-vbar)-(f y-v))=μ⁻¹ • (fbar y-f y)-μ⁻¹ • (vbar-v)
    rw [←smul_sub]
    congr 1
    abel
  funext y
  rw [centered,fderiv_sub_const]

private theorem native_reference_smooth_on_chart
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0<r})
    (F : M → Eu (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F)
    (i : «ι») (O : Set (Eu n)) (inside : O⊆(A.nativeCharts c s i).target) :
    ContDiffOn ℝ ∞ (nativeReferenceMap A c s F i) O := by
  intro y hy
  have coordinate := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) (inside hy)
  exact (((hF.contMDiffAt.comp y coordinate).contDiffAt).const_smul ((s:ℝ)⁻¹)).contDiffWithinAt

-- First select the row tolerance, then use the original smoothed
-- displacement theorem to buy its actual low-position radius. The
-- resulting radius precedes the state, its amplitude and its width.
-- R remains an honest early material price: its old-map/column entries
-- below must be paid by that same material, not by a later compactness choice.
private theorem native_actual_state_row_sampling_radius
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (B a R η : ℝ) (ha : 0<a) (hη : 0<η) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤1 ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
      ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
      ∀ (F : M → Eu (criticalDim n)),
      ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
      ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤ρ →
      ∀ («D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let f := nativeReferenceMap A c s F i
      let fbar := nativeReferenceMap A c s Fbar i
      let u := μ⁻¹ • (fbar-f)
      ∀ (O : Set (Eu n)), IsOpen O → O⊆(A.nativeCharts c s i).target →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ k,ContDiffOn ℝ 1 (ν k) O) →
      (∀ k y,y∈O → ν k y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈A.observationSet c s i, x∈O → fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R →
      (∀ k,‖ν k x‖≤R ∧ ‖fderiv ℝ (ν k) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      (‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η) ∧
        ∀ k≤N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu := by
  obtain ⟨δ,hd,_,_,rowPrice⟩ := native_comparison_row_sampling_radius
    (q:=q) j B a R η ha hη
  obtain ⟨ρ,hρ,hρOne,orderPrice⟩ := sampled_displacement_all_orders A δ hd
  refine ⟨ρ,hρ,hρOne,?_⟩
  intro m N
  obtain ⟨Hu,hHu,samplePrice⟩ := orderPrice m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs μ b hμ hμOne hb hbOne hbuf F hF p low «D» i pair Fbar f fbar u O opened inside
    frame strength ν regular normal x hx xO first oldSecond oldThird cols old updated oldReg
  have hFbar : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fbar :=
    physicalComparison_contMDiff A s μ m b F p.position hF p.smooth «D»
  have rf : ContDiffOn ℝ ∞ f O := native_reference_smooth_on_chart A c s F hF i O inside
  have rb : ContDiffOn ℝ ∞ fbar O := native_reference_smooth_on_chart A c s Fbar hFbar i O inside
  have ru : ContDiffOn ℝ ∞ u O := (rb.sub rf).const_smul μ⁻¹
  let f₀ := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let fb₀ := nativePosition (Fbar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let u₀ := μ⁻¹ • (fb₀-f₀)
  have oldCenter : f₀=f-fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s F i
  have newCenter : fb₀=fbar-fun _ => (s:ℝ)⁻¹ • Fbar ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s Fbar i
  have firstEq : fderiv ℝ u₀=fderiv ℝ u := by
    dsimp only [u₀]
    rw [oldCenter,newCenter]
    exact native_divided_displacement_first_eq f fbar _ _ μ
  have hessianEq : ShapeResponse.rawHessian u₀=ShapeResponse.rawHessian u := by
    unfold ShapeResponse.rawHessian
    rw [firstEq]
  have sampled := samplePrice c s hs μ b hμ hb hbOne hbuf F p.position p.smooth low «D» i x hx
  change (‖fderiv ℝ u₀ x‖≤δ ∧ ‖ShapeResponse.rawHessian u₀ x‖≤δ ∧
    ‖fderiv ℝ (ShapeResponse.rawHessian u₀) x‖≤δ) ∧
    (∀ k≤N,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u₀) x‖≤Hu) at sampled
  rw [firstEq,hessianEq] at sampled
  refine ⟨?_,sampled.2⟩
  exact rowPrice f fbar μ hμ hμOne O opened (rf.of_le (by simp)) (ru.of_le (by simp))
    frame strength regular normal x xO first oldSecond oldThird
    sampled.1.1 sampled.1.2.1 sampled.1.2.2 cols oldReg

-- Consume the same low-class purchase already used by the installation.
-- Its constants are retained; the only new choice is a smaller positive
-- radius, still before all subsequent states, widths and references.
/-- The original low-class book and the actual terminal material prices
select one positive low radius before every smoothing and derivative order.
The same state and demand give the comparison class, the complete physical
row and its true first derivative, at every original observed point. -/
theorem exists_same_low_class_shape_sampling
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (L α ρ₀ R η : ℝ) (hα : 0<α) (hρ₀ : 0<ρ₀) (hρ₀One : ρ₀≤1)
    (book : UniformPhysicalComparisonLowJets g A (1/2) L α ρ₀)
    (oneR : 1≤R) (hη : 0<η) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤ρ₀ ∧ ρ≤1 ∧
      ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
      ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
      ∀ (F : M → Eu (criticalDim n)),
      ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
      (∀ x v,|originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c s (1/2) F →
      ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤ρ →
      ∀ («D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)),
      PhysicalComparisonLowJets A c s m b μ L α F p.position «D» ∧
      ∀ (i : «ι»),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let f := nativeReferenceMap A c s F i
      let fbar := nativeReferenceMap A c s Fbar i
      let u := μ⁻¹ • (fbar-f)
      ∀ (O : Set (Eu n)), IsOpen O → O⊆(A.nativeCharts c s i).target →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ k,ContDiffOn ℝ 1 (ν k) O) →
      (∀ k y,y∈O → ν k y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈A.observationSet c s i, x∈O →
      (∀ k,‖ν k x‖≤R ∧ ‖fderiv ℝ (ν k) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      (‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η) ∧
        ∀ k≤N,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu := by
  obtain ⟨ρ₁,hρ₁,_,orderBuy⟩ := native_actual_state_row_sampling_radius
    (q:=q) A j L α R η hα hη
  let ρ := min ρ₀ ρ₁
  have ρpos : 0<ρ := lt_min hρ₀ hρ₁
  have ρold : ρ≤ρ₀ := min_le_left _ _
  have ρnew : ρ≤ρ₁ := min_le_right _ _
  refine ⟨ρ,ρpos,ρold,ρold.trans hρ₀One,?_⟩
  intro m N
  obtain ⟨Hu,hHu,buy⟩ := orderBuy m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs μ b hμ hμOne hb hbOne hbuf F hF relative source p low «D»
  have physical := book F hF relative c s hs source μ hμ hμOne
    p.position p.smooth (low.trans ρold) m b hb hbuf «D»
  refine ⟨physical,?_⟩
  intro i pair Fbar f fbar u O opened inside frame strength ν regular normal x hx xO cols old updated oldReg
  let fc := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered : fc=f-fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s F i
  have df : fderiv ℝ fc=fderiv ℝ f := by
    funext y
    rw [centered]
    change fderiv ℝ (fun z => f z - (s:ℝ)⁻¹ • F ((A.chart i).symm (c i))) y = _
    rw [fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc=ShapeResponse.rawHessian f := congrArg (fderiv ℝ) df
  have first : fderiv ℝ f x∈firstJets L α := by
    have raw := physical.referenceFirst i x hx
    change fderiv ℝ fc x∈firstJets L α at raw
    simpa only [df] using raw
  have rawNorms := ShapeResponse.raw_jet_norms fc x
  have oldJets := source i x hx
  have halfR : (1:ℝ)/2≤R := (by norm_num : (1:ℝ)/2≤1).trans oneR
  have two : ‖ShapeResponse.rawHessian f x‖≤R := by
    rw [←ddf]
    exact rawNorms.1.le.trans (oldJets.1.trans halfR)
  have three : ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R := by
    rw [←ddf]
    exact rawNorms.2.le.trans (oldJets.2.trans halfR)
  exact buy c s hs μ b hμ hμOne hb hbOne hbuf F hF p (low.trans ρnew) «D» i
    O opened inside frame strength regular normal x hx xO first two three cols oldReg


end Physical

section PerformedReferenceMaterials

universe vMat uMat
variable {J m : ℕ} {M : Type uMat} {«ι» : Type vMat}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]

/-- The same applied last waveform and its already purchased frame budget
pay the old map and all physical columns on the original samples. The
reference's absolute second and third rows are those of the performed history. -/
theorem performed_reference_material_rows
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {v : ℝ // 0 < v})
    (F : ℕ → M → E (criticalDim n)) (i : «ι») {z : E n}
    {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M} {sl : ℕ → ℝ}
    {T : TerminalFourierData Reg Res Mode (E n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (E n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data mat hist sh J q m
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    {F₀ E₀ Vr R : ℝ} (ops : TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr)
    (one : 1 ≤ J) (oneR : 1 ≤ R) (readerR : Vr ≤ R)
    (low : NativeReferenceSecondThird A c s (1/2) (F (m+1)))
    (O Z : Set (E n)) (observed : Z ⊆ A.observationSet c s i)
    (dom : MapsTo (fun y ↦ lastWaveOffset app.window.center (c i) s + y) O app.window.domain)
    (seen : MapsTo (fun y ↦ lastWaveOffset app.window.center (c i) s + y) Z app.window.observations) :
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s + y
    let f := nativeReferenceMap A c s (F (m+1)) i
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    let ν := physicalShapeColumns frame strength
    (∀ x ∈ Z, ‖ShapeResponse.rawHessian f x‖ ≤ R ∧ ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ R) ∧
    (∀ j, ContDiffOn ℝ ∞ (ν j) O) ∧
    (∀ j, ∀ x ∈ O, ν j x ∈ firstJetNormal (fderiv ℝ f x)) ∧
    ∀ j, ∀ x ∈ Z, ‖ν j x‖ ≤ R ∧ ‖fderiv ℝ (ν j) x‖ ≤ R := by
  classical
  intro shift f frame strength ν
  let fc := nativePosition (F (m+1) ∘ ((A.chart i).symm : E n → M)) (c i) s
  let off := (s : ℝ)⁻¹ • F (m+1) ((A.chart i).symm (c i))
  have centered : fc = fun y ↦ f y - off := by funext y; exact smul_sub _ _ _
  have df : fderiv ℝ fc = fderiv ℝ f := by funext x; rw [centered, fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc = ShapeResponse.rawHessian f :=
    congrArg (fderiv ℝ) df
  have dShift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have col := terminal_carrier_column_budget app.window app.frame J app.shape.valid.μ_pos
    app.shape.valid.openDomain app.shape.valid.observed ops.reader
  obtain ⟨_, _, arrays⟩ := lastWave_native_arrays app
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have jet := low i x (observed hx)
    have norms := ShapeResponse.raw_jet_norms fc x
    have halfR : (1:ℝ)/2 ≤ R := (by norm_num : (1:ℝ)/2 ≤ 1).trans oneR
    simpa only [ddf] using And.intro (norms.1.le.trans (jet.1.trans halfR))
      (norms.2.le.trans (jet.2.trans halfR))
  · intro j
    exact (ops.frameReg.comp dShift.contDiffOn dom).clm_apply
      ((ops.strengthReg.comp dShift.contDiffOn dom).clm_apply contDiffOn_const)
  · intro j x hx
    rw [← df, (arrays x (dom hx)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) (shift x))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro j x hx
    let v := terminalCarrierColumn app.window app.frame j
    have h₀ := (col j).2.2 0 (Nat.zero_le _) (shift x) (seen hx)
    have h₁ := (col j).2.2 1 one (shift x) (seen hx)
    change ‖v (shift x)‖ ≤ R ∧ ‖fderiv ℝ (fun y ↦ v (lastWaveOffset app.window.center (c i) s + y)) x‖ ≤ R
    rw [fderiv_comp_add_left]
    constructor
    · apply le_trans _ readerR
      simpa only [DonorGramJets.nativeScale, one_pow, one_mul, norm_iteratedFDeriv_zero] using h₀
    · apply le_trans _ readerR
      simpa only [DonorGramJets.nativeScale, one_pow, one_mul, norm_iteratedFDeriv_one] using h₁

end PerformedReferenceMaterials

#print axioms sampled_displacement_all_orders
#print axioms native_centered_position_eq
#print axioms native_divided_displacement_first_eq
#print axioms native_reference_smooth_on_chart
#print axioms native_actual_state_row_sampling_radius
#print axioms exists_same_low_class_shape_sampling
#print axioms performed_reference_material_rows

end CriticalEmbedding.Installation.TerminalSampledShape
end
