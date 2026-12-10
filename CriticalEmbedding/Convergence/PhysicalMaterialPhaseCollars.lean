import CriticalEmbedding.Convergence.PhysicalMaterialCenterReadings
import CriticalEmbedding.Endpoint.GaussianSourcePlacement

/-!
# Fixed phase collars for Gaussian marks

The closed material windows are chosen on the original manifold. Enlarge
each of them inside its source chart before choosing the Gaussian marks.
The enlarged windows give one native receiver radius and one transition
price at every prescribed finite order, uniformly in the later atlas scale
and chart centers. A phase extended from this common compact window agrees
with the original affine phase throughout the receiver collar.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers NewBatch09 CriticalEmbedding.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
@[reducible] private local instance pmcChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance pmcChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance pmcFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])
variable {κ «ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M] [Fintype «ι»]
local notation "X" => E n
local notation "Pos" => {v : ℝ // 0 < v}
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- A physical collar shared by every mode whose original support lies
in a specified closed source window. -/
structure MaterialPhaseCollar (A : BufferedScalarAtlas «ι» n M) (window : «ι» → Set M) where
  body : «ι» → Set M
  compact : ∀ i, IsCompact (body i)
  protects : ∀ i, window i ⊆ interior (body i)
  inChart : ∀ i, body i ⊆ (A.chart i).source
  radius : Pos
  reach : ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ a i y, y ∈ A.observationSet c s i →
    (A.nativeCharts c s i).symm y ∈ window a → ∀ z, dist z y ≤ radius →
      z ∈ (A.nativeCharts c s i).target ∧ (A.nativeCharts c s i).symm z ∈ interior (body a)

theorem exists_materialPhaseCollar (A : BufferedScalarAtlas «ι» n M) (window : «ι» → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (A.chart i).source) :
    Nonempty (MaterialPhaseCollar A window) := by
  classical
  choose body compact pad room using fun a ↦
    exists_compact_between (closed a).isCompact (A.chart a).open_source (inside a)
  let K (a i : «ι») := (A.chart i) '' (A.observationBody i ∩ window a)
  let U (a i : «ι») := (A.chart i).target ∩ ((A.chart i).symm ⁻¹' interior (body a))
  have ck (a i : «ι») : IsCompact (K a i) :=
    ((A.compact_observationBody i).inter_right (closed a)).image_of_continuousOn
      ((A.chart i).continuousOn.mono (fun _ hx ↦ A.observationBody_subset_source i hx.1))
  have ou (a i : «ι») : IsOpen (U a i) := (A.chart i).isOpen_inter_preimage_symm isOpen_interior
  have inner (a i : «ι») : K a i ⊆ U a i := by
    rintro _ ⟨p,⟨ob,win⟩,rfl⟩
    have psrc := A.observationBody_subset_source i ob
    exact ⟨(A.chart i).map_source psrc,by
      change (A.chart i).symm ((A.chart i) p) ∈ interior (body a)
      rw [(A.chart i).left_inv psrc]
      exact pad a win⟩
  choose d hd collar using fun p : «ι» × «ι» ↦
    (ck p.1 p.2).exists_thickening_subset_open (ou p.1 p.2) (inner p.1 p.2)
  have «near» : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p, t < d p :=
    eventually_all.2 fun p ↦ (eventually_lt_nhds (hd p)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,lt⟩ := (pos.and «near»).exists
  refine ⟨⟨body,compact,pad,room,⟨t,ht⟩,?_⟩⟩
  intro c s hs a i y obs hit z distZY
  let py := c i+(s:ℝ) • y
  let pz := c i+(s:ℝ) • z
  have raw : py ∈ tsupport (A.cutoff i) := by
    change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at obs
    rwa [nativeOuterCutoff_tsupport] at obs
  have target := A.supportCutoff i raw
  have old : py ∈ K a i := ⟨(A.chart i).symm py,⟨⟨py,raw,rfl⟩,hit⟩,(A.chart i).right_inv target⟩
  have distXY : dist pz py ≤ t := by
    have identity : pz-py = (s:ℝ) • (z-y) := by
      dsimp only [pz,py]
      rw [smul_sub]
      abel
    rw [dist_eq_norm,identity,norm_smul,Real.norm_eq_abs,abs_of_pos s.2,← dist_eq_norm]
    exact ((mul_le_mul_of_nonneg_right hs dist_nonneg).trans_eq (one_mul _)).trans distZY
  have safe := collar (a,i) (mem_thickening_iff.mpr ⟨py,old,distXY.trans_lt (lt (a,i))⟩)
  refine ⟨?_,safe.2⟩
  exact safe.1

namespace MaterialPhaseCollar
variable {A : BufferedScalarAtlas «ι» n M} {window : «ι» → Set M} (P : MaterialPhaseCollar A window)

/-- Access to positive-order transition prices on the enlarged source body
requires membership only in that body and in the original observer window. -/
theorem exists_transition_prices (N : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ a i z, z ∈ A.observationSet c s i →
      (A.nativeCharts c s i).symm z ∈ P.body a → ∀ k, 1 ≤ k → k ≤ N+1 →
      ‖iteratedFDeriv ℝ k ((A.nativeCharts c s a : M → X) ∘ ((A.nativeCharts c s i).symm : X → M)) z‖ ≤ T^k :=
  A.exists_packet_transition_price P.body (fun a ↦ (P.compact a).isClosed) P.inChart N

/-- The compact body on which a later scalar must agree is the entire
preselected physical collar, written in that letter's own native chart. -/
def localAffine (c : «ι» → X) (s : Pos) (a : «ι») (ξ : StrongDual ℝ X) (offset : ℝ) : LocalMaterialPhase n M where
  chart := A.nativeCharts c s a
  smoothChart := nativeChart_mem_maximalAtlas (A.smoothChart a) (c a) s
  domain := (A.nativeCharts c s a).target
  openDomain := (A.nativeCharts c s a).open_target
  inChart := Subset.rfl
  body := A.nativeCharts c s a '' P.body a
  compactBody := (P.compact a).image_of_continuousOn ((A.nativeCharts c s a).continuousOn.mono (P.inChart a))
  bodyIn := by
    rintro _ ⟨p,hp,rfl⟩
    exact (A.nativeCharts c s a).map_source (P.inChart a hp)
  phase := fun y ↦ ξ y+offset
  regular := (ξ.contDiff.add contDiff_const).contDiffOn

/-- One smooth vector of physical chart coordinates, chosen once on the
fixed chart. All later frequencies, origins and scales act on this same
vector. The cutoff in its construction does not depend on a material mark. -/
structure SharedCoordinates (a : «ι») where
  map : M → X
  smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ map
  region : Set M
  openRegion : IsOpen region
  inSource : region ⊆ (A.chart a).source
  covers : P.body a ⊆ region
  agrees : EqOn map (A.chart a) region

theorem nonempty_sharedCoordinates (a : «ι») : Nonempty (P.SharedCoordinates a) := by
  let e := A.chart a
  let K := e '' P.body a
  have ck : IsCompact K := (P.compact a).image_of_continuousOn (e.continuousOn.mono (P.inChart a))
  have inside : K ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (P.inChart a hx)
  obtain ⟨θ,O,smooth,compact,support,_,openO,contains,oneO⟩ :=
    exists_buffer_cutoff ck e.open_target inside
  let vel : X → X := fun y ↦ θ y • y
  have regular : ContDiff ℝ ∞ vel := smooth.smul contDiff_id
  have supp : tsupport vel ⊆ tsupport θ := tsupport_smul_subset_left θ id
  have compactW := compact.image_of_continuousOn (e.symm.continuousOn.mono support)
  have invIn : e.symm '' tsupport θ ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (support hy)
  have closedIn : closure (e.symm '' tsupport θ) ⊆ e.source := by
    rw [compactW.isClosed.closure_eq]
    exact invIn
  have global := NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer e (A.smoothChart a) vel
    regular.contDiffOn supp closedIn
  refine ⟨⟨e.source.indicator (vel ∘ (e : M → X)),global.1,e.source ∩ e ⁻¹' O,
    e.symm.isOpen_inter_preimage_symm openO,inter_subset_left,?_,?_⟩⟩
  · intro p hp
    exact ⟨P.inChart a hp,contains ⟨p,hp,rfl⟩⟩
  · intro p hp
    simp only [Set.indicator_of_mem hp.1,Function.comp_apply,vel,oneO hp.2,one_smul] <;> rfl

def coordinates (a : «ι») : P.SharedCoordinates a := Classical.choice (P.nonempty_sharedCoordinates a)

/-- All coefficient choices following the fixed collar use the previously
chosen physical coordinates, even when the native scale changes. -/
def affine (c : «ι» → X) (s : Pos) (a : «ι») (ξ : StrongDual ℝ X) (offset : ℝ) :
    MaterialPhaseExtension (P.localAffine c s a ξ offset) := by
  let R := P.coordinates a
  let e := A.nativeCharts c s a
  let angle : X → ℝ := fun y ↦ ξ ((s:ℝ)⁻¹ • (y-c a))+offset
  have smooth : ContDiff ℝ ∞ angle :=
    (ξ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (s:ℝ)⁻¹)).add contDiff_const
  refine ⟨angle ∘ R.map,smooth.contMDiff.comp R.smooth,(isClosed_tsupport _).isCompact,
    e.target ∩ e.symm ⁻¹' R.region,e.isOpen_inter_preimage_symm R.openRegion,?_,inter_subset_left,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hs : p ∈ e.source := P.inChart a hp
    refine ⟨e.map_source hs,?_⟩
    change e.symm (e p) ∈ R.region
    rw [e.left_inv hs]
    exact R.covers hp
  · intro z hz
    change ξ ((s:ℝ)⁻¹ • (R.map (e.symm z)-c a))+offset = ξ z+offset
    rw [R.agrees hz.2]
    change ξ (e (e.symm z))+offset = ξ z+offset
    rw [e.right_inv hz.1]

theorem affine_germ (c : «ι» → X) (s : Pos) (a i : «ι») (ξ : StrongDual ℝ X) (offset : ℝ) (z : X)
    (hz : z ∈ (A.nativeCharts c s i).target) (hit : (A.nativeCharts c s i).symm z ∈ P.body a) :
    (P.affine c s a ξ offset).phase ∘ ((A.nativeCharts c s i).symm : X → M) =ᶠ[𝓝 z]
      materialAffinePhase A c s a ξ offset ∘ ((A.nativeCharts c s i).symm : X → M) :=
  ((P.affine c s a ξ offset).observed_germ (A.nativeCharts c s i) hz (P.inChart a hit)
    ⟨_,hit,rfl⟩).symm

/-- Each selected letter can have its own witness inside the same receiver
cell. A single purchased diameter then gives all its phase germs on the
whole closed receiver ball. -/
theorem affine_germs_on_ball (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (i : «ι») (label : κ →₀ ℤ) (o : X) (r : ℝ) (diam : 2*r ≤ P.radius)
    (src : κ → «ι») (ξ : κ → StrongDual ℝ X) (offset : κ → ℝ)
    (witness : ∀ k ∈ label.support, ∃ y ∈ closedBall o r, y ∈ A.observationSet c s i ∧
      (A.nativeCharts c s i).symm y ∈ window (src k)) :
    ∀ z ∈ closedBall o r, ∀ k ∈ label.support,
      (A.nativeCharts c s i).symm z ∈ P.body (src k) ∧
      (P.affine c s (src k) (ξ k) (offset k)).phase ∘ ((A.nativeCharts c s i).symm : X → M) =ᶠ[𝓝 z]
        materialAffinePhase A c s (src k) (ξ k) (offset k) ∘ ((A.nativeCharts c s i).symm : X → M) := by
  intro z hz k hk
  obtain ⟨y,hy,obs,hit⟩ := witness k hk
  have dzy : dist z y ≤ (P.radius:ℝ) := calc
    _ ≤ dist z o+dist o y := dist_triangle ..
    _ = dist z o+dist y o := by rw [dist_comm o y]
    _ ≤ r+r := add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_closedBall.mp hy)
    _ ≤ _ := by linarith only [diam]
  have «near» := P.reach c s hs (src k) i y obs hit z dzy
  exact ⟨interior_subset «near».2,P.affine_germ c s (src k) i (ξ k) (offset k) z «near».1 (interior_subset «near».2)⟩

end MaterialPhaseCollar

section Derivatives
variable {A : BufferedScalarAtlas «ι» n M} {window : «ι» → Set M} (P : MaterialPhaseCollar A window)

/-- Pay the complete affine phase tables at the already acquired finite
transition price on P.body. The closed inner partition supports play no
role in this derivative formula. -/
theorem MaterialPhaseCollar.affine_phase_tables (N : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ a i z,
      z ∈ A.observationSet c s i → (A.nativeCharts c s i).symm z ∈ P.body a →
      ∀ (ξ : StrongDual ℝ X) (offset : ℝ),
        let tr := (A.nativeCharts c s a : M → X) ∘ ((A.nativeCharts c s i).symm : X → M)
        let phase := (P.affine c s a ξ offset).phase ∘ ((A.nativeCharts c s i).symm : X → M)
        fderiv ℝ phase z = ξ.comp (fderiv ℝ tr z) ∧
        ∀ k, 1 ≤ k → k ≤ N+1 →
          iteratedFDeriv ℝ k phase z = ξ.compContinuousMultilinearMap (iteratedFDeriv ℝ k tr z) ∧
          ‖iteratedFDeriv ℝ k phase z‖ ≤ ‖ξ‖*T^k := by
  obtain ⟨T,hT,table⟩ := P.exists_transition_prices N
  refine ⟨T,hT,?_⟩
  intro c s hs a i z obs body ξ offset tr phase
  have hz : z ∈ (A.nativeCharts c s i).target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s obs
  have hit : (A.nativeCharts c s i).symm z ∈ (A.nativeCharts c s a).source := P.inChart a body
  have trReg : ContDiffAt ℝ ∞ tr z :=
    (maximalTransition_contDiffOn (nativeChart_mem_maximalAtlas (A.smoothChart a) (c a) s)
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)).contDiffAt
      (((A.nativeCharts c s i).isOpen_inter_preimage_symm (A.nativeCharts c s a).open_source).mem_nhds ⟨hz,hit⟩)
  have localGerm := P.affine_germ c s a i ξ offset z hz body
  refine ⟨localGerm.fderiv_eq.trans (materialAffinePhase_center_reading A c s i a ξ offset z hz hit),?_⟩
  intro k hk kN
  have eq : iteratedFDeriv ℝ k phase z = ξ.compContinuousMultilinearMap (iteratedFDeriv ℝ k tr z) := by
    rw [(localGerm.iteratedFDeriv ℝ k).eq_of_nhds]
    change iteratedFDeriv ℝ k (((ξ : X → ℝ) ∘ tr) + fun _ ↦ offset) z = _
    have linear : ContDiffAt ℝ k ((ξ : X → ℝ) ∘ tr) z :=
      (ξ.contDiff.contDiffAt.comp z trReg).of_le (by simp)
    rw [iteratedFDeriv_add_apply linear contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : k ≠ 0) offset,
      Pi.zero_apply,add_zero,ξ.iteratedFDeriv_comp_left trReg (by simp)]
  exact ⟨eq,by
    rw [eq]
    exact (ξ.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (table c s hs a i z obs body k hk kN) (norm_nonneg _))⟩

/-- Use only one support witness for each actual letter, plus the already
funded native diameter. The estimates give the exact first, Hessian and
weighted higher rows consumed by the grid word producer. -/
theorem MaterialPhaseCollar.exists_word_phase_tables (N : ℕ) (N₁ : 1 ≤ N) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (c : «ι» → X) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ (i : «ι») (label : κ →₀ ℤ) (o : X) (r : ℝ), 2*r ≤ P.radius →
      closedBall o r ⊆ A.observationSet c s i →
      ∀ (src : κ → «ι») (letter : κ → StrongDual ℝ X) (offset : κ → ℝ) (price : ℝ≥0),
      (∀ k ∈ label.support, ‖letter k‖ ≤ price) →
      (∀ k ∈ label.support, ∃ y ∈ closedBall o r, y ∈ A.observationSet c s i ∧
        (A.nativeCharts c s i).symm y ∈ window (src k)) →
      ∀ ell Δ : ℝ, 0 ≤ ell → ell ≤ 1 → ell ≤ Δ →
      let ob := A.nativeCharts c s i
      let phase := fun k ↦ (P.affine c s (src k) (letter k) (offset k)).phase ∘ (ob.symm : X → M)
      ∀ z ∈ closedBall o r, ∀ k ∈ label.support,
        fderiv ℝ (phase k) z = (letter k).comp
          (fderiv ℝ ((A.nativeCharts c s (src k) : M → X) ∘ (ob.symm : X → M)) z) ∧
        ‖fderiv ℝ (phase k) z‖ ≤ (price:ℝ)*T ∧ ‖iteratedFDeriv ℝ 2 (phase k) z‖ ≤ (price:ℝ)*T^2 ∧
        ∀ v, 1 ≤ v → v ≤ N → ell^v*‖iteratedFDeriv ℝ (v+1) (phase k) z‖ ≤ (price:ℝ)*T^(N+1)*Δ := by
  obtain ⟨T,hT,table⟩ := P.affine_phase_tables N
  refine ⟨T,hT,?_⟩
  intro c s hs i label o r diam seen src letter offset price paid witness ell Δ e0 e1 eΔ ob phase z hz k hk
  have whereAt := P.affine_germs_on_ball c s hs i label o r diam src letter offset witness z hz k hk
  have original := table c s hs (src k) i z (seen hz) whereAt.1 (letter k) (offset k)
  have bound (j : ℕ) (hj : 1 ≤ j) (jN : j ≤ N+1) : ‖iteratedFDeriv ℝ j (phase k) z‖ ≤ (price:ℝ)*T^j :=
    ((original.2 j hj jN).2).trans (mul_le_mul_of_nonneg_right (paid k hk) (pow_nonneg (zero_le_one.trans hT) _))
  refine ⟨original.1,by simpa only [norm_iteratedFDeriv_one,pow_one] using bound 1 le_rfl (by omega),
    bound 2 (by omega) (by omega),?_⟩
  intro v hv vN
  have ev : ell^v ≤ Δ := (by simpa only [pow_one] using pow_le_pow_of_le_one e0 e1 hv : ell^v ≤ ell).trans eΔ
  have all := (bound (v+1) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (Nat.add_le_add_right vN 1)) price.2)
  exact (mul_le_mul ev all (norm_nonneg _) (e0.trans eΔ)).trans_eq (mul_comm _ _)

end Derivatives

section Gaussian
local notation "Key" => (ℕ ⊕ ℕ)
variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} (P : MaterialPhaseCollar base.atlas base.window)
  («D» : FixedGaussianMaterial base)

/-- The mark's frequency and placement center give the physical affine
constant. Only the scalar extension body is enlarged. -/
abbrev FixedGaussianMaterial.collaredPhase :=
  (P.affine base.center base.scale «D».source «D».frequency (-(«D».frequency «D».center))).phase

/-- On the original compact body the old phase and the collared phase
give exactly the same global scalar germ in the original native chart. -/
theorem FixedGaussianMaterial.collared_phase_germ (z : X) (hz : z ∈ «D».body) :
    «D».extension.phase ∘ («D».chart.symm : X → M) =ᶠ[𝓝 z]
      «D».collaredPhase P ∘ («D».chart.symm : X → M) := by
  have target := «D».target hz
  have mem : «D».chart.symm z ∈ P.body «D».source := interior_subset
    (P.protects «D».source («D».window ⟨z,hz,rfl⟩))
  have same := P.affine_germ base.center base.scale «D».source «D».source «D».frequency (-(«D».frequency «D».center)) z target mem
  apply («D».extension.body_germ hz).symm.trans
  apply EventuallyEq.trans _ same.symm
  filter_upwards [«D».chart.open_target.mem_nhds target] with y hy
  change «D».frequency (y-«D».center) = «D».frequency («D».chart («D».chart.symm y)) + -«D».frequency «D».center
  rw [«D».chart.right_inv hy,map_sub,sub_eq_add_neg]

theorem FixedGaussianMaterial.collared_phase_jets (z : X) (hz : z ∈ «D».body) (k : ℕ) :
    iteratedFDeriv ℝ k («D».extension.phase ∘ («D».chart.symm : X → M)) z =
      iteratedFDeriv ℝ k («D».collaredPhase P ∘ («D».chart.symm : X → M)) z :=
  ((«D».collared_phase_germ P z hz).iteratedFDeriv ℝ k).eq_of_nhds

/-- Both original Gaussian fields and the exact wavelength are read through
the same replacement phase at every physical support point. -/
theorem FixedGaussianMaterial.collared_carrier_on_support (x : M)
    (hx : x ∈ tsupport («D».onManifold «D».nativeReal) ∪ tsupport («D».onManifold «D».nativeImag)) :
    Complex.exp (Complex.I*((«D».extension.phase x/(«D».width:ℝ)^2:ℝ):ℂ)) =
      Complex.exp (Complex.I*((«D».collaredPhase P x/(«D».width:ℝ)^2:ℝ):ℂ)) := by
  have point : x ∈ «D».chart.symm '' «D».body :=
    hx.elim (fun h ↦ «D».real_spec.2.1 h) (fun h ↦ «D».imag_spec.2.1 h)
  obtain ⟨z,hz,rfl⟩ := point
  exact congrArg (fun t : ℝ ↦ Complex.exp (Complex.I*((t/(«D».width:ℝ)^2:ℝ):ℂ)))
    ((«D».collared_phase_germ P z hz).eq_of_nhds)

/-- Use the chart and the original two position germs of C's chosen positive
width, center and angular mark. The same Gaussian source-tube test places
the physical sample in the preselected source window. Thus any receiving
chart whose actual observation represents this sample obtains a whole
fixed-radius neighborhood of the true affine scalar phase. -/
theorem gaussianSourcePlan_collared_observation {Ω : Type*} {G : CenteredGaussianMenu Ω n}
    {a : «ι»} {K W : Set X} {ρ : ℝ → ℝ} (plan : GaussianSourcePlan G base a K W ρ)
    {d : ℝ} (hd : d ∈ Ioc 0 plan.cap) {x : X} (hx : x ∈ plan.tube.centerWindow)
    (θ : Ω) {y : X} (hy : y ∈ W) :
    let B := plan.selected d hd x hx θ
    let m := G.mark θ (d,x)
    let c := m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true
    let z₀ := x+d • y
    let p := (base.chart a).symm z₀
    p ∈ base.window a ∧
    (((plan.family d x).realPosition θ) ∘ ((base.chart a).symm : X → M)) =ᶠ[𝓝 z₀]
      GaussianPrimary.realPosition m.frequency (c false (ρ d)) (c true (ρ d)) x d ∧
    (((plan.family d x).imagPosition θ) ∘ ((base.chart a).symm : X → M)) =ᶠ[𝓝 z₀]
      GaussianPrimary.imagPosition m.frequency (c false (ρ d)) (c true (ρ d)) x d ∧
    ∀ (i : «ι») (v : X), v ∈ base.obs i → (base.chart i).symm v = p →
    ∀ z, dist z v ≤ P.radius →
      B.collaredPhase P ∘ ((base.chart i).symm : X → M) =ᶠ[𝓝 z]
        (fun t ↦ m.frequency (base.chart a ((base.chart i).symm t)-x)) := by
  intro B m c z₀ p
  have small : |d| ≤ plan.tube.cap := by
    rw [abs_of_pos hd.1]
    exact hd.2.trans plan.observeScale
  have original := interior_subset (plan.tube.flight d small x hx y (Or.inr hy))
  have inWindow : p ∈ base.window a := original.2
  have fields := plan.family_chart_germs hd hx θ (plan.observed hx hy hd)
  refine ⟨inWindow,fields.1,fields.2,?_⟩
  intro i v obs origin z «near»
  have body := P.reach base.center base.scale base.smallScale a i v obs (by rw [origin]; exact inWindow) z «near»
  have agree := P.affine_germ base.center base.scale a i m.frequency (-m.frequency x) z body.1 (interior_subset body.2)
  apply agree.trans
  exact Eventually.of_forall fun t ↦ by
    change m.frequency (base.chart a ((base.chart i).symm t)) + -m.frequency x =
      m.frequency (base.chart a ((base.chart i).symm t)-x)
    rw [map_sub,sub_eq_add_neg]

/-- The very same marked positions supplied to the spectral law have the
old scalar carrier on their joint support. This applies even when the
selected real or imaginary field is identically zero. -/
theorem gaussianSourcePlan_original_carrier {Ω : Type*} {G : CenteredGaussianMenu Ω n}
    {a : «ι»} {K W : Set X} {ρ : ℝ → ℝ} (plan : GaussianSourcePlan G base a K W ρ)
    {d : ℝ} (hd : d ∈ Ioc 0 plan.cap) {x : X} (hx : x ∈ plan.tube.centerWindow)
    (θ : Ω) :
    let B := plan.selected d hd x hx θ
    ∀ z ∈ tsupport ((plan.family d x).realPosition θ) ∪ tsupport ((plan.family d x).imagPosition θ),
      Complex.exp (Complex.I*((B.extension.phase z/d^2:ℝ):ℂ)) =
        Complex.exp (Complex.I*((B.collaredPhase P z/d^2:ℝ):ℂ)) := by
  intro B z hz
  rw [plan.family_at d hd x hx] at hz
  exact B.collared_carrier_on_support P z hz

end Gaussian

section Selection
open Coefficients Coefficients.Continuation Incidence
variable [DecidableEq κ] [DecidableEq «ι»] {S F T : Type*} {q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T] [Module ℝ T]
  {H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)} {P₀ : PencilStressCoordinates n →ₗ[ℝ] T}

/-- The selected word can now use the fully collared center source. The
transition fee is fixed before the late marks and their data. Membership of
each letter anywhere in the receiving ball follows from a single old support
witness. No source-partition nonzero test is required on that ball. -/
theorem MaterialPhaseCollar.exists_measured_grid_source (base : MixedPhysicalSite κ «ι» n M)
    (P : MaterialPhaseCollar base.atlas base.window) (N : ℕ) (N₁ : 1 ≤ N) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (src : κ → «ι») (letter : κ → StrongDual ℝ X) (offset wave : κ → ℝ),
      let L := base.withMaterialPhases (fun k ↦ (P.affine base.center base.scale (src k) (letter k) (offset k)).phase) wave
      ∀ (j : S ≃ₗ[ℝ] SymmetricSquare X) (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
        (u : Module.Basis (Fin n) ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts)
        {r : ℕ} (params : PhysicalFeedbackParameters n r) (i : «ι») (l : κ →₀ ℤ) (o : X)
        (radius x fee : ℝ) (price : ℝ≥0),
      0 ≤ radius → 2*radius ≤ P.radius → 1 ≤ fee →
      (x = blockExponent r ∨ x = blockExponent r+2*params.β) → (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4 →
      (∀ k ∈ l.support, ‖letter k‖ ≤ price) →
      (price:ℝ)*T₀ ≤ R.phase → (price:ℝ)*T₀^2 ≤ C.hessian → (price:ℝ)*T₀^(N+1) ≤ R.phaseJet →
      4*(R.phase:ℝ)+1 ≤ C.angles →
      let w := L.amplitude^x
      let ell := Real.sqrt w
      let Δ := materialCenterReserve L.amplitude params.detLoss fee
      let Z := closedBall o radius
      ell ≤ 1 → ell ≤ Δ → (∀ k ∈ l.support, w ≤ wave k) →
      Z ⊆ L.obs i → (∀ k ∈ l.support, ∃ y ∈ Z, (L.chart i).symm y ∈ L.window (src k)) →
      ∀ O : Set X, IsOpen O → Z ⊆ O → O ⊆ (L.chart i).target →
      ∀ (frame : X → E q →L[ℝ] E (criticalDim n)) (strength : X → E q →L[ℝ] E q),
      let G := L.G ∘ ((L.chart i).symm : X → M)
      let B := physicalMaterialShapeRow j L.slope G frame strength o
      let d := fun k ↦ (letter k).comp (fderiv ℝ ((L.chart (src k) : M → X) ∘ ((L.chart i).symm : X → M)) o)
      ∀ (e : B.ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j B basis H P₀),
      L.amplitude^params.η ≤ fee*|(materialCenterCoefficientMatrix j basis u B e rows
        (materialSignedReading l (L.amplitude^(blockExponent r)) wave d)).det| →
      (∀ z ∈ Z, (∑ k : Fin q, ‖iteratedFDeriv ℝ 1 (normalizedNormalShapeRow L.slope G
        (physicalShapeColumns frame strength k)) z‖) ≤ C.rowSlope) →
      PhysicalSourceRowGeometry j L.slope G frame strength O Z ell (Δ/2) N
        R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
      Nonempty (MaterialGridCarrierSource (q := q) L j basis u R C N i l o radius x Δ) := by
  obtain ⟨T₀,hT,table⟩ := P.exists_word_phase_tables (κ := κ) N N₁
  refine ⟨T₀,hT,?_⟩
  intro src letter offset wave L j basis u R C r params i l o radius x fee price rad diam hfee band mass
    cov low hess high angles w ell Δ Z small fits fast seen old O op sub chart frame strength G B d e rows sample slope geo
  have z₀ : o ∈ Z := mem_closedBall_self rad
  have points := table base.center base.scale base.smallScale i l o radius diam seen src letter offset price cov
    (fun k hk ↦ by obtain ⟨y,hy,hit⟩ := old k hk; exact ⟨y,hy,seen hy,hit⟩)
    ell Δ (Real.sqrt_nonneg w) small fits
  have atCenter (k : κ) (hk : k ∈ l.support) : fderiv ℝ (L.phase i k) o = d k :=
    (points o z₀ k hk).1
  have centerFee := material_selected_center_from_measured_rows L i l o params x band mass fast j basis u B e rows d
    R.phase 0 fee R.phase.2 le_rfl hfee (fun k hk ↦ by
      rw [← atCenter k hk]
      exact (points o z₀ k hk).2.1.trans low)
    (fun k hk ↦ by rw [atCenter k hk,dist_self]) sample
  let ξ := materialSignedReading l w wave d
  have pSmooth (k : κ) : ContDiffOn ℝ ∞ (L.phase i k) O :=
    ((P.affine base.center base.scale (src k) (letter k) (offset k)).smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (base.atlas.smoothChart i) _ _))).contDiffOn.mono chart
  have carrier := materialGridCenterCarrier_eq L i l x o fast (fun k _ ↦
    ((pSmooth k).contDiffAt (op.mem_nhds (sub z₀))).of_le (by simp))
  have ids : materialSignedReading l w wave (fun k ↦ fderiv ℝ (L.phase i k) o) = ξ :=
    materialSignedReading_congr l w wave _ _ fun k hk ↦ (points o z₀ k hk).1
  refine ⟨⟨O,op,sub,frame,strength,e,ξ,(add_le_add centerFee.2.2.2.1 (le_refl 1)).trans angles,?_,?_,fast,
    fun k _ ↦ pSmooth k,fun z hz k hk ↦ (points z hz k hk).2.1.trans low,
    fun z hz k hk ↦ (points z hz k hk).2.2.1.trans hess,?_,slope,geo⟩⟩
  · change dist (materialGridCenterCarrier L i l x o) (Complex.ofRealCLM.comp ξ) ≤ _
    rw [carrier]
    change dist (Complex.ofRealCLM.comp (materialSignedReading l w wave _)) (Complex.ofRealCLM.comp ξ) ≤ _
    rw [ids,dist_self]
    exact mul_nonneg (C.spectralFraction j basis u R).2.le centerFee.1.le
  · rw [materialGridCenterMatrix_eq_intrinsic]
    exact centerFee.2.2.2.2.2
  · intro k hk kN z hz a ha
    exact ((points z hz a ha).2.2.2 k hk kN).trans
      (mul_le_mul_of_nonneg_right high centerFee.1.le)

end Selection

section Spacing
variable {A : BufferedScalarAtlas «ι» n M} {c : «ι» → E n} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {win : «ι» → Set M}
  {blocks : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → E (criticalDim n)} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}

/-- Register the phase collar in the spectral mesh fraction before
the entry amplitude is fixed. The resulting original mesh pays the
phase diameter independently of any later selected label. -/
theorem PhysicalIterationStandard.collared_grid_spacing
    (std : PhysicalIterationStandard A c s hs blocks metric Fstar σ r p)
    (P : MaterialPhaseCollar A win) (params : PhysicalFeedbackParameters n r)
    (exp : (blocks r).ε = blockExponent r/2048) (spectral detPrice : Pos) (price : 1 ≤ (detPrice:ℝ)) :
    let fraction : Pos := ⟨min (spectral:ℝ) ((P.radius:ℝ)/2),lt_min spectral.2 (half_pos P.radius.2)⟩
    let κ₀ := materialGridFraction n ⟨A.radius,A.radius_pos⟩ fraction detPrice
    p.amplitude ≤ physicalFeedbackEntryCap r (κ₀:ℝ)⁻¹ 1 →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing p.amplitude p.width (blocks r).ε params.detLoss κ₀ ∧
      (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ A.radius ∧ 2*materialGridRadius n b ≤ P.radius ∧
      (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*params.β → Real.sqrt (p.amplitude^x) ≤ b) ∧
      ∀ Δ : ℝ, p.amplitude^params.detLoss ≤ (detPrice:ℝ)*Δ → materialGridRadius n b ≤ (spectral:ℝ)*Δ := by
  classical
  intro fraction κ₀ entry
  obtain ⟨pos,one,atlas,bands,each⟩ := std.material_grid_spacing exp params fraction detPrice entry
  let b : Pos := ⟨physicalGridSpacing p.amplitude p.width (blocks r).ε params.detLoss κ₀,pos⟩
  have loss : 0 ≤ params.detLoss := add_nonneg params.eta_pos.le (mul_nonneg (by positivity) params.beta_pos.le)
  have forOne : p.amplitude^params.detLoss ≤ (detPrice:ℝ)*1 := by
    rw [mul_one]
    exact (Real.rpow_le_one p.positive.le p.small.le loss).trans price
  have small : materialGridRadius n b ≤ (P.radius:ℝ)/2 := ((each 1 forOne).trans_eq (mul_one _)).trans (min_le_right _ _)
  refine ⟨b,rfl,one,atlas,by linarith only [small],bands,?_⟩
  intro Δ bound
  have pd : 0 < Δ := pos_of_mul_pos_right ((Real.rpow_pos_of_pos p.positive _).trans_le bound) detPrice.2.le
  exact (each Δ bound).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) pd.le)

end Spacing
end CriticalEmbedding.Convergence
end
