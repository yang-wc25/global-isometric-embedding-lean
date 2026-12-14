import CriticalEmbedding.Feedback.SpatialProjectedMask
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars
import CriticalEmbedding.Convergence.PhysicalReturnedVelocityTables
import CriticalEmbedding.Convergence.PhysicalFoldedCellSeeds

/-! Transport the native singleton table and the physical grid mask
to the owner chart at the same slow width. The only sampled points
are on the compact support of the original partition. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

variable {n : ℕ}

/-- The scalar cutoff has no additional Jacobian slot. -/
def ownerCutTransport (T : ℝ≥0) (N : ℕ) : ℝ≥0 :=
  ∑ p ∈ Finset.range (N+1), (p.factorial:ℝ≥0)*T^p

private theorem owner_cut_transport {N : ℕ} {v : Pos} (hv : (v:ℝ) ≤ 1)
    {U O : Set (CriticalEmbedding.E n)} {z : CriticalEmbedding.E n}
    (openU : IsOpen U) (openO : IsOpen O) (center : z ∈ U)
    (R : CriticalEmbedding.E n → CriticalEmbedding.E n)
    (reg : ContDiffOn ℝ ∞ R U) (maps : MapsTo R U O) (T : ℝ≥0)
    (tr : ∀ p, 1 ≤ p → p ≤ N+1 → ‖iteratedFDeriv ℝ p R z‖ ≤ (T:ℝ)^p)
    {f : CriticalEmbedding.E n → ℝ} {C : ℝ≥0}
    (src : ForcingJet N v O {R z} f C) :
    ForcingJet N v U {z} (f ∘ R) ((ownerCutTransport T N*C : ℝ≥0):ℝ) := by
  have smooth := src.smooth.comp reg maps
  refine ⟨smooth,smooth.of_le (by simp),(ownerCutTransport T N*C).2,?_⟩
  intro k hk y hy
  rw [mem_singleton_iff.mp hy]
  let cap := (C:ℝ)/(v:ℝ)^k
  have pos := pow_pos v.2 k
  have outer (p : ℕ) (hp : p ≤ k) : ‖iteratedFDerivWithin ℝ p f O (R z)‖ ≤ cap := by
    rw [iteratedFDerivWithin_of_isOpen p openO (maps center)]
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.2.le hv hp) (norm_nonneg _)).trans
      (src.budget.2.2 p (hp.trans hk) _ (mem_singleton _))
  have paid := norm_iteratedFDerivWithin_comp_le src.smooth reg (n:=k) (by simp)
    openO.uniqueDiffOn openU.uniqueDiffOn maps center (C:=cap) («D»:=(T:ℝ)) outer
    (fun p lo hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen p openU center]
      exact tr p lo (by omega))
  have term : (k.factorial:ℝ≥0)*T^k ≤ ownerCutTransport T N :=
    Finset.single_le_sum (f:=fun p : ℕ ↦ (p.factorial:ℝ≥0)*T^p) (fun _ _ ↦ bot_le)
      (Finset.mem_range.mpr (by omega))
  calc
    _ = (v:ℝ)^k*‖iteratedFDerivWithin ℝ k (f ∘ R) U z‖ := by
      rw [iteratedFDerivWithin_of_isOpen k openU center]
    _ ≤ (v:ℝ)^k*((k.factorial:ℝ)*cap*(T:ℝ)^k) := mul_le_mul_of_nonneg_left paid pos.le
    _ = (((k.factorial:ℝ≥0)*T^k*C:ℝ≥0):ℝ) := by
      push_cast
      unfold cap
      field_simp [pos.ne'] <;> ring
    _ ≤ _ := NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right term (by exact bot_le))

variable {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]

private theorem owner_window_transfer
    (site : MixedPhysicalSite Letter idx n M) (φ : Letter → M → ℝ) (wave : Letter → ℝ)
    (U : MixedPhysicalWeight Letter n M) (grid owner : idx) (z : CriticalEmbedding.E n)
    (N : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1) (T : ℝ≥0) (one : 1 ≤ T)
    (primary : ForcingSeedRate) (τ : ℝ) :
    let L := site.withMaterialPhases φ wave
    let e := site.chart grid
    let u := site.chart owner
    let R := (e : M → CriticalEmbedding.E n) ∘ (u.symm : CriticalEmbedding.E n → M)
    let W := returnedVelocityChartPrice T N
    z ∈ u.target → u.symm z ∈ e.source →
    (∀ p, 1 ≤ p → p ≤ N+1 → ‖iteratedFDeriv ℝ p R z‖ ≤ (T:ℝ)^p) →
    L.observedVelocityWindow U grid N v primary τ 0 (R z) →
    L.observedVelocityWindow U owner N v ((ForcingSeedRate.fixed W).times primary) τ 0 z := by
  intro L e u R W target hit tr native
  obtain ⟨patch,fees,op,center,_,table,mass⟩ := native
  let rate := fun i ↦ (W:ℝ)*fees i
  choose P openP memP jets using fun i ↦ returnedVelocity_at_observer U site φ wave grid owner
    i N v small patch {R z} op z target hit T one center (mem_singleton _) tr (fees i) (table i)
  let O := u.target ∩ ⋂ i, P i
  have opened : IsOpen O := u.open_target.inter (isOpen_iInter_of_finite openP)
  have sub (i) : O ⊆ P i := fun _ hy ↦ Set.mem_iInter.mp hy.2 i
  refine ⟨O,rate,opened,⟨target,Set.mem_iInter.mpr memP⟩,inter_subset_left,?_,?_⟩
  · intro i
    exact ⟨(jets i).1.restrict_domain (sub i),(jets i).2.restrict_domain (sub i)⟩
  · have amount : (∑ i, rate i) = (W:ℝ)*∑ i, fees i := by rw [Finset.mul_sum] <;> rfl
    exact ForcingSeedRate.Pays.chart L.positive (Real.rpow_pos_of_pos L.positive _) mass W
      (by rw [amount]; exact mul_nonneg W.2 mass.nonneg) amount.le

/-- The observation belongs to the grid chart, and the owner can be
outside its own observation set. The direction of the transition is
therefore fixed using the owner's compact collar. -/
theorem MaterialPhaseCollar.exists_owner_transition
    {ag : BufferedScalarAtlas idx n M} {window : idx → Set M}
    (rim : MaterialPhaseCollar ag window) (N : ℕ) :
    ∃ T : ℝ≥0, 1 ≤ T ∧ ∀ (c : idx → CriticalEmbedding.E n) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ (grid owner : idx) (z : CriticalEmbedding.E n),
      let e := ag.nativeCharts c s grid
      let u := ag.nativeCharts c s owner
      let R := (e : M → CriticalEmbedding.E n) ∘ (u.symm : CriticalEmbedding.E n → M)
      z ∈ u.target → u.symm z ∈ rim.body owner → u.symm z ∈ e.source →
      R z ∈ ag.observationSet c s grid →
      ∀ p, 1 ≤ p → p ≤ N+1 → ‖iteratedFDeriv ℝ p R z‖ ≤ (T:ℝ)^p := by
  let K := fun o a ↦ ag.chart a '' (ag.observationBody o ∩ rim.body a)
  have compact (o a) : IsCompact (K o a) :=
    ((ag.compact_observationBody o).inter_right (rim.compact a).isClosed).image_of_continuousOn
      ((ag.chart a).continuousOn.mono (fun _ hx ↦ rim.inChart a hx.2))
  have sub (o a) : K o a ⊆ (ag.chart a).target ∩ (ag.chart a).symm ⁻¹' (ag.chart o).source := by
    rintro _ ⟨x,⟨hx,ha⟩,rfl⟩
    have src := rim.inChart a ha
    exact ⟨(ag.chart a).map_source src,by
      simpa only [mem_preimage,(ag.chart a).left_inv src] using ag.observationBody_subset_source o hx⟩
  obtain ⟨T,one,power⟩ := exists_finite_nativeTransition_power_bound ag.chart ag.smoothChart
    K compact sub (N+1)
  refine ⟨⟨T,zero_le_one.trans one⟩,by apply NNReal.coe_le_coe.mp; exact one,?_⟩
  intro c s hs grid owner z e u R target held hit obs p lo hi
  have seen : u.symm z ∈ ag.observationBody grid := by
    have hz : R z ∈ tsupport (nativeOuterCutoff (ag.cutoff grid) (c grid) s) := obs
    rw [nativeOuterCutoff_tsupport] at hz
    exact ⟨c grid+(s:ℝ) • R z,hz,e.left_inv hit⟩
  apply power grid owner (c grid) (c owner) s hs p lo hi z
  exact ⟨u.symm z,⟨seen,held⟩,(ag.chart owner).right_inv target⟩

#print axioms MaterialPhaseCollar.exists_owner_transition

private theorem owner_mask_transfer
    (L : MixedPhysicalSite Letter idx n M) (o : idx → CriticalEmbedding.E n)
    (mesh : Pos) (unit : (mesh:ℝ) ≤ 1) (grid owner : idx) (index : Fin n → ℤ)
    (z : CriticalEmbedding.E n) (N : ℕ) (v : Pos) (fits : (v:ℝ) ≤ mesh) (T : ℝ≥0)
    (mask : CriticalEmbedding.E n → ℝ) :
    let e := L.chart grid
    let u := L.chart owner
    let R := (e : M → CriticalEmbedding.E n) ∘ (u.symm : CriticalEmbedding.E n → M)
    let f := physicalGridMask L.atlas L.center L.scale o mesh grid index
    let O := u.target ∩ (u.symm : CriticalEmbedding.E n → M) ⁻¹' e.source
    z ∈ u.target → u.symm z ∈ e.source →
    R z ∈ physicalGridSourceBody L.atlas L.center L.scale o mesh grid index →
    EqOn mask (f ∘ (u.symm : CriticalEmbedding.E n → M)) u.target →
    (∀ p, 1 ≤ p → p ≤ N+1 → ‖iteratedFDeriv ℝ p R z‖ ≤ (T:ℝ)^p) →
    IsOpen O ∧ z ∈ O ∧ ForcingJet N v O {z} mask
      ((ownerCutTransport T N*carrierObservationCutoffPrice L.atlas N:ℝ≥0):ℝ) := by
  intro e u R f O target hit body agree tr
  have op : IsOpen O := u.isOpen_inter_preimage_symm e.open_source
  have mem : z ∈ O := ⟨target,hit⟩
  have reg : ContDiffOn ℝ ∞ R O := maximalTransition_contDiffOn
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart grid) _ _)
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart owner) _ _)
  have maps : MapsTo R O e.target := fun _ h ↦ e.map_source h.2
  have price := (carrierObservationCutoffPrice_spec L N o mesh unit grid index v fits
    e.target e.open_target Subset.rfl (R z) (maps mem) body 0).1
  have transported := owner_cut_transport (fits.trans unit) op e.open_target mem R reg maps T tr price
  refine ⟨op,mem,ForcingJet.congr op (singleton_subset_iff.mpr mem) transported ?_⟩
  intro y hy
  change mask y = f (e.symm (e (u.symm y)))
  rw [e.left_inv hy.2]
  exact agree hy.1

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

private theorem owner_folded_window
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (L : MixedPhysicalSite Letter idx n M) (owner : idx) (U : MixedPhysicalWeight Letter n M)
    (label : Letter →₀ ℤ) (mask : CriticalEmbedding.E n → ℝ) (z : CriticalEmbedding.E n)
    (N : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1) (M₀ : ℝ≥0)
    (primary : ForcingSeedRate) (τ : ℝ) (nonneg : 0 ≤ τ)
    (O : Set (CriticalEmbedding.E n)) (op : IsOpen O) (mem : z ∈ O)
    (cut : ForcingJet N v O {z} mask M₀)
    (velocity : L.observedVelocityWindow U owner N v primary τ 0 z) :
    let e := L.chart owner
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let pair := quarticFoldedSourceRows j k k k e e label 0 mask
    let rate := foldedPhysicalSeedRate j N 1 (.fixed M₀) primary primary primary 0
    let price := rate.positiveRate.value L.amplitude L.δ τ 0
    ∃ P : Set (CriticalEmbedding.E n), IsOpen P ∧ z ∈ P ∧
      IntegerReturnInput P {z} (tsupport mask) v N price pair := by
  intro e k pair rate price
  obtain ⟨window,fees,opened,hit,target,table,total⟩ := velocity
  let P := O ∩ window
  have openP : IsOpen P := op.inter opened
  have inP : z ∈ P := ⟨mem,hit⟩
  have sub : P ⊆ window := inter_subset_right
  let R := (e : M → CriticalEmbedding.E n) ∘ (e.symm : CriticalEmbedding.E n → M)
  have self := sameChart_seed_transition e P (sub.trans target)
  have image : R '' ({z}:Set (CriticalEmbedding.E n)) = {z} := by
    rw [Set.image_singleton,(show R z = z from (self.2.2 z inP).1)]
  have singleton : ({z}:Set (CriticalEmbedding.E n)) ⊆ P := singleton_subset_iff.mpr inP
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have paid := quarticFoldedSourceRows_prepaid_seed j k k k e e label 0 mask N v small
    P P {z} (tsupport mask) openP openP singleton fees fees fees 1 M₀
    (cut.restrict_domain (show P ⊆ O from inter_subset_left))
    (fun _ _ inactive ↦ image_eq_zero_of_notMem_tsupport inactive)
    (.fixed M₀) primary primary primary L.positive L.small dp nonneg
    (ForcingSeedRate.fixed_pays M₀.2 le_rfl) self.1 self.2.1
    (fun y hy i lo _ ↦ (self.2.2 y (singleton hy)).2 i lo)
    (by
      change FullVelocityJetTable _ e N v P (R '' {z}) _
      rw [image]
      exact fullVelocityJetTable_restrict_domain table sub)
    total (fun h ↦ False.elim (by change _ ≤ (0:ℕ) at h; omega)) (fun h ↦ False.elim (by change _ ≤ (0:ℕ) at h; omega))
  have cap := paid.2.bound.trans (rate.positiveRate_spec (τ:=τ) L.positive dp 0).2
  exact ⟨P,openP,inP,paid.1.1,paid.1.2.1,paid.1.2.2.1,fun i hi y hy ↦
    ⟨(paid.1.2.2.2 i hi y hy).1.trans cap,(paid.1.2.2.2 i hi y hy).2.trans cap⟩⟩

private theorem owner_full_jet {K : Set (CriticalEmbedding.E n)} {N : ℕ} {v : Pos}
    {f : CriticalEmbedding.E n → StrongDual ℝ S} {C : ℝ}
    (smooth : ContDiffOn ℝ ∞ f univ) (closed : IsClosed K)
    (inactive : ∀ z ∉ K, f z = 0) (nn : 0 ≤ C)
    (priced : ∀ i ≤ N, ∀ z ∈ K, (v:ℝ)^i*‖iteratedFDeriv ℝ i f z‖ ≤ C) :
    ∀ (O : Set (CriticalEmbedding.E n)) (w : Pos), (w:ℝ) ≤ v → ForcingJet N w O O f C := by
  intro O w fit
  have reg := smooth.mono (subset_univ O)
  refine ⟨reg,reg.of_le (by simp),nn,?_⟩
  intro i hi z _
  by_cases active : z ∈ K
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.2.le fit i)
      (norm_nonneg _)).trans (priced i hi z active)
  have germ : f =ᶠ[𝓝 z] fun _ ↦ (0:StrongDual ℝ S) := by
    filter_upwards [closed.isOpen_compl.mem_nhds active] with y hy
    exact inactive y hy
  rw [(germ.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact nn

/-- The coefficient and loss are independent of the partition,
its integer labels, the local prices of the velocity slots and the
grid origins. The same order is used in both chart changes. -/
def ownerInitialRate (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {ag : BufferedScalarAtlas idx n M} {window : idx → Set M}
    (rim : MaterialPhaseCollar ag window) (N : ℕ) (primary : ForcingSeedRate) : ForcingSeedRate :=
  let T := (rim.exists_owner_transition N).choose
  let W := (ForcingSeedRate.fixed (returnedVelocityChartPrice T N)).times primary
  let cut := ForcingSeedRate.fixed (ownerCutTransport T N*carrierObservationCutoffPrice ag N)
  (foldedPhysicalSeedRate j N 1 cut W W W 0).positiveRate

namespace RegisteredGridSpectrum

variable {Cut : Type*} [Fintype Cut] (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Letter idx n M) (φ : Letter → M → ℝ) (wave : Letter → ℝ)
  {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases φ wave) U U U 0 Cut)

/-- The two actual first rows have a common global price at the slow
clock. On the owner target they also pay for the original pullback,
with the same amount at every narrower physical clock. -/
theorem owner_initial_rows
    (rim : MaterialPhaseCollar site.atlas site.window)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (unit : (mesh:ℝ) ≤ 1)
    (c : Cut) (index : Fin n → ℤ) (owner : idx) (label : Letter →₀ ℤ)
    (N : ℕ) (v : Pos) (fits : (v:ℝ) ≤ mesh) (primary : ForcingSeedRate)
    (τ : ℝ) (nonneg : 0 ≤ τ) :
    let L := site.withMaterialPhases φ wave
    let grid := G.origin c
    let e := site.chart grid
    let u := site.chart owner
    let body := physicalGridSourceBody site.atlas site.center site.scale o mesh grid index
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let make := fun f ↦ quarticFoldedSourceRows j k k k u u label 0 f
    let raw := make (fun y ↦ G.partition c (u.symm y))
    let f := G.ownerMask c owner
    let pair := make f
    let rate := ownerInitialRate j rim N primary
    let price := rate.value L.amplitude L.δ τ 0
    (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh grid index →
    tsupport (G.partition c) ⊆ rim.body owner →
    (∀ y ∈ body, L.observedVelocityWindow U grid N v primary τ 0 y) →
    0 < price ∧
    ForcingJet N v univ univ pair.1 price ∧ ForcingJet N v univ univ pair.2 price ∧
    (∀ y ∉ tsupport f, pair.1 =ᶠ[𝓝 y] 0 ∧ pair.2 =ᶠ[𝓝 y] 0) ∧
    (∀ y ∈ u.target, pair.1 =ᶠ[𝓝 y] raw.1 ∧ pair.2 =ᶠ[𝓝 y] raw.2) ∧
    ∀ (O : Set (CriticalEmbedding.E n)), IsOpen O → O ⊆ u.target →
    ∀ w : Pos, (w:ℝ) ≤ v →
      ForcingJet N w O O raw.1 price ∧ ForcingJet N w O O raw.2 price := by
  intro L grid e u body k make raw f pair rate price mask held velocity
  let transition := rim.exists_owner_transition N
  let T := transition.choose
  let W := (ForcingSeedRate.fixed (returnedVelocityChartPrice T N)).times primary
  let cutoff := ownerCutTransport T N*carrierObservationCutoffPrice site.atlas N
  let nominal := foldedPhysicalSeedRate j N 1 (.fixed cutoff) W W W 0
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have positive : 0 < price := (nominal.positiveRate_spec (τ:=τ) L.positive dp 0).1
  have inChart : tsupport (G.partition c) ⊆ u.source := held.trans (rim.inChart owner)
  obtain ⟨support,_,_,agreement⟩ := G.ownerMask_geometry c owner inChart
  have agree : EqOn f (physicalGridMask site.atlas site.center site.scale o mesh grid index ∘
      (u.symm : CriticalEmbedding.E n → M)) u.target := by
    rw [← mask]
    exact fun y hy ↦ (agreement y hy).eq_of_nhds
  have off (y) (hy : y ∉ tsupport f) : pair.1 y = 0 ∧ pair.2 y = 0 := by
    have dead : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp only [pair,make,quarticFoldedSourceRows,dead,zero_smul,and_self]
  have source : tsupport (G.partition c) ⊆ e.source := by
    rw [mask]
    exact (physicalGridMask_tsupport site.atlas site.center site.scale o mesh grid index).trans
      (site.atlas.subordinate grid)
  have samples : body ⊆ site.obs grid :=
    (physicalGridSourceBody_spec site.atlas site.center site.scale o mesh grid index site.smallScale).2.1
  have data : IntegerReturnInput univ (tsupport f) (tsupport f) v N price pair := by
    apply integerReturnInput_of_singleton_windows pair univ (tsupport f) (tsupport f)
      isOpen_univ (isClosed_tsupport _) Subset.rfl (fun y _ ↦ off y)
    intro z hz
    change z ∈ tsupport (G.ownerMask c owner) at hz
    rw [support] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    have target := u.map_source (inChart hx)
    have back : u.symm (u x) = x := u.left_inv (inChart hx)
    have hit : u.symm (u x) ∈ e.source := by rw [back]; exact source hx
    have sheltered : u.symm (u x) ∈ rim.body owner := by rw [back]; exact held hx
    let R := (e : M → CriticalEmbedding.E n) ∘ (u.symm : CriticalEmbedding.E n → M)
    have point : R (u x) ∈ body := by
      rw [show R (u x) = e x by unfold R; rw [Function.comp_apply,back]]
      rw [mask] at hx
      exact ⟨x,hx,rfl⟩
    have tr := transition.choose_spec.2 site.center site.scale site.smallScale grid owner
      (u x) target sheltered hit (samples point)
    obtain ⟨opened,mem,cut⟩ := owner_mask_transfer L o mesh unit grid owner index
      (u x) N v fits T f target hit point agree tr
    have paid := owner_window_transfer site φ wave U grid owner (u x) N v (fits.trans unit) T
      transition.choose_spec.1 primary τ target hit tr (velocity _ point)
    exact owner_folded_window j L owner U label f (u x) N v (fits.trans unit) cutoff W τ nonneg
      _ opened mem cut paid
  have left := owner_full_jet (v:=v) (N:=N) data.1 (isClosed_tsupport _)
    (fun y hy ↦ (off y hy).1) positive.le (fun i hi y hy ↦ (data.2.2.2 i hi y hy).1)
  have right := owner_full_jet (v:=v) (N:=N) data.2.1 (isClosed_tsupport _)
    (fun y hy ↦ (off y hy).2) positive.le (fun i hi y hy ↦ (data.2.2.2 i hi y hy).2)
  have same (y) (hy : y ∈ u.target) :
      pair.1 =ᶠ[𝓝 y] raw.1 ∧ pair.2 =ᶠ[𝓝 y] raw.2 := by
    constructor <;> filter_upwards [agreement y hy] with z eq <;>
      simp only [pair,raw,make,quarticFoldedSourceRows,show f z = G.partition c (u.symm z) from eq]
  refine ⟨positive,left univ v le_rfl,right univ v le_rfl,?_,same,?_⟩
  · intro z hz
    constructor <;> filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with y hy
    · exact (off y hy).1
    · exact (off y hy).2
  intro O opened inside w clock
  exact ⟨ForcingJet.congr opened Subset.rfl (left O w clock)
      (fun y hy ↦ (same y (inside hy)).1.eq_of_nhds.symm),
    ForcingJet.congr opened Subset.rfl (right O w clock)
      (fun y hy ↦ (same y (inside hy)).2.eq_of_nhds.symm)⟩

#print axioms owner_initial_rows

private theorem owner_loss_eq
    {ag : BufferedScalarAtlas idx n M} {window : idx → Set M}
    (rim : MaterialPhaseCollar ag window) (N : ℕ)
    (primary second third : ForcingSeedRate) (mask : ℝ≥0) :
    (ownerInitialRate j rim N primary).loss =
      (foldedPhysicalSeedRate j N 1 (.fixed mask) primary second third 0).loss := by
  simp only [ownerInitialRate,foldedPhysicalSeedRate,quarticGramSeedRate,seedGramRate,
    ForcingSeedRate.positiveRate,ForcingSeedRate.times,ForcingSeedRate.plus,
    ForcingSeedRate.fixed,zero_add]

variable {q : ℕ} {Test F : Type*} [Fintype Test] [DecidableEq Test]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (dual : Module.Basis Test ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis Test ℝ F)

/-- The additional chart changes and scalar mask affect the
coefficient only. In particular the loss is exactly the first loss
of the full-depth grid book chosen by the sampling parameters. -/
theorem owner_start_inventory
    {ag : BufferedScalarAtlas idx n M} (windows : MixedPriceGeometry ag)
    (rim : MaterialPhaseCollar ag windows.window)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (initial : NativeGridSeedCosts) :
    let d := nativeGridFeedbackDepth n r
    let N := quarticFeedbackSourceOrder m d 0
    let K := initial.physicalAtlasPrices ag windows.window windows.closed windows.inside r m
    let R := fun i ↦ (raw i).buffered
    let count := nativeGridCountRate idx n
    let book := prepaidGridBook (κ:=Letter) («ι»:=idx) (q:=q) (M:=M) j dual basis m d R K count
    let P := pricedGridParameters (κ:=Letter) (q:=q) j dual basis ag windows r m raw initial
    let rate := ownerInitialRate j rim N (book.2 0)
    rate.loss = (book.1 0).loss ∧
    (rate.loss:ℝ)*(P.β+P.η) ≤ 1/160 ∧
    ∀ h δ : ℝ, 0 < h → h ≤ 1 →
      rate.value h δ (P.β+P.η) 0 ≤ (rate.coefficient:ℝ)*h^(-(1/64:ℝ)) := by
  intro d N K R count book P rate
  have selected : book.1 0 = foldedPhysicalSeedRate j N 1 (K.mask 0)
      (book.2 0) (book.2 1) (book.2 2) 0 :=
    prepaidGridBook_stage (κ:=Letter) («ι»:=idx) (q:=q) (M:=M) j dual basis m d R K count 0
  have same : rate.loss = (book.1 0).loss := by
    rw [selected]
    exact owner_loss_eq j rim N (book.2 0) (book.2 1) (book.2 2) (carrierObservationCutoffPrice ag N)
  let inventory := nativeGridParameterLoss (κ:=Letter) («ι»:=idx) (q:=q) (M:=M)
    j dual basis r m R K count
  have layer := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ (0:Fin 3))
  change ((((0:Fin 3).val+2:ℕ):ℝ)*(K.primaryCount.loss:ℝ)+((book.1 0).loss:ℝ))*
    (P.β+P.η) ≤ 1/160 at layer
  have paid : (rate.loss:ℝ)*(P.β+P.η) ≤ 1/160 := by
    rw [same]
    exact (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) K.primaryCount.loss.2))
      (add_nonneg P.beta_pos.le P.eta_pos.le)).trans layer
  refine ⟨same,paid,?_⟩
  intro h δ positive small
  simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge positive small (by linarith only [paid]))
    rate.coefficient.2

#print axioms owner_start_inventory

/-- Purchase both nonzero starting rows of the placed solution.
They come from the original grid observation at the full source
order. Retain the two global jets even where the owner chart ends. -/
theorem owner_start_at_placement
    (rim : MaterialPhaseCollar site.atlas site.window)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (initial : NativeGridSeedCosts)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (unit : (mesh:ℝ) ≤ 1)
    (c : Cut) (index : Fin n → ℤ) (owner : idx) (label : Letter →₀ ℤ)
    (d : Pos) (fits : (d:ℝ) ≤ mesh) :
    let L := site.withMaterialPhases φ wave
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let depth := nativeGridFeedbackDepth n r
    let N := quarticFeedbackSourceOrder m depth 0
    let J := quarticFeedbackBase m depth 0+3
    let K := initial.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let book := prepaidGridBook (κ:=Letter) («ι»:=idx) (q:=q) (M:=M) j dual basis m depth
      (fun i ↦ (rawRates i).buffered) K (nativeGridCountRate idx n)
    let P := pricedGridParameters (κ:=Letter) (q:=q) j dual basis site.atlas windows r m rawRates initial
    let τ := P.β+P.η
    let grid := G.origin c
    let e := site.chart owner
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let make := fun f ↦ quarticFoldedSourceRows j k k k e e label 0 f
    let f := G.ownerMask c owner
    let pair := make f
    let raw := make (fun y ↦ G.partition c (e.symm y))
    let rate := ownerInitialRate j rim N (book.2 0)
    let price := rate.value L.amplitude L.δ τ 0
    let δ : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.2⟩
    (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh grid index →
    tsupport (G.partition c) ⊆ rim.body owner →
    (∀ y ∈ site.obs grid, L.observedVelocityWindow U grid N d (book.2 0) τ 0 y) →
    rate.loss = (book.1 0).loss ∧ 0 < price ∧
    price ≤ (rate.coefficient:ℝ)*L.amplitude^(-(1/64:ℝ)) ∧
    (∀ y ∉ tsupport f, pair.1 =ᶠ[𝓝 y] 0 ∧ pair.2 =ᶠ[𝓝 y] 0) ∧
    (∀ y ∈ e.target, pair.1 =ᶠ[𝓝 y] raw.1 ∧ pair.2 =ᶠ[𝓝 y] raw.2) ∧
    ∀ O : Set (CriticalEmbedding.E n),
      ForcingJet J δ O O pair.1 price ∧ ForcingJet J δ O O pair.2 price := by
  intro L windows depth N J K book P τ grid e k make f pair raw rate price δ mask held measured
  have budget := owner_start_inventory (q:=q) j dual basis windows rim r m rawRates initial
  have seen := (physicalGridSourceBody_spec site.atlas site.center site.scale o mesh grid
    index site.smallScale).2.1
  obtain ⟨pos,left,right,off,same,_⟩ := owner_initial_rows j site φ wave G rim o mesh unit c
    index owner label N d fits (book.2 0) τ (add_nonneg P.beta_pos.le P.eta_pos.le)
    mask held (fun y hy ↦ measured y (seen hy))
  refine ⟨budget.1,pos,budget.2.2 L.amplitude L.δ L.positive L.small,off,same,?_⟩
  intro O
  have lower : J ≤ N := Nat.le_add_right J depth
  have clock : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_left d.2.le (fits.trans unit)
  have paid (g : CriticalEmbedding.E n → StrongDual ℝ S) (row : ForcingJet N d univ univ g price) :
      ForcingJet J δ O O g price := by
    have bound := row.change_width (v:=δ) lower (subset_univ O) (subset_univ O)
    rwa [max_eq_left ((div_le_one d.2).mpr clock),one_pow,one_mul] at bound
  exact ⟨paid _ left,paid _ right⟩

#print axioms owner_start_at_placement
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
