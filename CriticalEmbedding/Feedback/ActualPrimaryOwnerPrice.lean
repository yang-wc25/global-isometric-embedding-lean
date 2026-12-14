import CriticalEmbedding.Feedback.ReturnedFields

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Metric
open Convergence Convergence.Smoothing Endpoint Installation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 10000

/-- A compact scalar carried by the grid chart, extended by zero in
the owner's coordinates. All derivatives use the same chart change. -/
private theorem registered_actual_owner_scalar
    (e u : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hu : u ∈ maximalAtlas IM ∞ M)
    (f : M → ℝ) (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ f)
    (Z : Set X) (origin : ∀ x ∈ tsupport f, x ∈ e.source ∧ e x ∈ Z)
    (inside : tsupport f ⊆ u.source)
    {N : ℕ} {b : Pos} (small : (b:ℝ) ≤ 1) {C T : ℝ} (one : 1 ≤ T)
    (jet : ForcingJet N b e.target Z (f ∘ (e.symm : X → M)) C)
    (tr : ∀ z ∈ u.target, u.symm z ∈ tsupport f → ∀ k, 1 ≤ k → k ≤ N →
      ‖iteratedFDeriv ℝ k ((e : M → X) ∘ (u.symm : X → M)) z‖ ≤ T^k) :
    let F := u.target.indicator (f ∘ (u.symm : X → M))
    tsupport F ⊆ u '' tsupport f ∧ HasCompactSupport F ∧
      (∀ z ∈ u.target, F =ᶠ[𝓝 z] f ∘ (u.symm : X → M)) ∧
      ForcingJet N b univ univ F (((N.factorial:ℝ)*T^N)*C) := by
  classical
  intro F
  have compact : IsCompact (u '' tsupport f) :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn (u.continuousOn.mono inside)
  have germ (z : X) (hz : z ∈ u.target) : F =ᶠ[𝓝 z] f ∘ (u.symm : X → M) := by
    filter_upwards [u.open_target.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy _
  have sub : tsupport F ⊆ u '' tsupport f := by
    refine closure_minimal ?_ compact.isClosed
    intro z hz
    by_cases hit : z ∈ u.target
    · refine ⟨u.symm z,subset_tsupport f ?_,u.right_inv hit⟩
      change f (u.symm z) ≠ 0
      exact fun zero => hz ((germ z hit).eq_of_nhds.trans zero)
    exact (hz (Set.indicator_of_notMem hit _)).elim
  have visit {z : X} (hz : z ∈ tsupport F) : z ∈ u.target ∧ u.symm z ∈ tsupport f := by
    obtain ⟨x,hx,rfl⟩ := sub hz
    exact ⟨u.map_source (inside hx),by rwa [u.left_inv (inside hx)]⟩
  have reg : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases live : z ∈ tsupport F
    · have target := (visit live).1
      exact ((smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas hu target)).contDiffAt).congr_of_eventuallyEq
        (germ z target)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp live)
  have nn := jet.budget.2.1
  have tn : 0 ≤ T := zero_le_one.trans one
  have paid : 0 ≤ ((N.factorial:ℝ)*T^N)*C := by positivity
  refine ⟨sub,compact.of_isClosed_subset (isClosed_tsupport _) sub,germ,
    reg.contDiffOn,reg.contDiffOn.of_le (by simp),paid,?_⟩
  intro k hk z _
  by_cases live : z ∈ tsupport F
  swap
  · have dead : F =ᶠ[𝓝 z] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp live
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact paid
  obtain ⟨target,hx⟩ := visit live
  obtain ⟨atE,inZ⟩ := origin _ hx
  let R := (e : M → X) ∘ (u.symm : X → M)
  let O := u.target ∩ (u.symm : X → M) ⁻¹' e.source
  have op : IsOpen O := u.isOpen_inter_preimage_symm e.open_source
  have here : z ∈ O := ⟨target,atE⟩
  have maps : MapsTo R O e.target := fun _ h => e.map_source h.2
  have same : F =ᶠ[𝓝 z] (f ∘ (e.symm : X → M)) ∘ R := by
    filter_upwards [op.mem_nhds here,germ z target] with y hy equal
    exact equal.trans (by simp only [Function.comp_apply,R,e.left_inv hy.2])
  have bp : 0 < (b:ℝ)^k := pow_pos b.2 k
  have outer (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j (f ∘ (e.symm : X → M)) e.target (R z)‖ ≤ C/(b:ℝ)^k := by
    rw [iteratedFDerivWithin_of_isOpen j e.open_target (maps here)]
    apply (le_div_iff₀ bp).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one b.2.le small hj) (norm_nonneg _)).trans
      (jet.budget.2.2 j (hj.trans hk) (R z) inZ)
  have bound := norm_iteratedFDerivWithin_comp_le (n:=k) (s:=O) (t:=e.target)
    jet.smooth (maximalTransition_contDiffOn he hu) (by simp) e.open_target.uniqueDiffOn op.uniqueDiffOn
    maps here (C:=C/(b:ℝ)^k) («D»:=T) outer (fun j h1 hj => by
      rw [iteratedFDerivWithin_of_isOpen j op here]
      exact tr z target hx j h1 (hj.trans hk))
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds,← iteratedFDerivWithin_of_isOpen k op here]
  calc
    _ ≤ (b:ℝ)^k * ((k.factorial:ℝ) * (C/(b:ℝ)^k) * T^k) :=
      mul_le_mul_of_nonneg_left bound bp.le
    _ = ((k.factorial:ℝ)*T^k)*C := by field_simp [bp.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (by exact_mod_cast Nat.factorial_le hk) (pow_le_pow_right₀ one hk)
        (pow_nonneg tn _) (by positivity)) nn

/-- The two actual scalars in an owner's coordinates, priced at the
original atlas constant for this derivative order. -/
abbrev RegisteredActualOwnerPrice (site : Site) (N : ℕ) (b : Pos) (W : Set M)
    (mask θ : M → ℝ) (a : L) : Prop :=
    let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let u := site.chart a
    let O := u '' W
    let F := u.target.indicator (mask ∘ (u.symm : X → M))
    let χ := u.target.indicator (θ ∘ (u.symm : X → M))
    IsOpen O ∧ W ⊆ u.source ∧
    O ⊆ u.target ∧ u.symm '' O ⊆ W ∧
    tsupport F ⊆ u '' tsupport mask ∧ tsupport F ⊆ O ∧ tsupport χ ⊆ O ∧
    HasCompactSupport F ∧ HasCompactSupport χ ∧
    (∀ z ∈ u.target, F =ᶠ[𝓝 z] mask ∘ (u.symm : X → M) ∧ χ =ᶠ[𝓝 z] θ ∘ (u.symm : X → M)) ∧
    (∀ z ∈ u '' tsupport mask, χ =ᶠ[𝓝 z] fun _ => 1) ∧
    (fun z => χ z * F z) = F ∧
    ForcingJet N b univ univ F C ∧ ForcingJet N b univ univ χ C ∧
    ∀ («D» : ℝ) (f : X → ℝ), ForcingJet N b O O f «D» →
      ForcingJet N b O O (fun z => χ z * f z) ((2:ℝ)^N*C*«D»)

/-- Choose a single smooth plateau for a cell before any owner is known.
On a live cell only inclusion of its open ball in the owner's window
is needed to transport the mask and plateau together. -/
theorem registered_actual_owner_grid_prices (site : Site) (N : ℕ) :
    0 ≤ registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N ∧
    ∀ (b : Pos), (b:ℝ) ≤ 1 → 2*materialGridRadius n b ≤ site.atlas.radius →
    ∀ (origins : L → X) (o : L) (idx : Fin n → ℤ),
    let e := site.chart o
    let B := ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    let W := e.symm '' B
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧ (∀ x ∈ tsupport mask, θ =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ a : L, (tsupport mask).Nonempty → W ⊆ site.window a →
        RegisteredActualOwnerPrice site N b W mask θ a := by
  classical
  let cores := fun i => site.atlas.observationBody i ∪ site.window i
  have compact (i : L) : IsCompact (cores i) :=
    (site.atlas.compact_observationBody i).union (site.closed i).isCompact
  have inside (i : L) : cores i ⊆ (site.atlas.chart i).source :=
    union_subset (site.atlas.observationBody_subset_source i) (site.inside i)
  let estimate := compact_material_native_transition_price site.atlas.chart
    site.atlas.smoothChart cores compact inside N
  let T := estimate.choose
  have one : 1 ≤ T := estimate.choose_spec.1
  have tr := estimate.choose_spec.2
  let gates := exists_registered_grid_gate_chart_prices (n:=n) (M:=M) (L:=L) N
  let A := gates.choose
  have gate := gates.choose_spec
  let masks := exists_physicalGridMask_prices site.atlas N
  let «D» := masks.choose
  have native := masks.choose_spec
  let K := max (A:ℝ) («D»:ℝ)
  have nonneg : 0 ≤ K := A.2.trans (le_max_left _ _)
  have tn : 0 ≤ T := zero_le_one.trans one
  constructor
  · change 0 ≤ ((N.factorial:ℝ)*T^N)*K
    positivity
  intro b small fits origins o idx e B W mask
  obtain ⟨θ,profile,sθ,flat,_,_,jet⟩ := gate site origins b o idx fits
  refine ⟨θ,sθ,flat,?_⟩
  intro a live win
  unfold RegisteredActualOwnerPrice
  intro C u O F χ
  have src : W ⊆ u.source := win.trans (site.inside a)
  obtain ⟨p,hp⟩ := live
  have active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty :=
    ⟨e p,p,hp,rfl⟩
  have obs : B ⊆ site.obs o := ball_subset_closedBall.trans
    (physicalGrid_closedBall_observed site origins b o idx active fits)
  have visible : site.obs o ⊆ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have target : B ⊆ e.target := obs.trans visible
  have openW : IsOpen W := e.symm.isOpen_image_of_subset_source isOpen_ball target
  have openO : IsOpen O := u.isOpen_image_of_subset_source openW src
  have mapped : O ⊆ u.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact u.map_source (src hx)
  have back : u.symm '' O ⊆ W := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [u.left_inv (src hx)]
  have body : tsupport mask ⊆ W := by
    unfold mask
    rw [← physicalGridSourceBody_inverse_image site origins b o idx]
    exact image_mono (physicalGridSourceBody_ball site origins b o idx)
  have placed : tsupport θ ⊆ W := by
    obtain ⟨η,_,cc,held,atE,_,eq⟩ := profile ⟨p,hp⟩
    have ck : IsCompact (e.symm '' tsupport η) := (show IsCompact (tsupport η) from cc).image_of_continuousOn
      (e.symm.continuousOn.mono atE)
    refine Subset.trans (closure_minimal ?_ ck.isClosed) (image_mono held)
    intro x hx
    by_cases hit : x ∈ e.source
    · refine ⟨e x,subset_tsupport η ?_,e.left_inv hit⟩
      change η (e x) ≠ 0
      change θ x ≠ 0 at hx
      rwa [eq,Set.indicator_of_mem hit,Function.comp_apply] at hx
    exact (hx ((congrFun eq x).trans (Set.indicator_of_notMem hit _))).elim
  have origin (x : M) (hx : x ∈ W) :
      x ∈ e.source ∧ e x ∈ site.obs o ∧ x ∈ site.atlas.observationBody o := by
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨e.map_target (target hz),by rw [e.right_inv (target hz)]; exact obs hz,?_⟩
    have raw : z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff o) (site.center o) site.scale) := obs hz
    rw [nativeOuterCutoff_tsupport] at raw
    exact ⟨_,raw,rfl⟩
  have maximal (l : L) : site.chart l ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart l) _ _
  have buy (f : M → ℝ) (sf : ContMDiff IM 𝓘(ℝ,ℝ) ∞ f) (hf : tsupport f ⊆ W)
      (bill : ForcingJet N b e.target (site.obs o) (f ∘ (e.symm : X → M)) K) :=
    registered_actual_owner_scalar e u (maximal o) (maximal a) f sf (site.obs o)
      (fun x hx => ⟨(origin x (hf hx)).1,(origin x (hf hx)).2.1⟩) (hf.trans src)
      small one bill (fun z hz hz' k h1 hk =>
        tr o a (site.center o) (site.center a) site.scale site.smallScale
          k h1 hk z hz ⟨Or.inl (origin _ (hf hz')).2.2,Or.inr (win (hf hz'))⟩)
  have maskJet : ForcingJet N b e.target (site.obs o) (mask ∘ (e.symm : X → M)) «D» := by
    simpa only [div_self b.2.ne',max_self,one_pow,one_mul] using
      native site.center site.scale site.smallScale origins b small b o idx e.target (site.obs o)
        e.open_target (Subset.refl _) visible (Subset.refl _)
  have gateJet : ForcingJet N b e.target (site.obs o) (θ ∘ (e.symm : X → M)) A :=
    ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,fun k hk z hz => jet.budget.2.2 k hk z (visible hz)⟩
  obtain ⟨suppF,ccF,gF,jF⟩ := buy mask (physicalGridMask_smooth site.atlas site.center site.scale origins b o idx)
    body (maskJet.increase (le_max_right _ _))
  obtain ⟨suppχ,ccχ,gχ,jχ⟩ := buy θ sθ placed (gateJet.increase (le_max_left _ _))
  have plateau (z : X) (hz : z ∈ u '' tsupport mask) : χ =ᶠ[𝓝 z] fun _ => 1 := by
    obtain ⟨x,hx,rfl⟩ := hz
    have here := src (body hx)
    have seen := u.map_source here
    have member : u.symm (u x) ∈ tsupport mask := by rwa [u.left_inv here]
    exact (gχ _ seen).trans ((flat _ member).comp_tendsto (u.symm.continuousAt seen))
  refine ⟨openO,src,mapped,back,suppF,suppF.trans (image_mono body),suppχ.trans (image_mono placed),
    ccF,ccχ,fun z hz => ⟨gF z hz,gχ z hz⟩,plateau,?_,jF,jχ,?_⟩
  · funext z
    by_cases live : z ∈ tsupport F
    · have oneχ : χ z = 1 := (plateau z (suppF live)).eq_of_nhds
      simp only [oneχ,one_mul]
    simp only [image_eq_zero_of_notMem_tsupport live,mul_zero]
  intro price f hf
  have localJet : ForcingJet N b O O χ (((N.factorial:ℝ)*T^N)*K) := by
    simpa only [div_self b.2.ne',max_self,one_pow,one_mul] using
      jχ.change_width (v:=b) (le_refl N) (subset_univ O) (subset_univ O)
  exact ForcingJet.product openO (Subset.refl O) localJet hf

/-- Specialize the fixed price to one cell, retaining all possible owners. -/
theorem registered_actual_owner_grid_price (site : Site) (N : ℕ) (b : Pos)
    (small : (b:ℝ) ≤ 1) (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (origins : L → X) (o : L) (idx : Fin n → ℤ) :
    let W := (site.chart o).symm '' ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧ (∀ x ∈ tsupport mask, θ =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ a : L, (tsupport mask).Nonempty → W ⊆ site.window a →
        RegisteredActualOwnerPrice site N b W mask θ a :=
  (registered_actual_owner_grid_prices site N).2 b small fits origins o idx

#print axioms registered_actual_owner_grid_prices
#print axioms registered_actual_owner_grid_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
